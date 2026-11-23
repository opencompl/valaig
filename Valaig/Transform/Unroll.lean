module

public import Valaig.Aig
public import Valaig.Data.Memo

public section
namespace Valaig.Transform
open Aig

namespace unroll

@[expose]
def assignMap (assign : LeafIdx -> Frame -> Bool) (map : Std.HashMap InputIdx InputIdx) : LeafIdx -> Frame -> Bool
| .input idx, frame =>
  match map.get? idx with
  | some idx => assign idx 1
  | none => assign idx frame
| idx, frame => assign idx frame

-- TODO: inputMap is not actually used, can we avoid actually computing it?
structure State (old : WFAig) where
  aig : WFAig := old
  inputMap : Std.HashMap InputIdx InputIdx := .emptyWithCapacity old.numInputs

  hmono : old ≤ aig := by grind
  hvalid : ∀ idx, idx.validIn old → idx ∉ inputMap := by grind

attribute [grind! .] State.hmono
attribute [grind .] State.hvalid

@[simp, grind unfold]
abbrev walker.info (old : WFAig) : Data.Memo.VisitorInfo Var Lit (State old) where
  lt := (· < ·)
  keyInv var := var.validIn old
  valInv state _ var _ lit :=
    ∃ (h : lit.validIn state.aig),
      ∀ {assign},
        ⟦old, var, assign⟧cv1 = ⟦state.aig, lit, assignMap assign state.inputMap⟧c0

open Data.Memo.ActionM in
@[always_inline]
def walker (old : WFAig) : (walker.info old).visitor :=
  fun _ state var hvar => do
    let rec @[always_inline] map (lit : Lit) (valid : lit.var < var := by grind) :
        Data.Memo.ActionM _ _ _ { l : Lit // l.validIn state.aig } := do
      let new ← get lit.var
      return ⟨lit.mapTo new, by grind⟩

    match _ : state.aig[var] with
    | .false       => .just .false
    | .latch idx   => .just (idx.getNext state.aig)
    | .and lhs rhs => let (eq:=_) (aig, lit) := state.aig.addAnd (←map lhs) (←map rhs)
                      return (.mk aig state.inputMap, lit)
    | .input idx   => let (eq:=_) (aig, idx') := state.aig.addInput
                      have : ¬idx'.validIn state.aig := by grind
                      return (.mk aig (state.inputMap.insert idx' idx), idx'.getVar aig)

instance instWF {old : WFAig} : Data.Memo.WFVisitor (walker old) where
  stateInv := by grind
  valInv state var hki _ query _ walk hvi := by
    intro motivem motive
    apply walker.fun_cases_unfolding (motive := motive)
    <;> simp only [motivem, motive, walker.map]
    <;> intros
    <;> rename_i hpure hsi
    <;> revert hpure
    <;> simp [Option.isSome_bind, Option.any_eq_true_iff_get]
    · grind
    next idx _ =>
      intros
      constructor
      · grind
      · intro assign
        have : old.nodes[var] = Node.latch idx := by grind
        simp only [denoteCV_getElem_nodes_latch this, getNext_eq]
        have : state.aig.latches[idx] = old.latches[idx] := by grind
        rw [denoteC_mono state.hmono (lit := state.aig.latches[idx].next)]
        · rw [Data.Abstract.ExtMap.getElem_mono (mono_latches_mono state.hmono)]
          · apply denoteC_of_assign_eq (wf := by grind)
            grind [assignMap]
          · grind
        all_goals grind
    · grind
    · grind [assignMap]
  cachePreservation state root hroot var val hki hsi hci _ _ walk hci' := by
    intro motivem motive
    apply walker.fun_cases_unfolding (motive := motive)
    <;> simp only [motivem, motive]
    <;> intros
    <;> rename_i hpure hsi
    <;> revert hpure
    <;> simp [Option.isSome_bind, Option.any_eq_true_iff_get]
    · grind
    · grind
    · grind
    next aig' idx h _ =>
      intro hpure
      constructor
      · grind
      · intro assign
        simp only [show aig' = state.aig.addInput.fst by grind, WFAig.raw_fst_addInput,
          show idx = state.aig.addInput.snd by grind, WFAig.snd_addInput, snd_addInput]
        rw [denoteC_mono (mono_addInput (aig := state.aig))]
        · rcases hci with ⟨_, hci⟩
          rw [hci]
          apply denoteC_of_assign_eq (wf := by grind)
          grind [assignMap]
        all_goals grind

end unroll

open Data Memo in
/--
  Unroll the Aig by one time step. The second timestep is appended onto the existing circuit
  as a combinational function.

  TODO: Strashing whilst unrolling
-/
def unroll (aig : WFAig) (entry : Var) (valid : entry.validIn aig := by grind) : WFAig × Lit :=
  (go.fst.aig, go.snd)

where
  @[always_inline]
  go :=
    let w := dfsArrayWalker (unroll.walker aig)
    let s := w.new {}
    let (eq:=_) (s', lit) := w.visit s entry
    (w.state s', lit)

@[always_inline]
def unroll.inputMap (aig : WFAig) (entry : Var) (valid : entry.validIn aig) :=
  (unroll.go aig entry valid).fst.inputMap

variable {aig : WFAig} {entry : Var} {valid : entry.validIn aig}

@[simp, grind! .]
theorem mono_unroll :
    aig ≤ (unroll aig entry valid).fst := by
  grind [unroll]

@[simp, grind .]
theorem validIn_unroll :
    (unroll aig entry valid).snd.validIn (unroll aig entry valid).fst := by
  unfold unroll
  fun_cases unroll.go
  next wf s _ _ _ =>
    have := wf.valInv s entry
    grind

@[simp, grind =]
theorem denote_unroll {assign} :
    ⟦(unroll aig entry valid).fst, (unroll aig entry valid).snd,
      unroll.assignMap assign (unroll.inputMap aig entry valid)⟧c0 =
      ⟦aig, entry, assign⟧cv1 := by
  unfold unroll unroll.inputMap
  fun_cases unroll.go
  next wf s _ _ _ =>
    have ⟨_, h ⟩ := wf.valInv s entry (by grind)
    simp only [unroll.go, h]
    grind

@[simp, grind =]
theorem denoteC_unroll_assignMap {assign} {lit : Lit} :
    ⟦aig, lit, unroll.assignMap assign (unroll.inputMap aig entry valid)⟧c0 =
      ⟦aig, lit, assign⟧c0 := by
  apply denoteC_of_assign_eq
  · grind
  · grind [unroll.assignMap, unroll.inputMap]

end Valaig.Transform
