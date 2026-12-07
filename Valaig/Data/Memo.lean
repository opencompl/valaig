module

public import Std.Data.HashMap
public import Valaig.Data.Class.FiniteOrder
public import Valaig.Data.Class.View
public import Valaig.ForLean.Prod
public import Valaig.Data.Refs
public import Valaig.Data.Map.HashMap
public import Valaig.Data.Map.Array
import Valaig.ForLean.Array

public section
namespace Valaig.Data.Memo
open Class (View MutView)

/-
  In this file we use the following meanings for letters:
  - α : cache key
  - β : cache value
  - σ : walker state
  - μ : user state
  - γ : monad return types
-/
variable {α β σ μ γ δ : Type} {a root : α} {b : β} {usr : μ}

/--
  An invariant on the key type used in the walker.
-/
@[expose, implicit_reducible]
def KeyInv (α : Type) := α -> Prop

/--
  An invariant on the user state in the walker.
-/
@[expose, implicit_reducible]
def StateInv (μ : Type) := μ -> Prop

namespace StateInv

@[simp]
abbrev liftState (si : StateInv μ) (δ : Type) [v : View δ μ] : StateInv δ :=
  fun usr => si (v.get usr)

end StateInv

/--
  An invariant on key-value pairs in the cache, indexed by the user state.
-/
@[expose, implicit_reducible]
def ValInv (ki : KeyInv α) (si : StateInv μ) (β : Type) :=
  ⦃s : μ⦄ -> si s -> (k : α) -> ki k -> β -> Prop

variable {ki : KeyInv α} {lt : α -> α -> Prop} {si : StateInv μ} {vi : ValInv ki si β}

namespace ValInv

@[simp]
abbrev liftState (vi : ValInv ki si β) (δ : Type) [v : View δ μ] : ValInv ki (si.liftState δ) β :=
  fun _ hsi k hki val => vi hsi k hki val

@[simp]
abbrev mapVal (vi : ValInv ki si γ) (f : β -> γ) : ValInv ki si β :=
  fun _ hsi a hki b => vi hsi a hki (f b)

end ValInv

@[expose, implicit_reducible]
def Query (σ β : Type) (ki : KeyInv α) (lt : α -> α -> Prop) (root : α) :=
  σ -> (a : α) -> ki a -> lt a root -> Option β

namespace Query
variable {query : Query σ β ki lt root}

@[expose, implicit_reducible]
def respects (query : Query σ β ki lt root) (p : (a : α) -> ki a -> β -> Prop) (s : σ) : Prop :=
  ∀ {k hki hlt v}, query s k hki hlt = some v → p k hki v

@[grind .]
theorem respects_get {p : (a : α) -> ki a -> β -> Prop} {s : σ}
      (hrespects : query.respects p s) (k : α) hki hlt h :
    p k hki ((query s k hki hlt).get h) := by
  grind [respects]

@[always_inline, specialize]
def mapVal (query : Query σ β ki lt root) (f : β -> γ) : Query σ γ ki lt root :=
  fun s a hki lt =>
    (query s a hki lt).map f

@[simp, grind =]
theorem mapVal_eq {f : β -> γ} {s a} hki hlt :
    (query.mapVal f s a hki hlt) = (query s a hki hlt).map f := by
  rfl

@[simp]
theorem respects_mapVal {hsi : si usr} {vi : ValInv ki si γ} {f : β -> γ} {s : σ} :
    query.respects (vi.mapVal f hsi) s = (query.mapVal f).respects (vi hsi) s := by
  simp [respects]

@[simp]
theorem respects_liftState [View δ μ] {usr : δ} {hsi : si.liftState δ usr} {vi : ValInv ki si β} {s : σ} :
    query.respects (vi.liftState δ hsi) s ↔ query.respects (vi hsi) s := by
  simp [respects]

end Query

attribute [local grind] Query.respects

@[expose, implicit_reducible]
def Enqueue (query : Query σ β ki lt root) :=
  (s : σ) -> (a : α) -> (hki : ki a) -> (hlt : lt a root) -> query s a hki hlt = none ->
    { s' : σ // query s' = query s }

namespace Enqueue
variable {query : Query σ β ki lt root}

@[simp]
theorem respects_enqueue {enqueue : Enqueue query}
    {p : (a : α) -> ki a -> β -> Prop} {s : σ} {a : α} {hki hlt heq} :
    query.respects p (enqueue s a hki hlt heq) ↔ query.respects p s := by
  grind

@[always_inline, specialize]
def mapVal (enq : Enqueue query) (f : β -> γ) : Enqueue (query.mapVal f) :=
  fun s a hki lt hq =>
    ⟨enq s a hki lt (by simp_all), by grind⟩

@[simp, grind =]
theorem mapVal_eq {f : β -> γ} {enq : Enqueue query} {s a} hki hlt heq :
    (enq.mapVal f s a hki hlt heq).val = (enq s a hki hlt (by simp_all)).val := by
  rfl

/--
  This captures a relationship between states that is true if they have had at least one
  and potentially multiple variables enqueued.
-/
inductive reach (enq : Enqueue query) : σ -> σ -> Prop
| init {s a} (hki := by grind) (hlt := by grind) (hq := by grind) : enq.reach s (enq s a hki hlt hq)
| trans {s s' a} (hs : enq.reach s s') (hki := by grind) (hlt := by grind) (hq := by grind) : enq.reach s (enq s' a hki hlt hq)

theorem reach.rel {enq : Enqueue query} {p : σ -> σ -> Prop} {s s'}
    (h : enq.reach s s')
    (rel : ∀ s a hki hlt hq, p s (enq s a hki hlt hq))
    (trans : ∀ a b c, p a b → p b c → p a c) :
    p s s' := by
  induction h <;> grind

@[grind .]
theorem query_of_reach {enq : Enqueue query} {s s'} (h : enq.reach s s') :
    query s' = query s := by
  induction h <;> grind

end Enqueue

section Action
variable {query : Query σ β ki lt root} {enq : Enqueue query}

/--
  A valid memo action either produces a value without modifying the state, or enqueues indices
  onto the walker state.
-/
inductive Action (usr : μ) (enq : Enqueue query) (s s' : σ) (γ : Type) : Type
| pure (val : γ) (heq : s' = s := by grind) : Action usr enq s s' γ
| enqueued (usr' : μ) (heq : usr' = usr := by grind) (h : enq.reach s s' := by grind) : Action usr enq s s' γ

variable {hsi : si usr} {s s' : σ}

namespace Action

@[always_inline]
def mapVal {f : β -> δ} : (action : Action usr (enq.mapVal f) s s' γ) -> Action usr enq s s' γ
|.pure val heq => .pure val heq
| .enqueued usr' heq h => .enqueued usr' heq <| by
  induction h with
  | init => apply Enqueue.reach.init
  | trans => apply Enqueue.reach.trans; assumption

end Action

@[ext, grind ext]
structure ActionState (hsi : si usr) (vi : ValInv ki si β) (enq : Enqueue query) (s : σ) (γ : Type) where
  state : σ
  hvi : query.respects (vi hsi) state := by grind
  action : Action usr enq s state γ

@[expose, implicit_reducible]
def ActionM (hsi : si usr) (vi : ValInv ki si β) (enq : Enqueue query) (γ : Type) :=
  (s : σ) -> query.respects (vi hsi) s -> ActionState hsi vi enq s γ

namespace ActionState
variable {action : ActionState hsi vi enq s γ}

@[always_inline, expose]
def value? (action : ActionState hsi vi enq s γ) : Option γ :=
  match _ : action.action with
  | .pure val _ => val
  | .enqueued _ _ _ => none

@[simp, grind →]
theorem value?_of_pure {v : γ} {heq} (hact : action.action = .pure v heq) :
    action.value? = v := by
  grind [value?]

@[simp, grind .]
theorem value?_of_enqueued {usr' heq hreach} (hact : action.action = .enqueued usr' heq hreach) :
    action.value? = none := by
  grind [value?]

@[simp, grind .]
theorem eq_of_value?_some {action : ActionState hsi vi enq s (μ × γ)} val :
    action.value? = some val → action.state = s := by
  grind [value?]

@[simp, grind .]
theorem reach_of_value?_none {action : ActionState hsi vi enq s (μ × γ)} :
    action.value? = none → enq.reach s action.state := by
  grind [value?]

@[always_inline]
def mapVal {vi : ValInv ki si δ} {f : β -> δ} (action : ActionState hsi vi (enq.mapVal f) s γ) :
    ActionState hsi (vi.mapVal f) enq s γ :=
  { action with
    hvi := by simp [@action.hvi]
    action := action.action.mapVal
  }

end ActionState

namespace ActionM
open ActionState

@[always_inline]
def mapVal {vi : ValInv ki si δ} {f : β -> δ} (action : ActionM hsi vi (enq.mapVal f) γ) :
    ActionM hsi (vi.mapVal f) enq γ :=
  fun s hs =>
    (action s (by simp at hs; trivial)).mapVal

@[always_inline]
instance : Monad (ActionM hsi vi enq) where
  pure x s hvi := ⟨s, hvi, .pure x⟩
  bind x f s hvi :=
    let a := x s hvi
    match _ : a.action with
    | .pure val heq => cast (by grind only) (f val a.state (by grind))
    | .enqueued usr heq h => { a with action := .enqueued usr heq }

variable {hvi : query.respects (vi hsi) s}

@[simp]
theorem value?_dite {c : Prop} [Decidable c] {a : c -> ActionM hsi vi enq γ} {b : ¬c -> ActionM hsi vi enq γ} :
    ((dite c a b) s hvi).value? =
      dite c
        (fun h => (a h s hvi).value?)
        (fun h => (b h s hvi).value?) := by
  grind

@[local simp, local grind =]
theorem bind_eq {a : ActionM hsi vi enq δ} {b : δ -> ActionM hsi vi enq γ} :
  (a >>= b) s hvi =
    let va := a s hvi
    match _ : va.action with
    | .enqueued _ _ _   => ⟨va.state, va.hvi, .enqueued usr rfl (by grind)⟩
    | .pure val _ =>
      let vb := b val s hvi
      match _ : vb.action with
      | .enqueued _ _ _ => ⟨vb.state, vb.hvi, .enqueued usr rfl (by grind)⟩
      | .pure val _     => ⟨s, hvi, .pure val⟩ := by
  simp only [bind]
  grind only

@[simp, grind =]
theorem value?_pure {val : γ} :
    ((pure val : ActionM hsi vi enq _) s hvi).value? = val := by
  rfl

@[simp, grind =]
theorem value?_bind {a : ActionM hsi vi enq δ} {b : δ -> ActionM hsi vi enq γ} :
    ((a >>= b) s hvi).value? =
      (a s hvi).value? >>= (fun x => (b x s hvi).value?) := by
  grind [value?]

/--
  Try to lookup a single value from the cache, enqueuing it to be processed before returning
  to this node if it is not found.
-/
@[always_inline, specialize]
def get (a : α) (hki : ki a := by grind) (hlt : lt a root := by grind) : ActionM hsi vi enq { val : β // vi hsi a hki val } :=
  fun s hvi =>
    match _ : query s a hki hlt with
    | some v => ⟨s, hvi, .pure ⟨v, by grind⟩⟩
    | none => ⟨enq s a hki (by grind) (by grind), by grind, .enqueued usr rfl .init⟩

@[simp, grind =]
theorem value?_get {a : α} (hki : ki a) (hlt : lt a root) :
    ((get a hki hlt (enq := enq)) s hvi).value? = (query s a hki hlt).attachWith _ (by grind) := by
  simp only [get]
  split
  next heq => simp [heq, value?]
  next heq => simp [heq, value?]

@[always_inline, specialize]
def get2 (a b : α) (hkia : ki a := by grind) (hkib : ki b := by grind)
    (hlta : lt a root := by grind) (hltb : lt b root := by grind) :
    ActionM hsi vi enq ({ val : β // vi hsi a hkia val } × { val : β // vi hsi b hkib val }) :=
  fun s hvi =>
    let va := query s a hkia hlta
    let vb := query s b hkib hltb
    let enq s a (hki := by grind) (hlt := by grind) (hq := by grind) := enq s a hki hlt hq
    match _ : va, _ : vb with
    | some va, some vb => ⟨s, hvi, .pure (⟨va, by grind⟩, ⟨vb, by grind⟩)⟩
    | none, some _ => ⟨enq s a, by grind, .enqueued usr rfl .init⟩
    | some _, none => ⟨enq s b, by grind, .enqueued usr rfl .init⟩
    | none, none => ⟨enq (enq s a) b, by grind, .enqueued usr rfl (by subst enq; exact .trans .init)⟩

/--
  Returns a value paired with a user state, using the default user state registered for the action.
-/
@[always_inline]
def just (val : γ) : ActionM hsi vi enq (μ × γ) :=
  return (usr, val)

@[simp, grind =]
theorem value?_just {val : γ} :
    ((just val : ActionM hsi vi enq (μ × γ)) s hvi).value? = (usr, val) := by
  simp [just]

@[always_inline]
def pair (a : δ) (b : γ): ActionM hsi vi enq (δ × γ) :=
  return (a, b)

@[simp, grind =]
theorem value?_pair {a : δ} {b : γ} :
    ((pair a b : ActionM hsi vi enq (δ × γ)) s hvi).value? = (a, b) := by
  simp [pair]

end ActionM
end Action

set_option linter.unusedVariables false in
/--
  A user provided visitor function defines the transfer function to compute the value at a given
  node. It can query earlier nodes with actions in ActionM.
-/
@[expose, implicit_reducible]
def Visitor {si : StateInv μ} {ki : KeyInv α} (vi : ValInv ki si β) (lt : α -> α -> Prop) :=
  ⦃σ : Type⦄ -> (state : μ) -> (root : α) ->
    {hroot : ki root} ->
    {hsi : si state} ->
    {query : Query σ β ki lt root} -> {enq : Enqueue query} ->
      ActionM hsi vi enq (μ × β)

/--
  The metadata required to reason about the correctness of a visitor.
-/
structure VisitorInfo (α : Type) (β : Type := Unit) (μ : Type := Unit) where
  lt : α -> α -> Prop

  keyInv : KeyInv α := fun _ => True
  stateInv : StateInv μ := fun _ => True
  valInv : ValInv keyInv stateInv β := fun _ _ _ _ _ => True

@[simp, grind]
abbrev VisitorInfo.visitor (info : VisitorInfo α β μ) :=
  Visitor info.valInv info.lt

class WFVisitor [Class.FinitePartialOrder lt] (visitor : Visitor vi lt) where
  stateInv
      {σ : Type} (state : μ) (root : α)
      {hroot : ki root}
      {hsi : si state}
      {query : Query σ β ki lt root} {enq : Enqueue query}
      {walk : σ} {hvi : query.respects (vi hsi) walk} :
    let motivem actionm := ∀ hpure, si (actionm.value?.get hpure |>.fst)
    let motive action := motivem (action walk hvi)
    let action := visitor state root (hroot := hroot) (enq := enq)
    motive action

  valInv
      {σ : Type} (state : μ) (root : α)
      {hroot : ki root}
      {hsi : si state}
      {query : Query σ β ki lt root} {enq : Enqueue query}
      {walk : σ} {hvi : query.respects (vi hsi) walk} :
    let motivem actionm :=
      ∀ hpure hsi,
        vi (s := actionm.value?.get hpure |>.fst) hsi root hroot (actionm.value?.get hpure |>.snd)
    let motive action := motivem (action walk hvi)
    let action := visitor state root (hroot := hroot) (enq := enq)
    motive action

  cachePreservation
      {σ : Type} (state : μ) (root key : α) (value : β)
      {hroot : ki root}
      {hki : ki key}
      {hsi : si state}
      (valInv : vi hsi key hki value)
      {query : Query σ β ki lt root} {enq : Enqueue query}
      {walk : σ} {hvi : query.respects (vi hsi) walk} :
    let motivem actionm :=
      ∀ hpure hsi,
        vi (s := actionm.value?.get hpure |>.fst) hsi key hki value
    let motive action := motivem (action walk hvi)
    let action := visitor state root (hroot := hroot) (enq := enq)
    motive action

namespace Visitor

namespace liftState
variable {query : Query σ β ki lt root} {enq : Enqueue query}

@[ext, grind ext]
private structure Result (enq : Enqueue query) (old : σ) (usr usr' : μ) where
  state : σ
  value : Option β
  hsome : value.isSome → state = old := by grind
  hreach : value.isNone → enq.reach old state := by grind
  hnone : value.isNone → usr = usr' := by grind

end liftState

open liftState in
@[always_inline, specialize]
def liftState (visitor : Visitor vi lt) (δ : Type) [view : MutView δ μ] :
    Visitor (vi.liftState δ) lt :=
  fun σ usr root hroot hsi query enq state hvi =>
    let (eq:=_) ⟨usr', res⟩ : (usr' : _) × Result enq state (view.get usr) (view.get usr') :=
      view.modifyD usr fun inner hget =>
        let action := @visitor σ inner root hroot (hget ▸ hsi) query enq state (by grind)
        match action.action with
        | .pure (usr', val) _ => ⟨usr', { action with value := val }⟩
        | .enqueued usr' _ _ => ⟨usr', { action with value := none }⟩

    match _ : res.value with
    | some val => { res with action := .pure (usr', val) }
    | none => { res with action := .enqueued usr' }

@[simp, grind .]
theorem value?_isSome_liftState {visitor : Visitor vi lt} {δ : Type} [v : MutView δ μ]
      {state : δ} {hroot : ki root} {hsi : si.liftState δ state} {query : Query σ β ki lt root} {enq : Enqueue query}
      {walk : σ} {hvi} :
    (((visitor.liftState δ) (hsi := hsi) (hroot := hroot) (enq := enq)) walk hvi).value?.isSome →
    (((visitor) (state := v.get state) (hsi := hsi) (hroot := hroot) (enq := enq)) walk hvi).value?.isSome := by
  grind [liftState]

@[simp, grind =]
theorem fst_get_liftState {visitor : Visitor vi lt} {δ : Type} [v : MutView δ μ]
      {state : δ} {hroot : ki root} {hsi : si.liftState δ state} {query : Query σ β ki lt root} {enq : Enqueue query}
      {walk : σ} {hvi hpure} :
    ((((visitor.liftState δ) (hsi := hsi) (hroot := hroot) (enq := enq)) walk hvi).value?.get hpure).fst =
      v.set state (((visitor (state := v.get state) (hsi := hsi) (hroot := hroot) (enq := enq)) walk hvi).value?.get (by grind)).fst := by
  grind [liftState]

@[simp, grind =]
theorem snd_get_liftState {visitor : Visitor vi lt} {δ : Type} [v : MutView δ μ]
      {state : δ} {hroot : ki root} {hsi : si.liftState δ state} {query : Query σ β ki lt root} {enq : Enqueue query}
      {walk : σ} {hvi hpure} :
    ((((visitor.liftState δ) (hsi := hsi) (hroot := hroot) (enq := enq)) walk hvi).value?.get hpure).snd =
      (((visitor (state := v.get state) (hsi := hsi) (hroot := hroot) (enq := enq)) walk hvi).value?.get (by grind)).snd := by
  grind [liftState]

instance [MutView δ μ] [Class.FinitePartialOrder lt] {visitor : Visitor vi lt}
    [wf : WFVisitor visitor] :
    WFVisitor (liftState visitor δ) where
  stateInv := by simp [wf.stateInv]
  valInv := by grind [wf.valInv]
  cachePreservation := by grind [wf.cachePreservation]

end Visitor

/--
  The walker class defines a generic incremental memoizer walker that runs a `Visitor` at a given
  node.
-/
class Walker (visitor : outParam (Visitor vi lt)) (σ : Type) where
  new : (s : μ) -> (h : si s := by grind) -> σ
  state : σ -> μ
  visit : σ -> (k : α) -> (hki : ki k := by grind) -> (σ × β)

class WFWalker (visitor : outParam (Visitor vi lt)) (σ : Type) [Map α β σ]
    extends Walker visitor σ where
  stateInv s : si (state s)
  valInv s k hki : vi (stateInv (visit s k hki).fst) k hki (visit s k hki).snd

  mem_fst_visit s k hki : k ∈ (visit s k hki).fst
  snd_visit_eq s k hki : (visit s k hki).snd = (visit s k hki).fst[k]
  visit_mono s k hki : s ≤ (visit s k hki).fst

attribute [grind! .] WFWalker.stateInv WFWalker.valInv WFWalker.visit_mono
attribute [simp, grind .] WFWalker.mem_fst_visit
attribute [simp, grind =] WFWalker.snd_visit_eq

structure DFSWalker (visitor : Visitor vi lt) (cache : Type) [Map α β cache] where
  cache : cache
  usr : μ
  hsi : si usr
  hvi : ∀ k hki (h : k ∈ cache), vi hsi k hki cache[k]

namespace DFSWalker
variable {visitor : Visitor vi lt} {cache : Type}
variable [Map α β cache] [Map.DecidableMem cache]

/--
  A restricted view of the state for lookups.
-/
structure LookupState (cache : Type) [Map α β cache] where
  cache : cache
  stack : Array α

namespace LookupState

@[always_inline, specialize]
abbrev query (cache : Type) ki lt (root : α) [Map α β cache] [Map.DecidableMem cache] : Query (LookupState cache) β ki lt root :=
  fun s idx _ _ =>
    s.cache[idx]?

@[always_inline, specialize]
abbrev enqueue (cache : Type) ki lt root [Map α β cache] [Map.DecidableMem cache] : Enqueue (query cache ki lt root) :=
  fun s key _ _ _ =>
    ⟨{ s with stack := s.stack.push key }, by grind⟩

@[simp, grind →]
theorem cache_reach {s s'} (h : (enqueue cache ki lt root).reach s s') :
    s'.cache = s.cache := by
  apply Enqueue.reach.rel h <;> grind only

theorem mem_stack_or_lt_of_reach {s s'} {n : α} (h : (enqueue cache ki lt root).reach s s') (mem : n ∈ s'.stack) :
    n ∈ s.stack ∨ lt n root := by
  revert mem
  apply Enqueue.reach.rel h
  <;> grind

theorem mem_stack_or_ki_of_reach {s s'} {n : α} (h : (enqueue cache ki lt root).reach s s') (mem : n ∈ s'.stack) :
    n ∈ s.stack ∨ ki n := by
  revert mem
  apply Enqueue.reach.rel h
  <;> grind

@[simp, grind .]
theorem mem_stack_reach {s s'} {n : α} (h : (enqueue cache ki lt root).reach s s') (mem : n ∈ s.stack) :
    n ∈ s'.stack := by
  revert mem
  apply Enqueue.reach.rel h
  <;> grind

@[simp]
theorem countP_cache_reach {s s'} (h : (enqueue cache ki lt root).reach s s') :
    s'.stack.countP (· ∈ s'.cache) = s.stack.countP (· ∈ s.cache) := by
  apply Enqueue.reach.rel h
  · grind [Array.countP_push]
  · grind only

@[grind .]
theorem back?_getD_lt_reach {s s'} {root' : α} (h : (enqueue cache ki lt root).reach s s') :
    lt (s'.stack.back?.getD root') root := by
  apply Enqueue.reach.rel h
  · grind
  · grind

end LookupState

structure State (visitor : Visitor vi lt) [fin : Class.FinitePartialOrder lt] (cache : Type) (root : α)
    [Map α β cache] extends DFSWalker visitor cache where
  stack : Array α
  stackInv : ∀ x ∈ stack, ki x
  stackOrdered : ∀ x ∈ stack, fin.le x root

namespace State
variable [fin : Class.FinitePartialOrder lt] [wf : WFVisitor visitor] {walker : DFSWalker visitor cache}
variable {s : State visitor cache root} [Map.Insert cache]

def new (walker : DFSWalker visitor cache) (root : α) (hroot : ki root := by grind) :
    State visitor cache root :=
  { walker with
    stack := #[root],
    stackInv := by grind,
    stackOrdered := by simp
  }

abbrev Visit (cache : Type) [Map α β cache] [Map.DecidableMem cache] :=
  (state : μ) -> (root : α) -> (hroot : ki root) -> (hsi : si state) ->
    ActionM hsi vi (LookupState.enqueue cache ki lt root) (μ × β)

def measure (s : State visitor cache root) : Nat × Nat × Nat :=
  (
    -- The number of values lt the root that are not in the cache yet decreases
    (fin.le_list root).countP (· ∉ s.cache),
    -- The number of values in the stack that are already in the cache decreases
    s.stack.countP (· ∈ s.cache),
    -- The back index of the stack decreases
    fin.measure (s.stack.back?.getD root)
  )

@[always_inline, specialize]
def visit (s : State visitor cache root) (n : α) (visit : Visit cache)
    (h : s.stack.back? = n := by grind) (hvisit : visit = (visitor · · (hroot := ·) (hsi := ·)) := by grind) :
    State visitor cache root :=
  have hki := s.stackInv n (by grind)
  have hvi := by have := s.hvi; grind
  let res := visit s.usr n hki s.hsi { s with } hvi

  match _ : res.action with
  | .enqueued usr _ _ =>
    { s with
      cache := res.state.cache
      stack := res.state.stack
      usr := usr
      hvi := by have := s.hvi; grind only [→ LookupState.cache_reach]
      hsi := by grind
      stackInv := by
        grind [s.stackInv, → LookupState.mem_stack_or_ki_of_reach]
      stackOrdered := by
        have : fin.le n root := by grind [s.stackOrdered]
        grind [s.stackOrdered, fin.trans, → LookupState.mem_stack_or_lt_of_reach]
    }
  | .pure (usr, val) _ =>
    { s with
      cache := Map.insert res.state.cache n val
      stack := res.state.stack.pop
      usr := usr
      hvi k := by
        intro hki' hmem
        have := s.hvi k hki'
        have := @wf.valInv (state := s.usr) (hroot := hki) (hvi := hvi)
        have := @wf.cachePreservation (state := s.usr) (hroot := hki) (hvi := hvi) (hki := hki')
        grind [ActionState.value?]
      hsi := by
        have := @wf.stateInv (state := s.usr) (hroot := hki) (hvi := hvi)
        grind [ActionState.value?]
      stackInv := by grind [s.stackInv]
      stackOrdered := by grind [s.stackOrdered]
    }

@[simp, grind .]
theorem measure_visit {n : α} {visit h hvisit} {hmem : n ∉ s.cache} :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s.visit n visit h hvisit).measure s.measure := by
  have : fin.le n root := by grind [s.stackOrdered]
  fun_cases visit
  next hreach _ =>
    apply Prod.Lex.right'
    · grind
    · apply Prod.Lex.right'
      · grind [LookupState.countP_cache_reach hreach]
      · apply fin.measure_lt
        grind
  next heq _ =>
    apply Prod.Lex.left
    classical
    simp only [heq, Class.FinitePartialOrder.le_list]
    simp only [Map.mem_insert, Bool.decide_and, not_or, and_comm]
    simp only [List.countP_eq_length_filter, ← List.filter_filter,List.length_filter_lt_length_iff_exists]
    grind

@[simp, grind .]
theorem mem_cache_visit_of_mem_cache {n x : α} {visit h hvisit} (mem : x ∈ s.cache) :
    x ∈ (s.visit n visit h hvisit).cache := by
  fun_cases visit <;> grind

@[simp, grind .]
theorem mem_cache_visit_of_mem_stack {n x : α} {visit h hvisit} (mem : x ∈ s.stack) :
    x ∈ (s.visit n visit h hvisit).stack ∨ x ∈ (s.visit n visit h hvisit).cache := by
  fun_cases visit
  · grind
  · grind [Array.mem_iff_getElem]

@[grind .]
theorem ext_mono_visit {n : α} (hmem : n ∉ s.cache) {visit h hvisit} :
    s.cache ≤ (s.visit n visit h hvisit).cache := by
  fun_cases visit <;> grind

@[always_inline, specialize]
def step (s : State visitor cache root) (n : α) (visit : Visit cache)
    (h : s.stack.back? = n := by grind) (hvisit : visit = (visitor · · (hroot := ·) (hsi := ·)) := by grind) :
    State visitor cache root :=
  match _ : s.cache[n]? with
  | some _ =>
    { s with
      stack := s.stack.pop,
      stackInv := by grind [s.stackInv],
      stackOrdered := by grind [s.stackOrdered]
    }
  | none => s.visit n visit

@[simp, grind .]
theorem measure_step {n : α} {visit h hvisit} :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (s.step n visit h hvisit).measure s.measure := by
  fun_cases step
  · apply Prod.Lex.right'
    · grind
    · apply Prod.Lex.left
      simp
      apply Nat.sub_lt
      · grind [Array.countP_pos_iff]
      · grind
  · grind

@[simp, grind .]
theorem mem_cache_step_of_mem_cache {n x : α} {visit h hvisit} (mem : x ∈ s.cache) :
    x ∈ (s.step n visit h hvisit).cache := by
  fun_cases step <;> grind

@[simp, grind .]
theorem mem_cache_step_of_mem_stack {n x : α} {visit h hvisit} (mem : x ∈ s.stack) :
    x ∈ (s.step n visit h hvisit).stack ∨ x ∈ (s.step n visit h hvisit).cache := by
  fun_cases step
  · grind [Array.mem_iff_getElem]
  · grind

@[grind .]
theorem map_mono_step {n : α} {visit h hvisit} :
    s.cache ≤ (s.step n visit h hvisit).cache := by
  fun_cases step <;> grind

@[always_inline, specialize]
private def walk.rebuildDFSWalker (walker : DFSWalker visitor cache)
    (cache' : cache) (usr : μ)
    (hcache : walker.cache = cache' := by grind)
    (husr : walker.usr = usr := by grind) :
    DFSWalker visitor cache :=
  { cache := cache',
    usr,
    hsi := by grind [walker.hsi]
    hvi := by grind [walker.hvi]
  }

omit wf fin [Map.DecidableMem cache] [Map.Insert cache] in
@[simp, grind =]
private theorem walk.rebuildDFSWalker_eq (walker : DFSWalker visitor cache) cache' usr hcache husr :
    rebuildDFSWalker walker cache' usr hcache husr = walker := by
  simp [rebuildDFSWalker, ←hcache, ←husr]

open walk in
@[always_inline, specialize]
private def walk.rebuildState (s : State visitor cache root)
    (cache' : cache) (usr : μ) (stack : Array α)
    (hcache : s.cache = cache' := by grind)
    (husr : s.usr = usr := by grind)
    (hstack : s.stack = stack := by grind) :
    State visitor cache root := by
  let walker := rebuildDFSWalker s.toDFSWalker cache' usr
  apply State.mk walker stack
  <;> simp only [←hstack]
  · refine s.stackInv
  · refine s.stackOrdered

omit wf [Map.DecidableMem cache] [Map.Insert cache] in
@[simp, grind =]
private theorem walk.rebuildState_eq (s : State visitor cache root)
      cache' usr stack hcache husr hstack :
    rebuildState s cache' usr stack hcache husr hstack = s := by
  simp [rebuildState, ←hcache, ←husr, ←hstack]

@[always_inline, specialize]
private def walk.walkSpec (s : State visitor cache root) (visit : Visit cache)
    (hvisit : visit = (visitor · · (hroot := ·) (hsi := ·)) := by grind) :
    State visitor cache root :=
  go s s.cache s.usr s.stack
where
  @[specialize]
  go (s : State visitor cache root)
      (cache' : cache) (usr : μ) (stack : Array α)
      (hcache : s.cache = cache' := by grind)
      (husr : s.usr = usr := by grind)
      (hstack : s.stack = stack := by grind) :
      State visitor cache root :=
    let s' := rebuildState s cache' usr stack
    match _ : s'.stack.back? with
    | none => s'
    | some n =>
      let s' := s'.step n visit
      go s' s'.cache s'.usr s'.stack
  termination_by s.measure

open walk in
/-
  We provide a custom implementation of the actual walker loop that doesn't box its arguments,
  which when combined with liberal inlining allows the whole loop to be inlined into one loop
  without boxing.
-/
@[always_inline, specialize]
private def walk (s : State visitor cache root) : State visitor cache root :=
  walk.walkSpec s (visitor · · (hroot := ·) (hsi := ·))

def walkSlow (s : State visitor cache root) : State visitor cache root :=
  match _ : s.stack.back? with
  | none => s
  | some n =>
    let s' := (s.step n (visitor · · (hroot := ·) (hsi := ·)))
    walkSlow s'
termination_by s.measure

@[simp, grind =]
private theorem walk_eq_walkSlow :
    s.walk = s.walkSlow := by
  unfold walk walk.walkSpec
  fun_induction walkSlow
  <;> unfold walk.walkSpec.go
  <;> grind

@[simp, grind .]
theorem mem_cache_walkSlow_of_mem_cache {n : α} (mem : n ∈ s.cache) :
    n ∈ s.walkSlow.cache := by
  fun_induction walkSlow <;> grind

@[simp, grind .]
theorem mem_cache_walkSlow_of_mem_stack {n : α} (mem : n ∈ s.stack) :
    n ∈ s.walkSlow.cache := by
  fun_induction walkSlow <;> grind

@[grind .]
theorem mono_walkSlow (s : State visitor cache root) :
    s.cache ≤ s.walkSlow.cache := by
  fun_induction walkSlow
  · grind
  next s _ _ s' ih =>
    suffices s.cache ≤ s'.cache by grind
    grind

end State

variable [Class.FinitePartialOrder lt] [wf : WFVisitor visitor] [Map.Insert cache]

@[always_inline, specialize]
def visit (s : DFSWalker visitor cache) (root : α) (hroot : ki root := by grind) :
    DFSWalker visitor cache × β :=
  match s.cache[root]? with
  | some v => (s, v)
  | none =>
    let s := State.new s root hroot |>.walk
    let walker := s.toDFSWalker
    ⟨walker, walker.cache[root]?.get <| by simp [walker, s, State.new]⟩

@[always_inline, specialize]
instance : Map α β (DFSWalker visitor cache) where
  mem map k := k ∈ map.cache
  map map k h := map.cache[k]
  size map := Map.size map.cache

instance : Map.DecidableMem (DFSWalker visitor cache) := by
  simp only [Map.DecidableMem, Map.mem]
  infer_instance

omit [Map.DecidableMem cache] [Class.FinitePartialOrder lt] wf [Map.Insert cache]  in
@[local simp, local grind =]
theorem mem_iff {walker : DFSWalker visitor cache} {k : α} :
    k ∈ walker ↔ k ∈ walker.cache := by
  rfl

omit [Map.DecidableMem cache] [Class.FinitePartialOrder lt] wf [Map.Insert cache]  in
@[local simp, local grind =]
theorem getElem_eq {walker : DFSWalker visitor cache} {k : α} h :
    walker[k]'h = walker.cache[k] := by
  rfl

omit [Map.DecidableMem cache] [Class.FinitePartialOrder lt] wf [Map.Insert cache]  in
@[local simp, local grind =]
theorem size_eq {walker : DFSWalker visitor cache} :
    Map.size walker = Map.size walker.cache := by
  rfl

@[always_inline, specialize]
instance instWalker [Map.Empty cache] : WFWalker visitor (DFSWalker visitor cache) where
  new usr hsi := { cache := Map.empty, usr, hsi, hvi := by simp }
  state := (·.usr)
  visit s k hki := visit s k hki

  stateInv s := s.hsi
  valInv s k := by
    intros
    fun_cases visit
    · have := s.hvi; grind
    next s walker => have := walker.hvi; grind

  mem_fst_visit := by grind [visit]
  snd_visit_eq := by grind [visit]
  visit_mono := by
    intro s k hki
    fun_cases visit
    · grind
    · have := State.mono_walkSlow (State.new s k hki)
      suffices s.cache ≤ (State.new s k hki).cache by constructor <;> grind
      grind [State.new]

end DFSWalker

set_option warn.classDefReducibility false in
@[always_inline, specialize]
def dfsWalker (visitor : Visitor vi lt) [Class.FinitePartialOrder lt] [WFVisitor visitor] (cache : Type)
      [Map α β cache] [Map.DecidableMem cache] [Map.Insert cache] [Map.Empty cache] :
    WFWalker visitor (DFSWalker visitor cache) :=
  DFSWalker.instWalker

set_option warn.classDefReducibility false in
@[always_inline, specialize]
def dfsHashWalker [BEq α] [LawfulBEq α] [Hashable α] (visitor : Visitor vi lt)
      [Class.FinitePartialOrder lt] [WFVisitor visitor] :
    WFWalker visitor (DFSWalker visitor (Std.HashMap α β)) :=
  DFSWalker.instWalker

set_option warn.classDefReducibility false in
@[always_inline, specialize]
def dfsArrayWalker {γ : Type _} [DecidableEq γ] [Class.Injection α Nat] [Class.Niche β γ]
    (visitor : Visitor vi lt) [Class.FinitePartialOrder lt] [WFVisitor visitor] :
    WFWalker visitor (DFSWalker visitor (Data.ArrayNicheMap α β)) :=
  DFSWalker.instWalker

end Valaig.Data.Memo
