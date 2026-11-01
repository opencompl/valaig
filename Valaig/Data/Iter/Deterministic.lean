module

public import Init.Data.Iterators.Lemmas.Basic
import Valaig.ForLean.Iter

public section
namespace Valaig.Data.Iter

/--
  A deterministic wrapper for non-monadic iterators (`Std.Iter`). These are by definition
  deterministic, but may have an over approximate definition for `Std.Iterator.IsPlausibleStep`. This
  wrapper defines `IsPlausibleStep` true iff the step is actually produced by the wrapped iterator.
  This makes the plausibility definitions precise.

  We provide a `forIn'` instance for any `Std.Iter` using this wrapper that provides a proof that
  each element is in `it.toList`.
-/
structure Deterministic (α β : Type w) where
  inner : @Std.Iter α β

namespace Deterministic
variable {α β : Type w} {m : Type w -> Type w'}

@[always_inline]
def wrap : @Std.Iter α β -> @Std.Iter (Deterministic α β) β :=
  Std.Iter.mk ∘ Deterministic.mk

@[local simp, local grind =]
private theorem wrap_eq {it : @Std.Iter α β} :
    wrap it = (Std.Iter.mk ∘ Deterministic.mk) it := by
  rfl

@[always_inline]
def wrapM : @Std.Iter α β -> @Std.IterM (Deterministic α β) m β :=
  Std.IterM.mk ∘ Deterministic.mk

@[local simp, local grind =]
private theorem wrapM_eq {it : @Std.Iter α β} :
    (wrapM it : Std.IterM m β) = (Std.IterM.mk ∘ Deterministic.mk) it := by
  rfl

variable [Std.Iterator α Id β] [Pure m]

@[always_inline]
def step (it : @Std.IterM (Deterministic α β) m β) : Std.IterStep (@Std.IterM (Deterministic α β) m β) β :=
  it.internalState.inner.step.val.mapIterator wrapM

@[always_inline]
instance instIterator (α β : Type w) (m : Type w -> Type w') [Pure m] [Std.Iterator α Id β] :
    Std.Iterator (Deterministic α β) m β where
  IsPlausibleStep it step := Deterministic.step it = step
  step it := pure <| .deflate <| ⟨Deterministic.step it, by rfl⟩

attribute [local ext, local grind ext] Std.Iter Std.IterM Deterministic
attribute [local grind] Std.Iter.toIterM Deterministic.step Std.Iter.IsPlausibleSuccessorOf
attribute [local grind =] Std.Iter.isPlausibleOutput_iff_exists
attribute [local grind =_] Std.Iter.isPlausibleIndirectOutput_iff_isPlausibleIndirectOutput_toIterM

theorem IsPlausibleStep_iff {it : @Std.IterM (Deterministic α β) m β} {step} :
    it.IsPlausibleStep step ↔ Deterministic.step it = step := by
  rfl

@[local grind =]
theorem IsPlausibleStep_iff_inner {it : @Std.IterM (Deterministic α β) m β} {step} :
    it.IsPlausibleStep step ↔ step = it.internalState.inner.step.val.mapIterator wrapM := by
  simp only [IsPlausibleStep_iff]
  grind

theorem IsPlausibleStep_inner_of {it : @Std.IterM (Deterministic α β) m β} {step} (h : it.IsPlausibleStep step) :
    it.internalState.inner.IsPlausibleStep (step.mapIterator (·.internalState.inner)) := by
  grind

@[local grind =]
theorem step_val_eq_inner {it : @Std.Iter (Deterministic α β) β} :
    it.step.val = it.internalState.inner.step.val.mapIterator wrap := by
  grind

@[local grind =]
theorem IsPlausibleSuccessorOf_iff_inner_successor {it it' : @Std.IterM (Deterministic α β) m β} :
    it'.IsPlausibleSuccessorOf it ↔ it.internalState.inner.step.val.successor = some it'.internalState.inner := by
  rw [Std.IterM.IsPlausibleSuccessorOf]
  constructor
  · grind
  · intro h
    exists it.internalState.inner.step.val.mapIterator wrapM
    grind

@[local grind =]
theorem IsPlausibleSuccessorOf_iff {it it' : @Std.Iter (Deterministic α β) β} :
    it'.IsPlausibleSuccessorOf it ↔ it.step.val.successor = some it' := by
  grind

@[local grind .]
theorem IsPlausibleSuccessorOf_inner_of {it it' : @Std.IterM (Deterministic α β) m β} (h : it'.IsPlausibleSuccessorOf it) :
    it'.internalState.inner.IsPlausibleSuccessorOf it.internalState.inner := by
  grind [Std.Iter.isPlausibleSuccessorOf_iff_exists]

@[local grind =]
theorem IsPlausibleOutput_iff_inner {it : @Std.IterM (Deterministic α β) m β} {out : β} :
    it.IsPlausibleOutput out ↔ ∃ it', it.internalState.inner.step.val = (.yield it' out) := by
  simp only [Std.IterM.IsPlausibleOutput, IsPlausibleStep_iff_inner, Iter.mapIterator_eq]
  split <;> simp <;> grind

@[local grind =]
theorem IsPlausibleOutput_iff [Std.Iterators.Finite α Id] {it : @Std.Iter (Deterministic α β) β} {out : β} :
    it.IsPlausibleOutput out ↔ ∃ it', it.step.val = (.yield it' out) := by
  grind

theorem IsPlausibleOutput_inner_of {it : @Std.IterM (Deterministic α β) m β} {out : β} (h : it.IsPlausibleOutput out) :
    it.internalState.inner.IsPlausibleOutput out := by
  grind

def instFinitenessRelation [Std.Iterators.Finite α Id] : Std.Iterators.FinitenessRelation (Deterministic α β) m where
  Rel := InvImage Std.Iter.IsPlausibleSuccessorOf (·.internalState.inner)
  wf := InvImage.wf _ Std.Iterators.Finite.wf_of_id
  subrelation {it it'} h := by simp_wf; grind

instance [Std.Iterators.Finite α Id] : Std.Iterators.Finite (Deterministic α β) m := by
  exact .of_finitenessRelation instFinitenessRelation

@[always_inline]
instance instIteratorLoop [Monad m] [Monad n] :
    Std.IteratorLoop (Deterministic α β) m n :=
  .defaultImplementation

@[simp, grind =]
theorem IsPlausibleIndirectOutput_iff [Std.Iterators.Finite α Id] {it : @Std.Iter (Deterministic α β) β} {out : β} :
    it.IsPlausibleIndirectOutput out ↔ out ∈ it.toList := by
  constructor
  · intro h
    induction h <;> grind [Std.Iter.toList_eq_match_step]
  · exact Std.Iter.isPlausibleIndirectOutput_of_mem_toList

@[local grind =]
theorem toList_eq_toList_inner [Std.Iterators.Finite α Id] {it : @Std.Iter (Deterministic α β) β} :
    it.toList = it.internalState.inner.toList := by
  induction it using Std.Iter.inductSteps
  grind [Std.Iter.toList_eq_match_step]

@[simp, grind =]
theorem wrap_toList_eq_toList [Std.Iterators.Finite α Id] {it : @Std.Iter α β} :
    (wrap it).toList = it.toList := by
  simp [toList_eq_toList_inner]

-- TODO: This should ideally be a def not an instance but this seems to break grind
instance instMemToList : Membership β (@Std.Iter α β) where
  mem it out := out ∈ it.toList

@[simp, grind =]
theorem instMemToList_iff {it : @Std.Iter α β} {out : β} :
    instMemToList.mem it out ↔ out ∈ it.toList := by
  rfl

@[always_inline]
instance instForIn' {n : Type _ -> Type _} [Monad n] [Std.Iterators.Finite α Id] :
    ForIn' n (@Std.Iter α β) β instMemToList where
  forIn' it init f :=
    Std.IteratorLoop.finiteForIn' (fun _ _ f c => f c.run)
      |>.forIn' (wrap it).toIterM init
        fun out h acc => f out (by grind) acc

end Deterministic

end Valaig.Data.Iter
