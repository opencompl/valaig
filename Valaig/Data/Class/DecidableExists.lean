module

public section
namespace Valaig.Data.Class.DecidableExists

/--
  A matcher for a value in an expression is an optional value and residue expression, such that
  iff the expression holds the value is the only value that could satisfy the expression and
  the residue holds on this value.

  e.g. in `fun n => m = n ∧ n > 5`, the value is `some m` and residue condition is `fun n => n > 5`.
  This allows decidability of expressions like `∃ n, m = n ∧ n > 5` as `n > 5`.
-/
class Matcher {α : Type _} (f : α -> Prop) (v : outParam (Option α))
    (r : outParam ((a : α) -> v = some a -> Prop)) where
  h a : f a ↔ ∃ h, r a h := by grind

attribute [grind .] Matcher.h

namespace Matcher
variable {α β : Sort _} (f : α -> Prop) {v : Option α} {r : (a : α) -> v = some a -> Prop}

instance {a : α} : Matcher (a = ·) a (fun _ _ => True) where
instance {a : α} : Matcher (· = a) a (fun _ _ => True) where

/--
  Match in left hand side of and.
-/
instance [m : Matcher f v r] {g : α -> Prop} :
  Matcher (fun a => f a ∧ g a) v (fun a h => r a h ∧ g a) where

/--
  Match in right hand side of and. This is low priority as left hand side matching is preferred,
  preserving more of the early return expected form an and.
-/
instance (priority := low) [m : Matcher f v r] {g : α -> Prop} :
  Matcher (fun a => g a ∧ f a) v (fun a h => g a ∧ r a h) where

/--
  Match a value from the body of an Exists, where the body is dependent on both the quantified
  variable and the match. The quantified variable is matched before the value.

  The values are parameteried by a number of dummy parameters to help Lean's metavariable synthesis
  by allowing the values to depend on parts of the body if they are independent of the quantified
  variable. This is a hack and probably has better solutions.
-/
instance {f : β -> α -> Prop} {α₁ α₂ β₁ β₂ : Sort _}
    {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    {v : α₁ -> α₂ -> Option α} {v' : α -> β₁ -> β₂ -> Option β}
    {r : β -> (a : α) -> v a₁ a₂ = some a -> Prop}
    {r' : (a : α) -> v a₁ a₂ = some a -> (b : β) -> v' a b₁ b₂ = some b -> Prop}
    [ma : ∀ b, Matcher (f b) (v a₁ a₂) (r b)]
    [mb : ∀ a ha, Matcher (fun b => r b a ha) (v' a b₁ b₂) (fun b hb => r' a ha b hb)]
    [∀ b hb a ha, Decidable (r' b hb a ha)] :
    Matcher (∃ a, f · a) (v a₁ a₂ |>.bind (v' · b₁ b₂))
      (fun a ha => (v a₁ a₂).attach.any fun ⟨b, hb⟩ => r' b hb a (by grind)) where
  h a := by
    have {a} := (ma a).h
    have {b h} := (mb b h).h
    simp only [Option.any_eq_true, Option.attach_eq_some_iff, Subtype.exists]
    grind

/--
  Match a value in the non-dependent body of an Exists, where both the quantified variable and
  body depend on the matched value.
-/
instance {β : α -> Prop} [ma : Matcher f v r] :
    Matcher (fun a => ∃ (_ : β a), f a) v (fun a ha => β a ∧ r a ha) where

/--
  Evaluate a function dependent on a predicate producing an option if the predicate holds,
  otherwise returning none. This is easier for Lean to match with mvars than expressing its
  body directly.
-/
@[inline, local grind]
def guard {α : Prop} {β : Type _} (f : α -> Option β) [Decidable α] : Option β :=
  if h : α then
    f h
  else
    none

/--
  Match a value in the dependent body of a propositional Exists, where the proposition is independent
  of the value and the body is dependent on both the value and the proposition.
-/
instance (priority := high) {β : Prop} {f : β -> α -> Prop} {v : β -> Option α} {r : (b : β) -> (a : α) -> v b = some a -> Prop}
    [ma : ∀ b, Matcher (f b) (v b) (r b)] [Decidable β] :
    Matcher (∃ b, f b ·) (guard v) (fun a h => r (by grind) a (by grind)) where

@[always_inline]
instance [m : Matcher f v r] [∀ a h, Decidable (r a h)] : Decidable (∃ a, f a) :=
  decidable_of_bool (v.attach.any fun ⟨a, h⟩ => r a h) <| by have := m.h; grind [Option.any_eq_true]

end Valaig.Data.Class.DecidableExists.Matcher
