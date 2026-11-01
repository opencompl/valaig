module

public import Valaig.Data.Class.Mapping

public section
namespace Valaig.Data.Class

/--
  A Niche mapping is an injective mapping with at least one value in the range unused (the niche).

  This allows optimizations where spare encoding space can be used for efficient representations
  of datatypes like Option.
-/
class Niche (α : Type _) (β : outParam (Type _)) extends Injection α β where
  niche : β
  unreachable : ∀ a, map a ≠ niche := by grind

namespace Niche
variable {α β : Type _}
attribute [simp, grind .] Niche.unreachable

instance {n : Nat} : Niche (Fin n) Nat where
  niche := n
  unreachable := by simp; grind

@[default_instance low]
instance : Niche α (Option α) where
  niche := none
  unreachable := by simp

end Niche

end Valaig.Data.Class
