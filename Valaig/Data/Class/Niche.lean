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
  unreachable : niche ∉ toInjection.domain := by grind

namespace Niche
variable {α β : Type _}
attribute [simp, grind .] Niche.unreachable

@[always_inline]
instance {n : Nat} : Niche (Fin n) Nat where
  niche := n
  unreachable := by simp; grind

@[always_inline]
instance (priority := low) : Niche α (Option α) where
  niche := none
  unreachable := by simp

-- For types that can map to nat where we have no further info for the injection, we provide a
-- basic instance of niche that bit shifts the Nat data left by 1, storing the niche in the lsb
structure LsbStuff (α : Type _) [InjectionC α Nat] where
  val : Nat
deriving DecidableEq, Hashable

@[always_inline]
instance (priority := low + 1) [inj : InjectionC α Nat] : Niche α (LsbStuff α) where
  map a := ⟨inj.map a * 2⟩
  inv n h := inj.inv (n.val / 2)
  niche := ⟨1⟩

instance [InjectionC α Nat] : InjectionC (LsbStuff α) Nat where
  map a := a.val
  inv n _ := ⟨n⟩

end Niche

end Valaig.Data.Class
