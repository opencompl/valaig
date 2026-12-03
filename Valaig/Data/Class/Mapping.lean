module

public import Valaig.ForLean.Set

public section
namespace Valaig.Data.Class

attribute [simp, grind] Function.Injective

/--
  An invertible injection defines an executable injective function from α to β and its inverse.
  This should generally be reserved for injections that are very cheap to execute. See also
  `InjectionC` where there is one particularly cheap/canonical injection.

  This allows datastructures to use a simpler type internally (such as Nat) while exposing
  a richer type on the API.
-/
class Injection (α β : Type _) where
  map : α -> β
  inv : (b : β) -> (h : ∃ a, map a = b := by grind) -> α
  left_inv : ∀ (a : α), inv (map a) (by simp) = a := by grind

/--
  A "canonical" `Injection` is one where there is a particular default choice to inject to.
  This should generally be reserved for injections that are cheap to execute.
-/
class InjectionC (α : Type _) (β : semiOutParam (Type _)) extends Injection α β

attribute [simp] Injection.map Injection.inv

namespace Injection
variable {α β γ : Type _}

@[simp, grind =]
theorem inv_map [inj : Injection α β] {a : α} h :
    inj.inv (inj.map a) h = a := by
  grind [inj.left_inv]

@[simp, grind =]
theorem map_inv [inj : Injection α β] {b : β} h :
    inj.map (inj.inv b h) = b := by
  grind [inj.left_inv]

@[grind inj]
theorem map_inj [inj : Injection α β] :
    Function.Injective inj.map := by
  have := inj.left_inv
  grind

/--
  The domain of an injection is the set of values reachable through the map.
-/
@[expose]
def domain (inj : Injection α β) : Set β :=
  .ofFn fun b => ∃ a, inj.map a = b

@[simp, grind =]
theorem mem_domain_iff [inj : Injection α β] (b : β) :
    b ∈ inj.domain ↔ ∃ a, inj.map a = b := by
  rfl

@[instance_reducible]
def trans [ab : Injection α β] [bg : Injection β γ] : Injection α γ where
  map := bg.map ∘ ab.map
  inv n h := ab.inv (bg.inv n)

instance [ab : InjectionC α β] [bg : InjectionC β γ] : InjectionC α γ where
  map := bg.map ∘ ab.map
  inv n h := ab.inv (bg.inv n)

@[always_inline]
instance (priority := low) : Injection α (Option α) where
  map n := some n
  inv n h := n.get (by grind)

@[always_inline]
instance [Inhabited α] : Injection Unit α where
  map := default
  inv _ _ := ()

@[always_inline]
instance {n : Nat} : InjectionC (Fin n) Nat where
  map n := n
  inv n h := ⟨n, by grind⟩

@[always_inline]
instance {p : α -> Prop} : InjectionC (Subtype p) α where
  map n := n
  inv n h := ⟨n, by grind⟩

@[always_inline]
instance (priority := low) [inj : InjectionC α β] [Hashable β] : Hashable α where
  hash a := hash (inj.map a)

end Injection

/--
  An invertible injection defines an executable bijective function from α to β and its inverse.
  This should generally be reserved for bijections that are very cheap to execute. See also
  `BijectionC` where there is one particularly cheap/canonical bijection.

  This allows datastructures to use a simpler type internally (such as Nat) while exposing
  a richer type on the API.
-/
class Bijection (α β : Type _) where
  map : α -> β
  inv : (b : β) -> α

  left_inv : ∀ (a : α), inv (map a) = a := by grind
  right_inv : ∀ (b : β), map (inv b) = b := by grind

/--
  A "canonical" `Bijection` is one where there is a particular default type to biject to.
  This should generally be reserved for bijections that are cheap to execute.
-/
class BijectionC (α : Type _) (β : semiOutParam (Type _)) extends Bijection α β

attribute [simp] Bijection.map Bijection.inv

namespace Bijection
variable {α β : Type _}

@[simp, grind =]
theorem inv_map [bij : Bijection α β] {a : α} :
    bij.inv (bij.map a) = a := by
  grind [bij.left_inv]

@[simp, grind =]
theorem map_inv [bij : Bijection α β] {b : β} :
    bij.map (bij.inv b) = b := by
  grind [bij.right_inv]

@[grind inj]
theorem map_inj [bij : Bijection α β] :
    Function.Injective bij.map := by
  have := bij.left_inv
  grind

@[grind inj]
theorem inv_inj [bij : Bijection α β] :
    Function.Injective bij.inv := by
  have := bij.right_inv
  grind

@[always_inline]
instance : Bijection α α where
  map := id
  inv := id

@[always_inline]
instance [bij : Bijection α β] : Bijection β α where
  map := bij.inv
  inv := bij.map

@[always_inline]
instance [bij : Bijection α β] : Injection α β where
  map := bij.map
  inv n h := bij.inv n

@[simp, grind .]
theorem domain_injection_of_bijection [bij : Bijection α β] (b : β) :
    b ∈ (instInjection (bij := bij)).domain := by
  exists bij.inv b
  simp

@[always_inline]
instance [bij : BijectionC α β] : InjectionC α β where
  map := bij.map
  inv n h := bij.inv n

@[instance_reducible]
def trans {α β γ : Type _} [ab : Bijection α β] [bg : Bijection β γ] : Bijection α γ where
  map := bg.map ∘ ab.map
  inv := ab.inv ∘ bg.inv

@[always_inline]
instance (priority := low) [Inhabited β] [bij : BijectionC α β] : Inhabited α where
  default := bij.inv default

end Bijection

end Valaig.Data.Class
