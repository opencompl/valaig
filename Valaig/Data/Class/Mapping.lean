module

public import Valaig.ForLean.Set

public section
namespace Valaig.Data.Class

attribute [simp, grind] Function.Injective

/--
  An invertible injection defines an executable injective function from α to β and its inverse.
  This should generally be reserved for injections that are very cheap to execute, such as from
  a single field structure to its field, as users assume mapping is fast.

  This allows datastructures to use a simpler type internally (such as Nat) while exposing
  a richer type on the API.
-/
class Injection (α β : Type _) where
  map : α -> β
  inv : (b : β) -> (h : ∃ a, map a = b := by grind) -> α
  left_inv : ∀ (a : α), inv (map a) (by simp) = a := by grind

attribute [simp] Injection.map Injection.inv

namespace Injection
variable {α β : Type _}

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

@[expose]
def domain (inj : Injection α β) : Set β :=
  .ofFn fun b => ∃ a, inj.map a = b

@[simp, grind =]
theorem mem_domain_iff [inj : Injection α β] (b : β) :
    b ∈ inj.domain ↔ ∃ a, inj.map a = b := by
  rfl

@[instance_reducible]
def trans {α β γ : Type _} [ab : Injection α β] [bg : Injection β γ] : Injection α γ where
  map := bg.map ∘ ab.map
  inv n h := ab.inv (bg.inv n)

instance {n : Nat} : Injection (Fin n) Nat where
  map n := n
  inv n h := ⟨n, by grind⟩

instance {p : α -> Prop} : Injection (Subtype p) α where
  map n := n
  inv n h := ⟨n, by grind⟩

instance : Injection α (Option α) where
  map n := some n
  inv n h := n.get (by grind)

-- TODO: It would be nice to make this for arbitrary β, but it causes inference order issues
@[always_inline]
instance (priority := low) [inj : Injection α Nat] : Hashable α where
  hash a := hash (inj.map a)

end Injection

/--
  An invertible bijection defines an executable bijective function from α to β and its inverse.
  This should generally be reserved for bijections that are very cheap to execute, such as from
  a single field structure to its field, as users assume mapping is fast.

  This allows datastructures to use a simpler type internally (such as Nat) while exposing
  a richer type on the API.
-/
class Bijection (α : Type _) (β : outParam (Type _)) where
  map : α -> β
  inv : (b : β) -> α

  left_inv : ∀ (a : α), inv (map a) = a := by grind
  right_inv : ∀ (b : β), map (inv b) = b := by grind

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

instance [bij : Bijection α β] : Injection α β where
  map := bij.map
  inv n h := bij.inv n

instance [bij : Bijection β α] : Injection α β where
  map := bij.inv
  inv n h := bij.map n

@[instance_reducible]
def trans {α β γ : Type _} [ab : Bijection α β] [bg : Bijection β γ] : Bijection α γ where
  map := bg.map ∘ ab.map
  inv := ab.inv ∘ bg.inv

instance {α : Type _} : Bijection α α where
  map := id
  inv := id

@[always_inline]
instance (priority := low) [Inhabited β] [bij : Bijection α β] : Inhabited α where
  default := bij.inv default

end Bijection

end Valaig.Data.Class
