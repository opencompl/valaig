module

public section
namespace Valaig.Data

attribute [simp, grind] Function.Injective

/--
  This class defines an executable injection from one type to another, to facilitate blind
  datastructures that can treat handle data as the second type, whilst exposing an interface of
  the first.
-/
class Injection (α β : Type _) where
  map : α -> β
  inv : (b : β) -> (∃ a, map a = b) -> α

  inj : Function.Injective map := by grind
  left_inv : ∀ (a : α), inv (map a) (by simp) = a := by grind

namespace Injection
variable {α β : Type _}

abbrev inRange (inj : Injection α β) (b : β) : Prop :=
  ∃ a, inj.map a = b

@[simp, grind =]
theorem map_inv [inj : Injection α β] {b : β} h :
    inj.map (inj.inv b h) = b := by
  grind [inj.left_inv]

@[simp, grind =]
theorem inv_map [inj : Injection α β] {a : α} h :
    inj.inv (inj.map a) h = a := by
  grind [inj.left_inv]

@[grind inj]
theorem map_inj [inj : Injection α β] :
    Function.Injective inj.map :=
  inj.inj

@[instance_reducible]
def trans {α β γ : Type _} [ab : Injection α β] [bg : Injection β γ] : Injection α γ where
  map := bg.map ∘ ab.map
  inv n h := ab.inv (bg.inv n (by grind)) (by grind [bg.left_inv])
  inj := Function.Injective.comp bg.inj ab.inj
  left_inv := by simp [bg.left_inv, ab.left_inv]

instance {n : Nat} : Injection (Fin n) Nat where
  map n := n
  inv n h := ⟨n, by grind⟩

instance {p : α -> Prop} : Injection (Subtype p) α where
  map n := n
  inv n h := ⟨n, by grind⟩

instance : Injection α (Option α) where
  map n := some n
  inv n h := n.get (by grind)

end Injection

class Bijection (α β : Type _) extends Injection α β where
  right_inv : ∀ (b : β), ∃ h, map (inv b h) = b := by grind

namespace Bijection
variable {α β : Type _}
attribute [local simp, local grind] Function.Injective

@[simp]
theorem exists_map [bij : Bijection α β] (b : β) :
    ∃ a, bij.map a = b := by
  grind [bij.right_inv b]

@[always_inline]
def inv' (bij : Bijection α β) (b : β) : α :=
  bij.inv b (by simp)

@[simp, grind =]
theorem inv'_eq [bij : Bijection α β] (b : β) :
    bij.inv' b = bij.inv b (by simp) := by
  rfl

@[instance_reducible]
def trans {α β γ : Type _} [ab : Bijection α β] [bg : Bijection β γ] : Bijection α γ where
  toInjection := Injection.trans (ab := ab.toInjection) (bg := bg.toInjection)
  right_inv g := by
    exists by
      exists ab.inv' (bg.inv' g)
      unfold Injection.trans
      grind
    grind

instance {α : Type _} : Bijection α α where
  map n := n
  inv n h := n
  right_inv b := by exists by exists b

end Bijection

end Valaig.Data
