module

public section
namespace Valaig.Data.Class

variable {α β : Type _}

class View (α β : Type _) where
  get : α -> β

instance {α β : Type _} : Coe (α -> β) (View α β) where
  coe get := { get }

class MutView (α β : Type _) extends View α β where
  set : α -> β -> α := fun a b => modify a (fun _ _ => (b, ())) |>.fst
  modify : {γ : Type _} -> (a : α) -> ((b : β) -> b = get a -> β × γ) -> α × γ :=
    fun a f =>
      let (b, g) := f (get a) rfl
      (set a b, g)

namespace MutView
export View (get)
end MutView

class LawfulView (α β : Type _) [m : MutView α β] where
  get_set {a b} : m.get (m.set a b) = b := by grind
  set_get {a} : m.set a (m.get a) = a := by grind
  fst_modify {γ a} {f : (_ : _) -> _ -> β × γ} :
    (m.modify a f).fst = m.set a (f (m.get a) rfl).fst := by grind
  snd_modify {γ a} {f : (_ : _) -> _ -> β × γ} :
    (m.modify a f).snd = (f (m.get a) rfl).snd := by grind

attribute [simp, grind =] LawfulView.set_get LawfulView.get_set
attribute [simp, grind =] LawfulView.fst_modify LawfulView.snd_modify

namespace MutView

/--
  Dependent modify that applies appropriate casts internally.
-/
@[always_inline, specialize]
def modifyD (v : MutView α β) [LawfulView α β] {γ : β -> Type _} (a : α)
    (f : (b : β) -> b = v.get a -> (b : β) × γ b) : (a : α) × γ (v.get a) :=
  let res := (f (v.get a) rfl).fst

  let (eq:=_) ⟨a', g⟩ : α × γ res := v.modify a fun inner _ =>
    let (eq:=_) ⟨b, g⟩ := f inner (by grind)
    ⟨b, cast (by grind) g⟩

  ⟨a', cast (by grind) g⟩

@[simp, grind =]
theorem MutView.fst_modifyD {v : MutView α β} [LawfulView α β] {γ : β -> Type _} {a : α} {f} :
    (v.modifyD a f (γ := γ)).fst = v.set a (f (v.get a) rfl).fst := by
  grind [modifyD]

@[simp, grind =]
theorem MutView.snd_modifyD {v : MutView α β} [LawfulView α β] {γ : β -> Type _} {a : α} {f} :
    (v.modifyD a f (γ := γ)).snd = cast (by grind) (f (v.get a) rfl).snd := by
  grind [modifyD]

end MutView

end Valaig.Data.Class
