module

public section
namespace List

variable {α : Type u} {l : List α}

@[simp, grind =]
theorem nodup_attachWith (p : α -> Prop) h :
    (l.attachWith p h).Nodup ↔ l.Nodup := by
  grind [pairwise_iff_getElem]

@[simp, grind =]
theorem nodup_attach :
    l.attach.Nodup ↔ l.Nodup := by
  grind [pairwise_iff_getElem]

@[simp, grind =]
theorem nodup_unattach {p : α -> Prop} {l : List { a // p a }} :
    l.unattach.Nodup ↔ l.Nodup := by
  grind [pairwise_iff_getElem, length_unattach, getElem_unattach]

@[simp, grind .]
theorem nodup_filter (p : α -> Bool) (nodup : l.Nodup) :
    (l.filter p).Nodup := by
  grind [pairwise_iff_getElem]

@[simp, grind =]
theorem nodup_map {β : Type _} (f : α -> β) (hf : Function.Injective f) :
    (l.map f).Nodup ↔ l.Nodup := by
  grind [pairwise_iff_getElem]

theorem countP_attach_eq_countP_exists (p : { a // a ∈ l } -> Bool) [DecidableEq α] :
    l.attach.countP p = l.countP (∃ h, p ⟨·, h⟩) := by
  induction l with
  | nil => grind
  | cons h t ih =>
    simp only [attach_cons, countP_cons, countP_map, ih, mem_cons, true_or, exists_true_left]
    grind [countP_congr]

end List
