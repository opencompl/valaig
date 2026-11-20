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

@[simp, grind .]
theorem nodup_filter (p : α -> Bool) (nodup : l.Nodup) :
    (l.filter p).Nodup := by
  grind [pairwise_iff_getElem]

@[simp, grind =]
theorem nodup_map {β : Type _} (f : α -> β) (hf : Function.Injective f) :
    (l.map f).Nodup ↔ l.Nodup := by
  grind [pairwise_iff_getElem]

end List
