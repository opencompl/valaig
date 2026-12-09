module

public import Valaig.Data.Map.Basic
public import Valaig.Data.Class.Niche
public import Valaig.Data.Niche.Option
import Valaig.ForLean.Prelude
import Valaig.ForLean.List

public section
namespace Valaig.Data.Niche
open Class Map

/--
  This creates a map from α -> β where β supports a niche optimization in γ by wrapping a map
  from α -> γ that potentially has to add extra values (e.g. an array) on insert. These default
  values are filled with values from the niche.
-/
structure Map {α γ : Type _} (β σ : Type _) [Niche β γ] [Data.Map α (Option β) σ] [DecidableEq γ] [Keys σ] where
  ofRaw ::
    raw : σ
deriving Repr

namespace Map
variable {α β γ σ : Type _} [Niche β γ] [Data.Map α (Option β) σ] [DecidableEq γ] [Keys σ]
variable {map : Map β σ}

instance : Data.Map α β (Map β σ) where
  mem map k := ∃ h, map.raw[k]'h |>.isSome
  map map k h := map.raw[k].get
  size map := (keys map.raw).attach.countP (map.raw[·.val].isSome)

instance [DecidableMem σ] : DecidableMem (Map β σ) := by
  simp only [DecidableMem, mem]
  infer_instance

@[local simp, local grind =]
theorem mem_iff_mem_raw {k : α} :
    k ∈ map ↔ ∃ h, map.raw[k]'h |>.isSome := by
  rfl

@[local simp, local grind =]
theorem getElem_eq_getElem_raw {k : α} h :
    map[k]'h = map.raw[k].get := by
  rfl

@[local simp, local grind =]
theorem size_eq_size_raw :
    size map = (keys map.raw).attach.countP (map.raw[·.val].isSome) := by
  rfl

@[always_inline, simp, grind unfold]
abbrev size (map : Map β σ) : Nat :=
  Data.Map.size map

instance [DecidableMem σ] [Keys σ] : Keys (Map β σ) where
  keys map := (keys map.raw).attach.filter (map.raw[·.val].isSome) |>.unattach
  length_keys := by simp; grind
  mem_keys := by simp

@[always_inline, simp, grind unfold]
abbrev keys [DecidableMem σ] [Keys σ] (map : Map β σ) : List α :=
  Keys.keys map

instance [Empty σ] : Empty (Map β σ) where
  empty n := ofRaw <| empty n

@[always_inline, simp, grind unfold]
abbrev empty [Empty σ] (n : Nat := 1) : Map β σ :=
  Empty.empty n

instance [Push σ] : Push (Map β σ) where
  nextKey map := nextKey map.raw
  push map val := ofRaw <| push map.raw (.some val)
  size_push {m v} := by
    classical
    simp only [size_eq_size_raw, List.countP_attach_eq_countP_exists, map_push]
    simp only [List.Perm.countP_eq (s := keys_push (map := m.raw) (v := .some v))]
    grind [List.countP_congr]

@[always_inline, simp, grind unfold]
abbrev nextKey [Push σ] (map : Map β σ) : α :=
  Push.nextKey map

@[always_inline, simp, grind unfold]
abbrev push [Push σ] (map : Map β σ) (val : β) : Map β σ :=
  Push.push map val

instance [ins : InsertD σ] : Insert (Map β σ) where
  insert map key val := ofRaw <| ins.insertD map.raw key val .none
  size_insert {m k v} := by
    classical
    simp only [size_eq_size_raw, List.countP_attach_eq_countP_exists]
    split
    · simp only [List.countP_eq_length_filter]
      apply List.Perm.length_eq
      grind [List.perm_ext_iff_of_nodup]
    · by_cases k ∈ m.raw
      · rw [List.countP_eq_countP_filter_add (q := fun x => x ≠ k)]
        congr 1
        · simp only [List.countP_eq_length_filter]
          apply List.Perm.length_eq
          grind [List.perm_ext_iff_of_nodup]
        · rw [List.countP_congr (q := fun x => x == k), ←List.count_eq_countP]
          · grind [List.Nodup.count_of_mem]
          · grind
      · rw [List.countP_congr (l := Keys.keys m.raw) (q := fun x => x ∈ m ∨ x = k)]
        · rw [←List.countP_cons_of_pos (a := k)]
          · simp only [List.countP_eq_length_filter]
            apply List.Perm.length_eq
            grind [List.perm_ext_iff_of_nodup]
          · grind
        · grind

@[always_inline, simp, grind unfold]
abbrev insert [InsertD σ] (map : Map β σ) (key : α) (val : β) : Map β σ :=
  Map.Insert.insert map key val

instance [s : Map.Set σ] : Map.Set (Map β σ) where
  set map key val h := ofRaw (s.set map.raw key val)

  size_set {m k v h} := by
    classical
    simp only [size_eq_size_raw, List.countP_attach_eq_countP_exists]
    have := keys_set (map := m.raw) (k := k) (v := Option.some v) (h := by grind)
    simp only [List.Perm.countP_eq _ this]
    grind [List.countP_congr]

@[always_inline, simp, grind unfold]
abbrev set [Map.Set σ] (map : Map β σ) (key : α) (val : β) (h : key ∈ map := by grind) : Map β σ :=
  Set.set map key val

end Valaig.Data.Niche.Map
