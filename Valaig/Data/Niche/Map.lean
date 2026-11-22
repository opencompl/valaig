module

public import Valaig.Data.Class.Map
public import Valaig.Data.Class.Niche
public import Valaig.Data.Niche.Option

public section
namespace Valaig.Data.Niche
open Class
open Abstract (ExtMap)

/--
  This creates a map from α -> β where β supports a niche optimization in γ by wrapping a map
  from α -> γ that potentially has to add extra values (e.g. an array) on insert. These default
  values are filled with values from the niche.
-/
structure Map {α γ : Type _} (β σ : Type _) [Niche β γ] [Map α (Option β) σ] [Map.Ext σ] [DecidableEq γ] where
  ofRaw ::
    raw : σ
deriving Repr

namespace Map
variable {α β γ σ : Type _} [Niche β γ] [Class.Map α (Option β) σ] [Map.Ext σ] [DecidableEq γ]
variable {map : Map β σ}

instance : Class.Map α β (Map β σ) where

instance : Membership α (Map β σ) where
  mem map key := ∃ h, (Map.ext map.raw)[key]'h |>.isSome

@[scoped simp, local grind =]
theorem mem_iff (key : α) :
    key ∈ map ↔ ∃ h, (Map.ext map.raw)[key]'h |>.isSome := by
  rfl

section decidablemem
variable [Map.Keys σ] [DecidableRel (Membership.mem (γ := Map β σ))]

/--
  Note: This is not performant and should not be used in practice as it requires gathering a
  list of all keys!
-/
def size (map : Map β σ) : Nat :=
  (Map.keys map.raw).countP (· ∈ map)

instance : Map.Ext (Map β σ) where
  ext map := {
    valid k := k ∈ map
    map k h := (Map.ext map.raw)[k].get
    size := map.size
  }

@[simp, grind =, scoped grind =_]
theorem mem_iff_mem_ext (k : α) :
    k ∈ map ↔ k ∈ (Map.ext map) := by
  rfl

@[simp, grind =]
theorem size_eq_size_ext :
    map.size = Class.Map.size map := by
  rfl

@[scoped simp, scoped grind =]
theorem size_eq_countP_raw :
    Class.Map.size map = (Map.keys map.raw).countP (· ∈ map) := by
  rfl

end decidablemem

section mem
variable {valid} [GetElem? σ α (Option β) valid]

variable [Map.LawfulGetElem σ] [LawfulGetElem σ α (Option β) valid]

theorem mem_iff_raw_isSome {key : α} :
    key ∈ map ↔ map.raw[key]?.any Option.isSome := by
  grind

instance {key : α} : Decidable (key ∈ map) :=
  decidable_of_bool _ mem_iff_raw_isSome.symm

@[always_inline]
instance [Map.Keys σ] : Map.DecidableExt (Map β σ) := by
  simp only [Map.DecidableExt, Map.ext]
  infer_instance

end mem

section getElem
variable {valid} [GetElem σ α (Option β) valid] [Map.LawfulGetElem σ]

instance : GetElem (Map β σ) α β Membership.mem where
  getElem map k h := map.raw[k].get

instance [Map.Keys σ] [DecidableRel (Membership.mem (γ := Map β σ))] :
    Map.LawfulGetElem (Map β σ) where
  getElem_ext k m h := by
    simp only [Map.ext, GetElem.getElem]
    grind

end getElem

section getElem?
variable {valid} [GetElem? σ α (Option β) valid] [Map.LawfulGetElem σ]

instance : GetElem? (Map β σ) α β Membership.mem where
  getElem? map k := map.raw[k]?.bind (·.unpack)

instance {valid} [GetElem? σ α (Option β) valid] [Map.LawfulGetElem σ] [LawfulGetElem σ α (Option β) valid] :
    LawfulGetElem (Map β σ) α β Membership.mem where
  getElem?_def m k d := by
    simp only [getElem?, Option.bind, getElem]
    grind [Option.isSome_iff_ne_none]

end getElem?

section empty
variable [Map.Empty σ]

@[always_inline]
def empty (n : Nat := 1) : Map β σ :=
  .ofRaw <| Class.Map.empty n

instance : Map.Empty (Map β σ) where
  empty n := empty n

instance [Map.LawfulEmpty σ] [Map.Keys σ] [Map.LawfulKeys σ] [DecidableRel (Membership.mem (γ := Map β σ))] :
    Map.LawfulEmpty (Map β σ) where
  ext_empty n := by
    simp only [Class.Map.empty, empty]
    apply ExtMap.ext'
    <;> grind

@[simp, grind =]
theorem empty_eq (n : Nat) :
    (.empty n : Map β σ) = Map.empty n := by
  rfl

end empty

section insert
variable [ins : Map.InsertD σ]

@[always_inline]
def insert (map : Map β  σ) (key : α) (val : β) : Map β σ :=
  .ofRaw <| ins.insertD map.raw key val .none

instance : Map.Insert (Map β σ) where
  insert := insert

instance [Map.LawfulInsertD σ] [Map.Keys σ] [Map.LawfulKeys σ]
      [DecidableRel (Membership.mem (γ := Map β σ))] :
    Map.LawfulInsert (Map β σ) where
  ext_insert s k v := by
    simp only [Class.Map.insert, insert, Map.ext]
    apply ExtMap.ext'
    · grind
    · classical
      simp only [size_eq_size_ext, Class.Map.size, size_eq_countP_raw]
      simp only [mem_iff, Option.isSome_eq_ne_none, decide_eq_true_eq]
      rw [Map.countP_keys_insertD' (hval := by simp)]
      split
      next hmem =>
        simp only [Map.LawfulKeys.mem_keys] at hmem
        simp only [ne_eq, Option.ext_iff_unpack, Option.unpack_none, ite_not, 
          ExtMap.size_insert, ExtMap.mem_mk, mem_iff, hmem]
        split
        next hopt => simp [hopt]
        next hopt => simp [hopt]
      next h =>
        simp only [Map.LawfulKeys.mem_keys] at h
        simp [h]
    · grind

end insert

instance {α β γ σ : Type _} {valid} [Niche β γ] [Class.Map α (Option β) σ] [Class.Map.Ext σ]
      [DecidableEq γ] [Class.Map.Empty σ] [Class.Map.Keys σ] [GetElem? σ α (Option β) valid]
      [Class.Map.LawfulGetElem σ] [Class.Map.InsertD σ] :
    Class.Map.Cache α β (Map β σ) Membership.mem where

instance {α β γ σ : Type _} {valid} [Niche β γ]
      [Class.Map α (Option β) σ] [Class.Map.Ext σ] [DecidableEq γ]
      [Class.Map.Keys σ] [Class.Map.LawfulKeys σ]
      [Class.Map.Empty σ] [Class.Map.LawfulEmpty σ] 
      [GetElem? σ α (Option β) valid] [Class.Map.LawfulGetElem σ] [LawfulGetElem σ α (Option β) valid]
      [Class.Map.InsertD σ] [Class.Map.LawfulInsertD σ]
      [DecidableRel (Membership.mem (γ := Map β σ))] :
    Class.Map.LawfulCache α β (Map β σ) Membership.mem where

end Map
end Valaig.Data.Niche
