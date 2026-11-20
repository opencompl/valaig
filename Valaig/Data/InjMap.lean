module

public import Valaig.Data.Class.Map
public import Valaig.Data.Class.Mapping

public section
namespace Valaig.Data

open Class (Map Injection)

/--
  `InjMap` wraps the functions of a `Map` with a pair of injections for the keys and values,
  allowing a map with a more restricted type (such as a `ByteArray`) to be used with any types
  that can be injected into types it can use.
-/
structure InjMap {γ δ : Type _} (α β σ : Type _)
    [injk : Injection α γ] [injv : Injection β δ] [Map γ δ σ] [Map.Ext σ] where
  ofRaw ::
    raw : σ
    h : ∀ (k : γ) h, (Map.ext raw)[k]'h ∈ injv.domain := by grind

abbrev InjKeyMap {γ β : Type _} (α σ : Type _) [Injection α γ] [Map γ β σ] [Map.Ext σ] : Type _ :=
  InjMap α β σ

abbrev InjValMap {δ α : Type _} (β σ : Type _) [Injection β δ] [Map α δ σ] [Map.Ext σ] : Type _ :=
  InjMap α β σ

namespace InjMap
variable {α β γ δ σ : Type _} [injk : Injection α γ] [injv : Injection β δ] [Map γ δ σ]
variable [Map.Ext σ] {map : InjMap α β σ}
attribute [local grind →] InjMap.h

instance : Map α β (InjMap α β σ) where

@[always_inline, local simp, local grind]
def size (map : InjMap α β σ) :=
  Map.size map.raw

instance : Membership α (InjMap α β σ) where
  mem map k := injk.map k ∈ Map.ext map.raw

@[always_inline]
instance {k : α} [Map.DecidableExt σ] : Decidable (k ∈ map) := by
  infer_instance

@[local simp, local grind =]
theorem mem_iff (k : α) :
    k ∈ map ↔ injk.map k ∈ Map.ext map.raw := by
  rfl

instance : Map.Ext (InjMap α β σ) where
  ext map := {
    valid k := k ∈ map
    map k h := injv.inv ((Map.ext map.raw)[injk.map k]'h)
    size := map.size
  }

@[always_inline]
instance [Map.DecidableExt σ] : Map.DecidableExt (InjMap α β σ) := by
  infer_instance

@[simp, grind =]
theorem mem_ext (k : α) :
    k ∈ Map.ext map ↔ k ∈ map := by
  rfl

@[local simp, local grind =]
theorem getElem_ext {k : α} (h : (Map.ext map).valid k) :
    (Map.ext map)[k]'h = injv.inv ((Map.ext map.raw)[injk.map k]'h) := by
  rfl

@[simp, grind =]
theorem size_ext :
    (Map.ext map).size = map.size := by
  rfl

@[always_inline]
instance {valid} [GetElem σ γ δ valid] [Map.LawfulGetElem σ] :
    GetElem (InjMap α β σ) α β Membership.mem where
  getElem map k h := injv.inv map.raw[injk.map k]

@[local simp, local grind =]
theorem getElem_eq {valid} [GetElem σ γ δ valid] [Map.LawfulGetElem σ] (k : α) (h : k ∈ map) :
    map[k]'h = injv.inv map.raw[injk.map k] := by
  rfl

instance {valid} [GetElem σ γ δ valid] [Map.LawfulGetElem σ] : Map.LawfulGetElem (InjMap α β σ) where
  getElem_ext k s h := by (exists by grind); simp

instance {valid} [GetElem? σ γ δ valid] [Map.LawfulGetElem σ] [LawfulGetElem σ γ δ valid] :
    GetElem? (InjMap α β σ) α β Membership.mem where
  getElem? map k := map.raw[injk.map k]?.attach.map (injv.inv ·.val)

instance {valid} [GetElem? σ γ δ valid] [Map.LawfulGetElem σ] [LawfulGetElem σ γ δ valid] :
    LawfulGetElem (InjMap α β σ) α β Membership.mem where
  getElem?_def c i d := by simp only [getElem?]; grind

section empty
variable [Map.Empty σ] [Map.LawfulEmpty σ]

@[always_inline]
def empty (n : Nat := 1) : InjMap α β σ :=
  { raw := Map.empty n }

instance : Map.Empty (InjMap α β σ) where
  empty n := .empty n

instance : Map.LawfulEmpty (InjMap α β σ) where
  ext_empty n := by
    simp only [Map.empty, Map.Empty.empty, empty]
    apply Abstract.ExtMap.ext' <;> grind

@[simp, grind =]
theorem empty_eq (n : Nat) :
    (.empty n : InjMap α β σ) = Map.empty n := by
  rfl

end empty

section insert
variable [Map.Insert σ] [Map.LawfulInsert σ]

@[always_inline]
def insert (map : InjMap α β σ) (key : α) (val : β) : InjMap α β σ :=
  { raw := Map.insert map.raw (injk.map key) (injv.map val) }

instance : Map.Insert (InjMap α β σ) where
  insert := insert

instance : Map.LawfulInsert (InjMap α β σ) where
  ext_insert s k v := by
    simp only [Map.insert, Map.Insert.insert, insert]
    apply Abstract.ExtMap.ext'
    <;> simp
    <;> grind

@[simp, grind =]
theorem insert_eq {k : α} {v : β} :
    map.insert k v = Map.insert map k v := by
  rfl

end insert

section insertD
variable [Map.InsertD σ] [lawful : Map.LawfulInsertD σ]

@[always_inline, local grind]
def insertD (map : InjMap α β σ) (key : α) (val default : β) : InjMap α β σ :=
  {
    raw := Map.insertD map.raw (injk.map key) (injv.map val) (injv.map default)
    h k h := by
      classical
      simp only [lawful.getElem_insertD]
      by_cases k ∈ Map.ext map.raw
      <;> grind
  }

instance : Map.InsertD (InjMap α β σ) where
  insertD := insertD

instance : Map.LawfulInsertD (InjMap α β σ) where
  size_insertD := by
    simp only [Map.InsertD.insertD]
    have := lawful.size_insertD
    grind
  valid_insertD := by
    have := lawful.valid_insertD
    simp only [Map.InsertD.insertD, Abstract.ExtMap.valid_iff] at this ⊢
    grind
  valid_insertD_self := by
    simp only [Map.InsertD.insertD]
    have := lawful.valid_insertD_self
    grind
  getElem_insertD := by
    classical
    have := lawful.getElem_insertD
    simp only [Map.InsertD.insertD, getElem_ext, getElem?_def]
    grind

@[simp, grind =]
theorem insertD_eq {k : α} {v d : β} :
    map.insertD k v d = Map.insertD map k v d := by
  rfl

end insertD

instance {α β γ δ σ : Type _} {valid} [Map.Cache γ δ σ valid] [Map.LawfulCache γ δ σ valid]
      [injk : Injection α γ] [injv : Injection β δ] :
    Map.Cache α β (InjMap α β σ) Membership.mem where

instance {α β γ δ σ : Type _} {valid} [Map.Cache γ δ σ valid] [Map.LawfulCache γ δ σ valid]
      [injk : Injection α γ] [injv : Injection β δ] :
    Map.LawfulCache α β (InjMap α β σ) Membership.mem where

end InjMap
end Valaig.Data
