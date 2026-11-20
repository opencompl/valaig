module

public import Valaig.Data.Class.Map
public import Valaig.Data.Class.Mapping
import Valaig.ForLean.List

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
    hkey : ∀ (k : γ), k ∈ (Map.ext raw) → k ∈ injk.domain := by grind
    hval : ∀ (k : γ) h, (Map.ext raw)[k]'h ∈ injv.domain := by grind

abbrev InjKeyMap {γ β : Type _} (α σ : Type _) [Injection α γ] [Map γ β σ] [Map.Ext σ] : Type _ :=
  InjMap α β σ

abbrev InjValMap {δ α : Type _} (β σ : Type _) [Injection β δ] [Map α δ σ] [Map.Ext σ] : Type _ :=
  InjMap α β σ

namespace InjMap
variable {α β γ δ σ : Type _} [injk : Injection α γ] [injv : Injection β δ] [Map γ δ σ]
variable [Map.Ext σ] {map : InjMap α β σ}
attribute [local grind →] InjMap.hkey InjMap.hval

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

section keys
variable [Map.Keys σ] [Map.LawfulKeys σ]

instance : Map.Keys (InjMap α β σ) where
  keys map := (Map.keys map.raw).attach.map (injk.inv ·.val)

@[local simp, local grind =]
theorem keys_eq :
    Map.keys map = (Map.keys map.raw).attach.map (injk.inv ·.val) := by
  rfl

instance : Map.LawfulKeys (InjMap α β σ) where
  mem_keys map k := by
    constructor
    · grind
    · simp
      grind

end keys

instance {α β γ δ σ : Type _} {valid} [Map.Cache γ δ σ valid] [Map.LawfulCache γ δ σ valid]
      [injk : Injection α γ] [injv : Injection β δ] :
    Map.Cache α β (InjMap α β σ) Membership.mem where

instance {α β γ δ σ : Type _} {valid} [Map.Cache γ δ σ valid] [Map.LawfulCache γ δ σ valid]
      [injk : Injection α γ] [injv : Injection β δ] :
    Map.LawfulCache α β (InjMap α β σ) Membership.mem where

end InjMap
end Valaig.Data
