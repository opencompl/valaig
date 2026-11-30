module

public import Valaig.Data.Class.Map
public import Valaig.Data.Class.Mapping
import Valaig.ForLean.List

public section
namespace Valaig.Data

open Class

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
deriving Repr

abbrev InjKeyMap {γ β : Type _} (α σ : Type _) [Injection α γ] [Map γ β σ] [Map.Ext σ] : Type _ :=
  InjMap α β σ

abbrev InjValMap {δ α : Type _} (β σ : Type _) [Injection β δ] [Map α δ σ] [Map.Ext σ] : Type _ :=
  InjMap α β σ

namespace InjMap
variable {α β γ δ σ : Type _} [injk : Injection α γ] [injv : Injection β δ] [Map γ δ σ]
variable [Map.Ext σ] {map : InjMap α β σ}
attribute [local grind →] InjMap.hkey InjMap.hval

instance : Map α β (InjMap α β σ) where

@[always_inline]
def size (map : InjMap α β σ) :=
  Map.size map.raw

instance : Membership α (InjMap α β σ) where
  mem map k := injk.map k ∈ Map.ext map.raw

@[always_inline]
instance {k : α} [Map.DecidableExt σ] : Decidable (k ∈ map) := by
  infer_instance

@[local simp, local grind =]
theorem mem_iff_mem_raw (k : α) :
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

@[simp, grind =, local grind =_]
theorem mem_iff_mem_ext (k : α) :
    k ∈ map ↔ k ∈ Map.ext map := by
  rfl

@[local simp, local grind =]
theorem getElem_ext_eq_getElem_raw {k : α} (h : (Map.ext map).valid k) :
    (Map.ext map)[k]'h = injv.inv ((Map.ext map.raw)[injk.map k]'h) := by
  rfl

@[simp, grind =]
theorem size_eq_size_ext :
    map.size = Map.size map := by
  rfl

theorem size_eq_size_raw :
    map.size = Map.size map.raw := by
  rfl

@[local simp, local grind =]
theorem size_ext_eq_size_raw :
    Map.size map = Map.size map.raw := by
  rfl

section getElem
variable {valid} [GetElem σ γ δ valid] [Map.LawfulGetElem σ]

@[always_inline]
instance : GetElem (InjMap α β σ) α β Membership.mem where
  getElem map k h := injv.inv map.raw[injk.map k]

@[scoped simp, scoped grind =]
theorem getElem_eq_getElem_raw {k : α} (h : k ∈ map) :
    map[k]'h = injv.inv map.raw[injk.map k] := by
  rfl

@[simp, grind =]
theorem getElem_eq_getElem_ext {k : α} (h : k ∈ map) :
    map[k]'h = (Map.ext map)[k] := by
  simp

instance : Map.LawfulGetElem (InjMap α β σ) where
  getElem_ext k s h := by simp

end getElem
section getElem?
variable {valid} [GetElem? σ γ δ valid] [Map.LawfulGetElem σ] [LawfulGetElem σ γ δ valid]

instance : GetElem? (InjMap α β σ) α β Membership.mem where
  getElem? map k := map.raw[injk.map k]?.attach.map (injv.inv ·.val)

instance : LawfulGetElem (InjMap α β σ) α β Membership.mem where
  getElem?_def c i d := by simp only [getElem?]; grind

open Classical in
@[simp, grind =]
theorem getElem?_eq_getElem?_ext {k : α} :
    map[k]? = (Map.ext map)[k]? := by
  grind

end getElem?

section empty
variable [Map.Empty σ] [Map.LawfulEmpty σ] {n : Nat}

@[always_inline]
def empty (n : Nat := 1) : InjMap α β σ :=
  ofRaw <| Map.empty n

instance : Map.Empty (InjMap α β σ) where
  empty n := .empty n

instance : Map.LawfulEmpty (InjMap α β σ) where
  ext_empty n := by
    simp only [Map.empty, empty]
    apply Abstract.ExtMap.ext' <;> grind

@[simp, grind =]
theorem map_empty_eq (n : Nat) :
    empty n = (Map.empty n : InjMap α β σ) := by
  rfl

end empty

section insert
variable [Map.Insert σ] [Map.LawfulInsert σ] {key : α} {val : β}

@[always_inline]
def insert (map : InjMap α β σ) (key : α) (val : β) : InjMap α β σ :=
  ofRaw <| Map.insert map.raw (injk.map key) (injv.map val)

instance : Map.Insert (InjMap α β σ) where
  insert := insert

instance : Map.LawfulInsert (InjMap α β σ) where
  ext_insert s k v := by
    simp only [Map.insert, insert]
    apply Abstract.ExtMap.ext'
    · simp only [Abstract.ExtMap.map_eq, getElem_ext_eq_getElem_raw, Abstract.ExtMap.getElem_insert]
      grind
    · grind
    · grind

@[simp, grind =]
theorem insert_eq {k : α} {v : β} :
    map.insert k v = Map.insert map k v := by
  rfl

end insert

section push
variable {α β γ δ σ : Type _} [bijk : Bijection α γ] [injv : Injection β δ] [Map γ δ σ]
variable [Map.Ext σ] [Map.Push σ] {map : InjMap α β σ}

@[always_inline]
def nextKey (map : InjMap α β σ) : α :=
  bijk.inv (Map.Push.nextKey map.raw)

theorem nextKey_eq_nextKey_raw :
    map.nextKey = bijk.inv (Map.Push.nextKey map.raw) := by
  rfl

variable [Map.LawfulPush σ]

@[always_inline]
def push (map : InjMap α β σ) (val : β) : InjMap α β σ :=
  ofRaw (Map.push map.raw (injv.map val))

instance : Map.Push (InjMap α β σ) where
  nextKey := nextKey
  push := push

instance : Map.LawfulPush (InjMap α β σ) where
  not_mem_nextKey s := by
    have := mem_iff_mem_raw (map := s)
    simp only [Injection.map] at this
    have := s.hkey
    simp only [Map.Push.nextKey, nextKey]
    grind
  ext_push s v := by
    have hmem (s : InjMap α β σ) := mem_iff_mem_raw (map := s)
    have hext (s : InjMap α β σ) := @getElem_ext_eq_getElem_raw (map := s)
    simp only [Injection.map, Abstract.ExtMap.valid_iff] at hmem hext
    simp only [Map.push, push, Map.Push.nextKey, nextKey]
    apply Abstract.ExtMap.ext'
    · simp only [Abstract.ExtMap.valid_iff, Abstract.ExtMap.map_eq, getElem_ext_eq_getElem_raw,
        Abstract.ExtMap.getElem_push]
      grind
    · grind
    · grind

@[simp, grind =]
theorem nextKey_eq :
    map.nextKey = Map.Push.nextKey map := by
  rfl

@[simp, grind =]
theorem push_eq {v : β} :
    map.push v = Map.push map v := by
  rfl

end push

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
    · simp only [keys_eq, List.mem_map, Subtype.exists, Map.LawfulKeys.mem_keys]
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
