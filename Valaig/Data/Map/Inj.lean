module

public import Valaig.Data.Map.Basic
public import Valaig.Data.Class.Mapping
import Valaig.ForLean.List

public section
namespace Valaig.Data.Map

open Class

/--
  `InjMap` wraps the functions of a `Map` with a pair of injections for the keys and values,
  allowing a map with a more restricted type (such as a `ByteArray`) to be used with any types
  that can be injected into types it can use.
-/
structure InjMap {γ δ : Type _} (α β σ : Type _) [injk : Injection α γ] [injv : Injection β δ] [Map γ δ σ] where
  ofRaw ::
    raw : σ
    hkey : ∀ (k : γ), k ∈ raw → k ∈ injk.domain := by grind
    hval : ∀ (k : γ) h, raw[k]'h ∈ injv.domain := by grind
deriving Repr

abbrev InjKeyMap {γ β : Type _} (α σ : Type _) [Injection α γ] [Map γ β σ] : Type _ :=
  InjMap α β σ

abbrev InjValMap {δ α : Type _} (β σ : Type _) [Injection β δ] [Map α δ σ] : Type _ :=
  InjMap α β σ

namespace InjMap
variable {α β γ δ σ : Type _} [injk : Injection α γ] [injv : Injection β δ] [Map γ δ σ]
variable {map : InjMap α β σ} {k : α} {v : β}
attribute [local grind →] InjMap.hkey InjMap.hval

instance : Map α β (InjMap α β σ) where
  mem map k := injk.map k ∈ map.raw
  map map k h := injv.inv map.raw[injk.map k]
  size map := size map.raw

instance [DecidableMem σ] : DecidableMem (InjMap α β σ) := by
  infer_instance

@[local simp, local grind =]
theorem size_raw :
    size map = size map.raw := by
  rfl

@[local simp, local grind =]
theorem mem_raw :
    k ∈ map ↔ injk.map k ∈ map.raw := by
  rfl

@[local simp, local grind =]
theorem getElem_raw h :
    map[k]'h = injv.inv map.raw[injk.map k] := by
  rfl

@[always_inline, simp, grind unfold]
abbrev size (map : InjMap α β σ) : Nat :=
  Map.size map

instance [Keys σ] : Keys (InjMap α β σ) where
  keys map := (keys map.raw).attach.map (injk.inv ·.val)
  mem_keys := by simp; grind

@[always_inline, simp, grind unfold]
abbrev keys [Keys σ] (map : InjMap α β σ) : List α :=
  Map.keys map

instance [Empty σ] : Empty (InjMap α β σ) where
  empty n := { raw := empty n }

@[always_inline, simp, grind unfold]
abbrev empty [Empty σ] (n : Nat := 1) : InjMap α β σ :=
  Map.empty n

section push
variable {α β γ δ σ : Type _} [bijk : Bijection α γ] [injv : Injection β δ] [Map γ δ σ]
variable {map : InjMap α β σ} [Push σ]

instance : Push (InjMap α β σ) where
  nextKey map := bijk.inv (nextKey map.raw)
  push map val := ofRaw (push map.raw (injv.map val))
  not_mem_nextKey := by simp
  mem_push := by simp; grind
  map_push := by simp; grind

@[always_inline, simp, grind unfold]
abbrev nextKey (map : InjMap α β σ) : α :=
  Map.nextKey map

@[always_inline, simp, grind unfold]
abbrev push (map : InjMap α β σ) (val : β) : InjMap α β σ :=
  Map.push map val

theorem nextKey_raw :
    Map.nextKey map = bijk.inv (Map.nextKey map.raw) := by
  rfl

end push

instance [Insert σ] : Insert (InjMap α β σ) where
  insert map key val := ofRaw (insert map.raw (injk.map key) (injv.map val))

@[always_inline, simp, grind unfold]
abbrev insert [Insert σ] (map : InjMap α β σ) (key : α) (val : β) : InjMap α β σ :=
  Map.insert map key val

instance [Set σ] : Set (InjMap α β σ) where
  set map key val h := ofRaw (set map.raw (injk.map key) (injv.map val))

@[always_inline, simp, grind unfold]
abbrev set [Set σ] (map : InjMap α β σ) (key : α) (val : β) (h : key ∈ map := by grind) : InjMap α β σ :=
  Map.set map key val

instance [Erase σ] : Erase (InjMap α β σ) where
  erase map key := ofRaw (erase map.raw (injk.map key))

@[always_inline, simp, grind unfold]
abbrev erase [Erase σ] (map : InjMap α β σ) (key : α) : InjMap α β σ :=
  Map.erase map key

end Valaig.Data.Map.InjMap
