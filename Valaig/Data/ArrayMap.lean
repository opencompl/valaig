module

public import Valaig.Data.Class.Map
public import Valaig.Data.InjMap
public import Valaig.Data.Niche.Map

public section
namespace Valaig.Data.Array

open Class

variable {α : Type _} {arr : Array α}

instance : Map Nat α (Array α) where

instance : Map.Ext (Array α) where
  ext a := {
    valid i := i < a.size
    map i h := a[i]'h
    size := a.size
  }

@[always_inline]
instance : Map.DecidableExt (Array α) := by
  simp only [Map.DecidableExt, Map.ext, Map.Ext.ext]
  infer_instance

@[simp, grind =]
theorem mem_ext (i : Nat) :
    i ∈ (Map.ext arr) ↔ i < arr.size := by
  rfl

@[simp, grind =]
theorem getElem_ext {i : Nat} (h : (Map.ext arr).valid i) :
    (Map.ext arr)[i]'h = arr[i]'h := by
  rfl

@[simp, grind =]
theorem size_ext :
    (Map.ext arr).size = arr.size := by
  rfl

instance : Map.Empty (Array α) where
  empty := .emptyWithCapacity

@[simp, grind norm]
theorem map_empty_eq (n : Nat) :
    (Map.empty n : Array α) = .emptyWithCapacity n := by
  rfl

instance : Map.LawfulEmpty (Array α) where
  ext_empty n := by apply Abstract.ExtMap.ext' <;> grind

instance : Map.LawfulGetElem (Array α) where
  getElem_ext := by simp

/--
  Grow the array to contain at least size elements, filling in new elements with val.
-/
def growTo (arr : Array α) (size : Nat) (val : α) : Array α :=
  arr ++ .replicate (size - arr.size) val

section growTo
variable {size : Nat} {val : α}

@[simp, grind =]
theorem size_growTo :
    (growTo arr size val).size = max arr.size size := by
  grind [growTo]

@[simp, grind =]
theorem getElem_growTo {idx : Nat} h :
    (growTo arr size val)[idx]'h = arr[idx]?.getD val := by
  grind [growTo]

end growTo

/--
  Set the value at an index in the array, growing the array and filling with default if the index
  is not within the array.

  Currently growing the array is slightly costly so it is best to try to preinitialize the array
  where possible.
-/
@[inline]
def insertD (arr : Array α) (idx : Nat) (val default : α) : Array α :=
  if _ : idx < arr.size then
    arr.set idx val
  else if _ : idx = arr.size then
    arr.push val
  else
    (growTo arr idx default).push val

section insertD
variable {idx : Nat} {val default : α}

@[simp, grind =]
theorem size_insertD :
    (insertD arr idx val default).size = max arr.size (idx + 1) := by
  grind [insertD]

@[simp, grind =]
theorem getElem_insertD {idx' : Nat} h :
    (insertD arr idx' val default)[idx]'h =
      if idx = idx' then val else arr[idx]?.getD default := by
  grind [insertD]

instance : Map.InsertD (Array α) where
  insertD := insertD

@[simp, grind norm]
theorem map_insertD_eq :
    Map.insertD arr idx val default = insertD arr idx val default := by
  rfl

instance : Map.LawfulInsertD (Array α) where

end insertD

instance : Map.Push (Array α) where
  nextKey a := a.size
  push a v := a.push v

@[simp, grind norm]
theorem map_nextKey_push_eq :
    Map.Push.nextKey arr = arr.size := by
  rfl

@[simp, grind norm]
theorem map_push_eq {val : α} :
    Map.push arr val = arr.push val := by
  rfl

instance : Map.LawfulPush (Array α) where

instance : Map.Keys (Array α) where
  keys arr := .range arr.size

@[simp, grind =]
theorem keys_eq (arr : Array α) :
    Map.keys arr = .range arr.size := by
  rfl

instance : Map.LawfulKeys (Array α) where

end Array

/--
  A wrapper around `Array` that allows arbitrary types to be used as the key as long as they
  have an injection to `Nat`.
-/
abbrev ArrayMap (α β : Type _) [Class.Injection α Nat] : Type _ :=
  InjKeyMap α (Array β)

theorem ArrayMap.nextKey_eq {α β : Type _} [bij : Class.Bijection α Nat] (arr : ArrayMap α β):
    (Class.Map.Push.nextKey arr) = bij.inv arr.size := by
  simp only [Class.Map.Push.nextKey, InjMap.map_nextKey_raw]
  grind

grind_pattern ArrayMap.nextKey_eq => Class.Map.Push.nextKey arr, arr.size

@[grind =_]
theorem ArrayMap.mem_iff_lt_size {α β : Type _} [bij : Class.Bijection α Nat] {arr : ArrayMap α β} {key : α} :
    key ∈ arr ↔ bij.map key < arr.size := by
  simp only [InjMap.mem_ext, InjMap.mem_ext_raw, Class.Injection.map]
  grind

/--
  A wrapper around `Array` that allows treating it like a map from key to value as long as
  there is a niche value for the key that can be used as a tombstone and an injection
  from the key to `Nat`.
-/
abbrev ArrayNicheMap (α β : Type _) {γ : Type _} [DecidableEq γ] [Class.Injection α Nat] [Class.Niche β γ] : Type _ :=
  InjKeyMap α (Niche.Map β (Array _))

end Valaig.Data
