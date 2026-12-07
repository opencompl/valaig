module

public import Valaig.Data.Map.Basic
public import Valaig.Data.Map.Inj
public import Valaig.Data.Niche.Map

public section
namespace Valaig.Data.Map.Array
variable {α : Type _} {arr : Array α} {k : Nat} {v : α}

instance : Map Nat α (Array α) where
  mem arr k := k < arr.size
  map := getElem
  size := Array.size

@[simp, grind norm]
theorem mem_iff :
    instMem.mem arr k ↔ k < arr.size := by
  rfl

@[simp, grind norm]
theorem map_eq :
    (instGetElem (σ := Array α)).getElem = getElem := by
  rfl

@[simp, grind norm]
theorem size_eq :
    size (σ := Array α) = Array.size := by
  rfl

instance : DecidableMem (Array α) := by
  simp only [DecidableMem, Map.mem]
  infer_instance

instance  : Keys (Array α) where
  keys arr := .range arr.size

instance : Empty (Array α) where
  empty n := .emptyWithCapacity n

instance : Push (Array α) where
  nextKey := Array.size
  push := Array.push

@[simp, grind =]
theorem nextKey_eq :
    Push.nextKey arr = arr.size := by
  rfl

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

end insertD

instance : InsertD (Array α) where
  insertD := insertD

instance : Set (Array α) where
  set arr k v h := Array.set arr k v h

end Map.Array
open Map

/--
  A wrapper around `Array` that allows arbitrary types to be used as the key as long as they
  have an injection to `Nat`.
-/
abbrev ArrayMap (α β : Type _) [Class.Injection α Nat] : Type _ :=
  Map.InjKeyMap α (Array β)

theorem ArrayMap.nextKey_eq {α β : Type _} [bij : Class.Bijection α Nat] (arr : ArrayMap α β):
    (Map.nextKey arr) = bij.inv arr.size := by
  simp [InjMap.size_raw, InjMap.nextKey_raw]

grind_pattern ArrayMap.nextKey_eq => Push.nextKey arr, arr.size

@[grind =_]
theorem ArrayMap.mem_iff_lt_size {α β : Type _} [bij : Class.Bijection α Nat] {arr : ArrayMap α β} {key : α} :
    key ∈ arr ↔ bij.map key < arr.size := by
  simp [InjMap.mem_raw, InjMap.size_raw]

/--
  A wrapper around `Array` that allows treating it like a map from key to value as long as
  there is a niche value for the key that can be used as a tombstone and an injection
  from the key to `Nat`.
-/
abbrev ArrayNicheMap (α β : Type _) {γ : Type _} [DecidableEq γ] [Class.Injection α Nat] [Class.Niche β γ] : Type _ :=
  Map.InjKeyMap α (Niche.Map β (Array _))

end Valaig.Data
