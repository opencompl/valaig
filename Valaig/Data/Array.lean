module

public section
namespace Valaig.Data.Array

variable {α : Type _} {arr : Array α}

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

end Valaig.Data.Array
