module

public import Valaig.ForLean.Prelude
public import Std.Data.HashSet
public import Valaig.Data.Class.Mapping
public import Valaig.Data.Abstract.ExtMap
import Std.Data.Iterators.Producers.Range
import Std.Data.Iterators.Lemmas.Producers.Range
public import Valaig.ForLean.Array

public section
namespace Valaig.Data
open Class

/--
  `Pool α` is a memory pool data structure that allows storing, modifying, retrieving and freeing
  values referenced by unique `Nat` indices.
-/
structure Pool (α β : Type _) [Injection α Nat] where
  values : Array β
  frees : Std.HashSet Nat

  freesValid : ∀ n ∈ frees, n < values.size

namespace Pool
variable {α β : Type _} [bij : Bijection α Nat] {pool : Pool α β} {key : α} {val : β}
attribute [local simp, local grind →] Pool.freesValid
attribute [local grind =] Std.HashSet.toList_iter
attribute [local grind =_] Std.HashSet.mem_toList Std.Iter.getElem?_toList_eq_atIdxSlow?

private theorem frees_perm :
    pool.frees.iter.toList.Perm (List.range pool.values.size |>.filter (· ∈ pool.frees)) := by
  simp only [Std.HashSet.toList_iter, List.perm_iff_count]
  grind [List.Nodup.count, Std.HashSet.distinct_toList, List.count_filter]

@[local simp, local grind =]
private theorem rco_eq_range {n : Nat} :
    (0...n).toList = List.range n := by
  apply List.ext_get <;> simp

@[local simp, local grind .]
private theorem size_frees_le_size_values :
    pool.frees.size ≤ pool.values.size := by
  rw [show pool.frees.size = pool.frees.iter.toList.length by simp, List.Perm.length_eq frees_perm]
  grind

/--
  The greatest number of elements that have been constructed up this point.
  As indices are reused with a free list, indices from the free list are
  guaranteed to be less than this.
-/
@[inline, local simp, local grind]
def capacity (pool : Pool α β) :=
  pool.values.size

@[inline]
def contains (pool : Pool α β) (key : α) : Bool :=
  bij.map key < pool.capacity ∧ bij.map key ∉ pool.frees

instance instMembership : Membership α (Pool α β) where
  mem pool key := pool.contains key

@[inline]
instance {pool : Pool α β} {key : α} : Decidable (key ∈ pool) := by
  simp +instances only [instMembership]
  infer_instance

@[local simp, local grind =]
private theorem mem_iff :
    key ∈ pool ↔ bij.map key < pool.capacity ∧ bij.map key ∉ pool.frees := by
  simp +instances only [instMembership, contains, decide_eq_true_iff]

@[simp, grind =]
theorem contains_eq_mem :
    pool.contains key = decide (key ∈ pool) := by
  grind [contains]

@[inline]
instance : GetElem (Pool α β) α β (fun pool key => key ∈ pool) where
  getElem pool key h := pool.values[bij.map key]

@[local simp, local grind =]
private theorem getElem_eq (h : key ∈ pool) :
    pool[key] = pool.values[bij.map key] := by
  rfl

@[inline]
instance : GetElem? (Pool α β) α β (fun pool key => key ∈ pool) where
  getElem? pool key := if h : key ∈ pool then pool[key] else none

instance : LawfulGetElem (Pool α β) α β (fun pool key => key ∈ pool) where
  getElem?_def := by simp +instances only [instGetElem?Mem]; grind

/--
  Return the number of elements currently in the pool.
-/
@[inline, local simp, local grind]
def size (pool : Pool α β) : Nat :=
  pool.capacity - pool.frees.size

/--
  Return a new index that is not currently valid within the pool. This can be used with `insert`
  to manually construct a new element in the pool.
-/
@[inline]
def nextIdx (pool : Pool α β) : α :=
  bij.inv <| pool.frees.iter.atIdxSlow? 0 |>.getD pool.capacity

@[simp, grind .]
theorem nextIdx_not_in :
    pool.nextIdx ∉ pool := by
  grind [nextIdx]


/--
  An extensional view of the pool that is blind to the underlying free lists/ordering.
-/
@[expose, instance_reducible]
def extMap (pool : Pool α β) : Abstract.ExtMap α β :=
  .mk
    (valid := (· ∈ pool))
    (map := fun key valid => pool[key])
    (size := pool.size)

@[simp, grind =]
theorem mem_extMap :
    key ∈ pool.extMap ↔ key ∈ pool := by
  rfl

@[simp, grind =]
theorem getElem_extMap (mem : key ∈ extMap pool) :
    pool.extMap[key]'mem = pool[key] := by
  rfl

@[simp, grind =]
theorem size_extMap :
    pool.extMap.size = pool.size := by
  rfl

/--
  Create an empty pool with no memory allocated for elements.
-/
@[inline]
def empty : Pool α β :=
  { values := #[], frees := .emptyWithCapacity, freesValid := by grind }

@[simp, grind .]
theorem not_mem_empty :
    ¬(key ∈ (empty : Pool α β)) := by
  grind [empty]

@[simp, grind =]
theorem size_empty :
    (empty : Pool α β).size = 0 := by
  grind [empty]

@[simp, grind =]
theorem capacity_empty :
    (empty : Pool α β).capacity = 0 := by
  grind [empty]

@[simp, grind =]
theorem extMap_empty :
    (.empty : Pool α β).extMap = .empty := by
  apply Abstract.ExtMap.ext'
  <;> grind [empty]

@[inline]
instance : Inhabited (Pool α β) where
  default := empty

section erase
variable [Inhabited β]

/--
  Remove an element from the pool by index.
-/
@[inline]
def erase (pool : Pool α β) (key : α) (mem : key ∈ pool := by grind) : Pool α β :=
  {
    values := pool.values.set (bij.map key) Inhabited.default
    frees := pool.frees.insert (bij.map key)
    freesValid := by grind
  }

variable {mem : key ∈ pool} {key' : α}
attribute [local simp, local grind] erase

@[simp, grind =]
theorem mem_erase_iff :
    key' ∈ (pool.erase key mem) ↔ key' ≠ key ∧ key' ∈ pool := by
  grind

@[simp, grind =]
theorem getElem_erase (h : key' ∈ pool.erase key mem) :
    (pool.erase key mem)[key']'h = pool[key'] := by
  grind

@[simp, grind =]
theorem size_erase :
    (pool.erase key mem).size = pool.size - 1 := by
  grind

@[simp, grind =]
theorem capacity_erase :
    (pool.erase key mem).capacity = pool.capacity := by
  grind

@[simp, grind =]
theorem extMap_erase :
    (pool.erase key mem).extMap = pool.extMap.erase key := by
  apply Abstract.ExtMap.ext'
  <;> grind

end erase

/--
  Insert an element with index `nextIdx`.
-/
@[inline]
def push (pool : Pool α β) (val : β) : Pool α β :=
  if hempty : pool.frees.isEmpty then
    {
      values := pool.values.push val
      frees := pool.frees
      freesValid := by grind
    }
  else
    match h : pool.frees.iter.atIdxSlow? 0 with
    | some n => {
        values := pool.values.set n val <| by apply pool.freesValid; grind
        frees := pool.frees.erase n
        freesValid := by grind
      }
    | none => by grind [Std.HashSet.isEmpty_eq_size_eq_zero]

section push
attribute [local simp, local grind] push nextIdx
attribute [local grind =] Std.HashSet.isEmpty_eq_size_eq_zero

@[simp, grind =]
theorem mem_push_iff :
    key ∈ pool.push val ↔
      key ∈ pool ∨ key = pool.nextIdx := by
  grind

@[simp, grind =]
theorem getElem_push [DecidableEq α] (mem : key ∈ pool.push val) :
    (pool.push val)[key]'mem =
      if h : key = pool.nextIdx then
        val
      else
        pool[key] := by
  grind

@[simp, grind =]
theorem size_push :
    (pool.push val).size = pool.size + 1 := by
  grind [size_frees_le_size_values]

@[simp]
theorem capacity_push :
    (pool.push val).capacity ≤ pool.capacity + 1 := by
  grind

grind_pattern capacity_push => (pool.push val).capacity

@[simp, grind =]
theorem extMap_push :
    (pool.push val).extMap = pool.extMap.push pool.nextIdx val := by
  apply Abstract.ExtMap.ext'
  <;> grind

end push

set_option linter.unusedVariables false in
/--
  Replace an element at the given index with the result of applying `f` to it.
  The reference count to the element is decremented before applying `f`, allowing in-place updates.
-/
@[inline]
def modify (pool : Pool α β) (key : α) (f : β -> β) (mem : key ∈ pool := by grind) : Pool α β :=
  { pool with
    values := pool.values.modify (bij.map key) f
    freesValid := by grind
  }

section modify
variable {f : β -> β} {mem : key ∈ pool} {key' : α}
attribute [local simp, local grind] modify

@[simp, grind =]
theorem mem_modify_iff :
    key' ∈ (pool.modify key f mem) ↔ key' ∈ pool := by
  grind

@[simp, grind =]
theorem getElem_modify [DecidableEq α] {mem' : key' ∈ pool.modify key f mem}:
    (pool.modify key f mem)[key']'mem' =
      if key' = key then
        f pool[key']
      else
        pool[key'] := by
  grind

@[simp, grind =]
theorem size_modify :
    (pool.modify key f).size = pool.size := by
  grind

@[simp, grind =]
theorem capacity_modify :
    (pool.modify key f).capacity = pool.capacity := by
  grind

@[simp, grind =]
theorem extMap_modify :
    (pool.modify key f mem).extMap = pool.extMap.modify key f := by
  apply Abstract.ExtMap.ext'
  <;> grind

end modify

set_option linter.unusedVariables false in
/--
  Move a value from an index into the pool to another index that is currently free or the same index,
  resizing if required.
-/
def move [Inhabited β] (pool : Pool α β) (old new : α)
    (mem : old ∈ pool := by grind)
    (notmem : new ∉ pool ∨ new = old := by grind) : Pool α β :=
  let old := bij.map old
  let new := bij.map new
  if _ : new = old then
    pool
  else
    -- Erase new from the free-list if needed and expand the array to have space
    let pool : { p : Pool α β // old < p.capacity ∧ new < p.capacity } :=
      if _ : new < pool.capacity then
        ⟨{ pool with
          frees := pool.frees.erase new
          freesValid := by grind
        }, by grind⟩
      else
        let ⟨pool, _⟩ := resize old new pool
        ⟨{ pool with
          values := pool.values.push Inhabited.default
          freesValid := by grind
        }, by grind⟩

    { values := pool.val.values.swap old new
      frees := pool.val.frees.insert old
      freesValid := by grind
    }
where
  -- Expand the array with freed default elements up to a size of new
  resize (old new : Nat) (pool : Pool α β) (size : pool.capacity ≤ new := by grind) :
      { p : Pool α β // p.capacity = new } :=
    if _ : pool.capacity = new then
      ⟨pool, by grind⟩
    else
      resize old new {
        values := pool.values.push Inhabited.default
        frees := pool.frees.insert pool.capacity
        freesValid := by grind
      }
  termination_by new + 1 - pool.capacity
  decreasing_by grind

section move
variable [Inhabited β]
attribute [local simp, local grind] move

section resize
variable {old new : Nat} (size : pool.capacity ≤ new)

@[simp, grind =]
private theorem move.size_resize :
    (move.resize old new pool size).val.size = pool.size := by
  fun_induction move.resize <;> grind

@[simp, grind =]
private theorem move.size_values_resize :
    (move.resize old new pool size).val.values.size = new := by
  grind

@[simp, grind =]
private theorem move.size_frees_resize :
    (move.resize old new pool size).val.frees.size = pool.frees.size + (pool.capacity...new).size := by
  fun_induction move.resize <;> grind [Nat.size_rco]

@[simp, grind =]
private theorem move.mem_resize :
    key ∈ (move.resize old new pool size).val ↔ key ∈ pool  := by
  fun_induction move.resize <;> grind

@[simp, grind =]
private theorem move.mem_frees_resize {idx : Nat} :
    idx ∈ (move.resize old new pool size).val.frees ↔
      idx ∈ pool.frees ∨ idx ∈ (pool.capacity...new) := by
  fun_induction move.resize <;> grind [Std.Rco.mem_iff]

@[simp, grind =]
private theorem move.getElem_values_resize mem mem' :
    (move.resize old new pool size).val.values[bij.map key]'mem = pool[key]'mem' := by
  fun_induction move.resize <;> grind

end resize

variable {old new : α} (mem : old ∈ pool) (notmem : ¬new ∈ pool ∨ new = old)

@[simp, grind =]
theorem size_move :
    (pool.move old new mem notmem).size = pool.size := by
  simp only [move]
  split
  · grind
  · split
    · have : pool.frees.isEmpty = false := by grind [Std.HashSet.isEmpty_iff_forall_not_mem]
      grind [Std.HashSet.isEmpty_eq_size_eq_zero]
    · grind [Std.Rco.mem_iff, Nat.size_rco]

@[simp, grind =]
theorem capacity_move :
    (pool.move old new mem notmem).capacity = max pool.capacity (bij.map new + 1) := by
  grind

@[simp, grind =]
theorem mem_move :
    key ∈ pool.move old new mem notmem ↔
      (key ≠ old ∧ key ∈ pool) ∨ key = new := by
  grind [Std.Rco.mem_iff]

@[simp, grind =]
theorem getElem_move [DecidableEq α] (mem' : key ∈ pool.move old new mem notmem) :
    (pool.move old new mem notmem)[key]'mem' =
      if _ : key = new then
        pool[old]'mem
      else
        have h : key ∈ pool := by grind
        pool[key]'h := by
  grind

@[simp, grind =]
theorem extMap_move :
    extMap (pool.move old new mem notmem) = (extMap pool).move old new := by
  apply Abstract.ExtMap.ext'
  <;> grind

end move

/--
  Return an iterator over the valid indices in the pool.
-/
@[inline]
def iter (pool : Pool α β) :=
  (0...pool.values.size).iter.filter (· ∉ pool.frees) |>.map bij.inv

@[simp, grind =]
theorem mem_iter_toList_iff_mem :
    key ∈ pool.iter.toList ↔ key ∈ pool := by
  simp [iter]
  grind

@[simp, grind =]
theorem length_iter_eq_size :
    pool.iter.length = pool.size := by
  simp only [iter, Std.Iter.length_map]
  simp only [← Std.Iter.length_toList_eq_length, Std.Iter.toList_filter, ← List.countP_eq_length_filter]
  have {α : Type} {l : List α} f : l.countP f = l.length - l.countP (!f ·) := by grind [List.length_eq_countP_add_countP]
  rw [this, Std.Rco.toList_iter, Std.Rco.length_toList]
  congr 1
  rw [show pool.frees.size = pool.frees.iter.toList.length by simp, List.Perm.length_eq frees_perm]
  grind

@[simp, grind =]
theorem length_toList_iter :
    pool.iter.toList.length = pool.size := by
  simp

@[simp, grind .]
theorem nodup_toList_iter :
    pool.iter.toList.Nodup := by
  simp only [List.Nodup, iter, Std.Iter.toList_map, List.pairwise_map,
    Std.Iter.toList_filter, List.pairwise_filter]
  apply List.Pairwise.imp ?_ Std.Rco.pairwise_toList_ne
  grind

theorem distinct_toList_iter {idx idx' : Nat} (h : idx < pool.size) (h' : idx' < pool.size)
    (diff : idx ≠ idx') :
      pool.iter.toList[idx] ≠ pool.iter.toList[idx'] := by
  grind [nodup_toList_iter (pool := pool), List.pairwise_iff_getElem]

grind_pattern distinct_toList_iter => pool.iter.toList[idx]'_, pool.iter.toList[idx']'_ where
  idx =/= idx'

end Valaig.Data.Pool
