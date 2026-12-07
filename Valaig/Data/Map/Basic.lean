module

import Valaig.ForLean.Prelude

public section
namespace Valaig.Data

/--
  A map is a generalzed version of GetElem, where a type has a membership predicate, map function
  from keys to values and size.
-/
class Map (α β : outParam (Type _)) (σ : Type _) where
  mem (map : σ) (key : α) : Prop
  map (map : σ) (key : α) (h : mem map key := by grind) : β
  size (map : σ) : Nat

namespace Map
variable {α β σ : Type _} [Map α β σ] {map : σ}

instance (priority := low) instMem [map : Map α β σ] : Membership α σ where
  mem := mem

@[simp, grind norm]
theorem mem_eq_mem {k : α} :
    mem map k ↔ k ∈ map := by
  rfl

@[simp]
abbrev DecidableMem (σ : Type _) [map : Map α β σ] :=
  DecidableRel map.mem

instance {key : α} [Decidable (mem map key)] : Decidable (key ∈ map) := by
  simp only [Membership.mem]
  infer_instance

instance (priority := low) instGetElem [map : Map α β σ] : GetElem σ α β (fun m k => k ∈ m) where
  getElem map key h := Map.map map key h

@[simp, grind norm]
theorem map_eq_getElem {k : α} (h : mem map k) :
    Map.map map k h = map[k] := by
  rfl

@[ext, grind ext]
structure Mono [Map α β σ] (old new : σ) where
  mem_mono {k : α} : k ∈ old → k ∈ new := by grind
  getElem_mono {k : α} h : old[k]'h = new[k] := by grind
  size_mono : size old ≤ size new

instance (priority := low) : LE σ where
  le := Mono

@[grind norm]
theorem sub_iff {old new : σ} :
    old ≤ new ↔ Mono old new := by
  rfl

export Mono (mem_mono getElem_mono size_mono)
attribute [simp, grind .] mem_mono
attribute [simp] getElem_mono size_mono
grind_pattern getElem_mono => Mono old new, new[k]
grind_pattern size_mono => Mono old new, size new

@[simp, grind .]
theorem mono_rfl {map : σ} :
    map ≤ map := by
  constructor <;> grind

@[simp]
theorem mono_trans {a b c : σ} :
    a ≤ b → b ≤ c → a ≤ c := by
  intros
  constructor <;> grind

grind_pattern mono_trans => a ≤ c, a ≤ b
grind_pattern mono_trans => a ≤ c, b ≤ c

instance : Std.IsPreorder σ where
  le_refl := by apply mono_rfl
  le_trans := by apply mono_trans

@[instance_reducible, expose]
def mapState {δ : Type _} (f : δ -> σ) : Map α β δ where
  mem map key := key ∈ f map
  map map key h := (f map)[key]
  size map := size (f map)

section mapState
variable {δ : Type _} {f : δ -> σ}

@[simp]
theorem mem_mapState {k : α} (map : δ) :
    (instMem (map := mapState f)).mem map k ↔ k ∈ f map := by
  rfl

@[simp, grind =]
theorem getElem_mapState {k : α} (map : δ) h :
    (instGetElem (map := mapState f)).getElem map k h = (f map)[k] := by
  rfl

@[simp]
theorem size_mapState (map : δ) :
    (mapState f).size map = size (f map) := by
  rfl

instance [DecidableMem σ] : DecidableMem (map := mapState f) δ := by
  simp only [DecidableMem, mem]
  infer_instance

end mapState

/--
  Returns a list of the keys valid in the map. As this returns a list, it is slow and should not
  be used at runtime, but is useful for reasoning.
-/
class Keys {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  keys : σ -> List α

  mem_keys {m k} :
    k ∈ (keys m) ↔ k ∈ m := by grind

  nodup_keys {m} :
    (keys m).Nodup := by grind

  length_keys {m : σ} :
    (keys m).length = size m := by grind

export Keys (keys mem_keys nodup_keys length_keys)
attribute [simp, grind =] mem_keys length_keys
attribute [simp, grind .] nodup_keys

@[simp, grind .]
theorem keys_mono [Keys σ] {old new : σ} (mono : old ≤ new) :
    (keys old) ⊆ (keys new) := by
  grind

/--
  A generalization of EmptyCollection that allows for a capacity hint.
-/
class Empty {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  empty (size : Nat := 1) : σ

  mem_empty {n k} :
    k ∉ (empty n) := by grind

  size_empty {n} :
    size (empty n) = 0 := by grind

export Empty (empty mem_empty size_empty)
attribute [simp, grind .] mem_empty
attribute [simp, grind =] size_empty

instance (priority := low) [Empty σ] : Inhabited σ where
  default := empty

@[simp, grind =]
theorem keys_empty [Keys σ] [Empty σ] {n : Nat} :
    keys (empty n : σ) = [] := by
  simp [List.eq_nil_iff_forall_not_mem]

@[simp, grind .]
theorem mono_empty [Empty σ] {n : Nat} :
    (empty n) ≤ map := by
  constructor <;> grind

open Classical in
/--
  Adds a new element to the map at an arbitrary but known key.
-/
class Push {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  nextKey (map : σ) : α
  push (map : σ) (val : β) : σ

  not_mem_nextKey {m} :
    nextKey m ∉ m := by grind

  mem_push {m k v} :
    k ∈ (push m v) ↔ k ∈ m ∨ k = nextKey m := by grind

  map_push {m : σ} {v k} mem :
    (push m v)[k]'mem = if _ : k = nextKey m then v else m[k] := by grind

  size_push {m v} :
    size (push m v) = (size m) + 1 := by grind

export Push (nextKey push not_mem_nextKey mem_push map_push size_push)
attribute [simp, grind .] not_mem_nextKey
attribute [simp, grind =] mem_push map_push size_push

theorem keys_push [Keys σ] [Push σ] {v : β} :
    (keys (push map v)).Perm (nextKey map :: keys map) := by
  grind [List.perm_ext_iff_of_nodup]

@[simp, grind! .]
theorem mono_push [Push σ] {v : β} :
    map ≤ (push map v) := by
  constructor <;> grind

open Classical in
/--
  Insert a value into the map, overriding the current value if the key is already present.
-/
class Insert {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  insert (map : σ) (key : α) (val : β) : σ

  mem_insert {m k v k'} :
    k' ∈ (insert m k v) ↔ k' ∈ m ∨ k' = k := by grind

  map_insert {m : σ} {k v k'} mem :
    (insert m k v)[k']'mem = if _ : k = k' then v else m[k'] := by grind

  size_insert {m k v} :
    size (insert m k v) = if k ∈ m then size m else (size m) + 1 := by grind

export Insert (insert mem_insert map_insert size_insert)
attribute [simp, grind =] mem_insert map_insert size_insert

open Classical in
theorem keys_insert [Keys σ] [Insert σ] {m : σ} {k : α} {v : β} :
    (keys (insert m k v)).Perm <|
      if k ∈ m then
        keys m
      else
        k :: keys m := by
  grind [List.perm_ext_iff_of_nodup]

@[simp, grind! .]
theorem mono_insert [Insert σ] {k : α} {v : β} (unused : k ∉ map) :
    map ≤ insert map k v := by
  constructor <;> grind

open Classical in
/--
  Insert a value into the map, potentially adding extra new values to the map, assigned to a
  default value. This is useful for defining an insert operation on arrays.
-/
class InsertD {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  insertD (map : σ) (key : α) (val default : β) : σ

  mem_insertD_of_mem {m k v d k'} :
    k' ∈ m → k' ∈ (insertD m k v d) := by grind

  mem_insertD_self {m k v d} :
    k ∈ insertD m k v d := by grind

  map_insertD {m : σ} {k v d} {k' : α} mem :
    (insertD m k v d)[k']'mem =
      if k' = k then
        v
      else if _ : k' ∈ m then
        m[k']
      else
        d := by grind

  size_insertD {m k v d} :
    size (insertD m k v d) ≥ size m := by grind

export InsertD (insertD mem_insertD_of_mem mem_insertD_self map_insertD size_insertD)
attribute [simp, grind .] mem_insertD_of_mem mem_insertD_self size_insertD
attribute [simp, grind =] map_insertD

instance [Insert σ]  : InsertD σ where
  insertD m k v _ := insert m k v

open Classical in
/--
  Update a value at an index known to already be valid.
-/
class Set {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  set (map : σ) (key : α) (val : β) (h : key ∈ map := by grind) : σ

  mem_set {m k v h k'} :
    k' ∈ (set m k v h) ↔ k' ∈ m := by grind

  map_set {m : σ} {k v h k'} mem :
    (set m k v h)[k']'mem = if k' = k then v else m[k'] := by grind

  size_set {m k v h} :
    size (set m k v h) = size m := by grind

export Set (set mem_set map_set size_set)
attribute [simp, grind =] mem_set map_set size_set

theorem keys_set [Keys σ] [Set σ] {k : α} {v : β} h :
    keys (set map k v h) |>.Perm <| keys map := by
  grind [List.perm_ext_iff_of_nodup]

instance (priority := low) [Insert σ] :Set σ where
  set m k v _ := insert m k v

open Classical
/--
  Erase a value from an index, doing nothing if the index has no value.
-/
class Erase {α β : outParam (Type _)} (σ : Type _) [Map α β σ] where
  erase (map : σ) (key : α) : σ

  mem_erase {m k k'} :
    k' ∈ (erase m k) ↔ k' ∈ m ∧ k' ≠ k := by grind

  map_erase {m k} {k' : α} mem :
    (erase m k)[k']'mem = m[k'] := by grind

  size_erase {m k} :
    size (erase m k) = if k ∈ m then size m - 1 else size m := by grind

export Erase (erase mem_erase map_erase size_erase)
attribute [simp, grind =] mem_erase map_erase size_erase

theorem keys_erase [Keys σ] [Erase σ] {k : α} :
    keys (erase map k) |>.Perm <| (keys map).erase k := by
  rw [List.perm_ext_iff_of_nodup]
  · grind [List.Nodup.mem_erase_iff]
  · grind
  · grind

end Valaig.Data.Map
