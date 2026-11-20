module

public import Valaig.ForLean.Prelude
public import Std.Data.HashMap
import Valaig.ForLean.Function

public section
namespace Valaig.Data.Abstract

/--
  ExtMap is a noncomputable extensional view of HashMap style datastructures with a validity
  predicate, map for valid keys and a size. It is useful for proofs by allowing to abstract away
  from the concrete details of a datastructure.
-/
@[ext, local grind ext]
structure ExtMap (α β : Type _) where
  valid : α -> Prop
  map (key : α) (h : valid key) : β
  size : Nat

namespace ExtMap
variable {α β : Type _} {map : ExtMap α β} {key : α} {value : β}
section classical
open Classical

@[ext (iff := false), grind ext]
theorem ext' (a b : ExtMap α β)
    (valid : ∀ key, a.valid key = b.valid key)
    (map : ∀ key h, a.map key h = b.map key (by grind))
    (size : a.size = b.size) :
    a = b := by
  apply ExtMap.ext
  · grind
  · apply hfunext
    · grind
    · intros
      apply hfunext
      <;> grind
  · grind

instance : Membership α (ExtMap α β) where
  mem map key := map.valid key

@[local grind =_]
theorem valid_iff :
    map.valid key ↔ key ∈ map := by
  rfl

@[always_inline]
instance {m : ExtMap α β} {k : α} [Decidable (m.valid k)] : Decidable (k ∈ m) := by
  infer_instance

@[always_inline]
instance : GetElem (ExtMap α β) α β (fun map key => key ∈ map) where
  getElem := ExtMap.map

@[local grind =_]
theorem map_eq (h : key ∈ map) :
    map.map key h = map[key] := by
  rfl

@[simp, grind =]
theorem mem_mk {valid map size} :
    key ∈ (.mk valid map size : ExtMap α β)  ↔ valid key := by
  rfl

@[simp, grind =]
theorem getElem_mk {valid map size} h :
    (.mk valid map size : ExtMap α β)[key]'h = map key h := by
  rfl

structure Monotone (old new : ExtMap α β) : Prop where
  valid (key : α) : old.valid key → new.valid key
  map (key : α) (h : old.valid key) : old.map key h = new.map key (valid key h)
  sized : old.size ≤ new.size

@[always_inline]
instance : LE (ExtMap α β) where
  le := Monotone

@[simp, grind =]
theorem mono_iff {old new : ExtMap α β} :
    old.Monotone new ↔ old ≤ new := by
  rfl

instance : Std.IsPreorder (ExtMap α β) := by
  apply Std.IsPreorder.of_le
  <;> constructor
  · intros; constructor <;> simp
  · simp only [←mono_iff]; intros; constructor <;> grind only [Monotone]

section Monotone
variable {old new : ExtMap α β}

@[grind .]
theorem mem_mono (mono : old ≤ new) (h : key ∈ old) :
    key ∈ new := by
  grind [mono.valid]

theorem getElem_mono (mono : old ≤ new) (h : key ∈ old) {h' : key ∈ new} :
    new[key]'h' = old[key] := by
  grind [mono.map]

grind_pattern getElem_mono => new[key], old ≤ new

@[grind .]
theorem size_mono (mono : old ≤ new) :
    old.size ≤ new.size :=
  mono.sized

end Monotone

def empty : ExtMap α β :=
  .mk
    (valid := fun _ => False)
    (map := by grind)
    (size := 0)

section empty
attribute [local simp, local grind] empty

@[simp, grind =]
theorem size_empty :
    (empty : ExtMap α β).size = 0 := by
  grind

@[simp, grind .]
theorem mem_empty :
    key ∉ (empty : ExtMap α β) := by
  grind

@[simp, grind .]
theorem mono_empty (new : ExtMap α β) :
    empty ≤ new := by
  constructor <;> grind

end empty

set_option linter.unusedVariables false in
noncomputable def push (map : ExtMap α β) (key : α) (value : β) (new : key ∉ map := by grind) : ExtMap α β :=
  .mk
    (valid := fun key' => key' ∈ map ∨ key = key')
    (map := fun key _ => if h : key ∈ map then map[key] else value)
    (size := map.size + 1)

section push
variable {key : α} {value : β} (new : key ∉ map)
attribute [local simp, local grind] push

@[simp, grind =]
theorem size_push :
    (map.push key value new).size = map.size + 1 := by
  grind

@[simp]
theorem mem_push_old {old : α} (h : old ∈ map) :
    old ∈ (map.push key value new) := by
  grind

@[simp]
theorem mem_push_self :
    key ∈ (map.push key value new) := by
  grind

@[simp, grind =]
theorem mem_push {key' : α} :
    key' ∈ (map.push key value new) ↔
      key' ∈ map ∨ key' = key := by
  grind

@[simp]
theorem getElem_push_old {old : α} (mem : old ∈ map) :
    (map.push key value new)[old] = map[old] := by
  grind

@[simp]
theorem getElem_push_self :
    (map.push key value new)[key] = value := by
  grind

@[simp, grind =]
theorem getElem_push {key' : α} (mem : key' ∈ map.push key value new) :
    (map.push key value new)[key'] =
      if _ : key' = key then value else map[key'] := by
  grind

@[simp, grind! .]
theorem mono_push :
    map ≤ map.push key value new := by
  constructor <;> grind [push]

end push

noncomputable def insert (map : ExtMap α β) (key : α) (value : β) : ExtMap α β :=
  .mk
    (valid := fun key' => key' ∈ map ∨ key' = key)
    (map := fun key' _ => if _ : key' = key then value else map[key'])
    (size := if key ∈ map then map.size else map.size + 1)

section insert
variable {key : α} {value : β}
attribute [local simp, local grind] insert

@[simp]
theorem size_insert_mem (mem : key ∈ map) :
    (map.insert key value).size = map.size := by
  grind

@[simp]
theorem size_insert_not_mem (notmem : key ∉ map) :
    (map.insert key value).size = map.size + 1 := by
  grind

@[simp, grind =]
theorem size_insert :
    (map.insert key value).size = if key ∈ map then map.size else map.size + 1 := by
  grind

@[simp]
theorem mem_insert_old {old : α} (h : old ∈ map) :
    old ∈ (map.insert key value) := by
  grind

@[simp]
theorem mem_insert_self :
    key ∈ (map.insert key value) := by
  grind

@[simp, grind =]
theorem mem_insert {key' : α} :
    key' ∈ (map.insert key value) ↔
      key' ∈ map ∨ key' = key := by
  grind

@[simp]
theorem getElem_insert_old_not_mem {old : α} (mem : old ∈ map) (notmem : key ∉ map) :
    (map.insert key value)[old] = map[old] := by
  grind

@[simp]
theorem getElem_insert_self :
    (map.insert key value)[key] = value := by
  grind

@[simp, grind =]
theorem getElem_insert {key' : α} (mem : key' ∈ map.insert key value) :
    (map.insert key value)[key'] =
      if _ : key' = key then value else map[key'] := by
  grind

@[simp, grind! .]
theorem mono_insert (unused : key ∉ map) :
    map ≤ map.insert key value := by
  constructor <;> grind

@[simp, grind =]
theorem insert_eq_push  (new : key ∉ map) :
    map.insert key value = map.push key value := by
  unfold insert push
  grind

end insert

set_option linter.unusedVariables false in
noncomputable def set (map : ExtMap α β) (key : α) (value : β) (mem : key ∈ map := by grind) : ExtMap α β :=
  { map with map key' _ := if key' = key then value else map[key'] }

section set
variable {key : α} {value : β} (mem : key ∈ map)
attribute [local simp, local grind] set

@[simp, grind =]
theorem size_set :
    (map.set key value mem).size = map.size := by
  grind

@[simp, grind =]
theorem mem_set {key' : α} :
    key' ∈ (map.set key value mem) ↔ key' ∈ map := by
  grind

@[simp]
theorem getElem_set_self :
    (map.set key value mem)[key] = value := by
  grind

@[simp, grind =]
theorem getElem_set {key' : α} (mem' : key' ∈ map.set key value mem) :
    (map.set key value mem)[key'] =
      have h : key' ∈ map := by grind
      if _ : key' = key then value else map[key']'h := by
  unfold set
  grind

end set

noncomputable def modify (map : ExtMap α β) (key : α) (f : β -> β) : ExtMap α β :=
  { map with map key' _ := if key' = key then f map[key'] else map[key'] }

section modify
variable {key : α} (f : β -> β)
attribute [local simp, local grind] modify

@[simp, grind =]
theorem size_modify :
    (map.modify key f).size = map.size := by
  grind

@[simp, grind =]
theorem mem_modify {key' : α} :
    key' ∈ (map.modify key f) ↔ key' ∈ map := by
  grind

@[simp]
theorem getElem_modify_self (mem : key ∈ map) :
    (map.modify key f)[key] = f map[key] := by
  grind

@[simp, grind =]
theorem getElem_modify {key' : α} (mem' : key' ∈ map.modify key f) :
    (map.modify key f)[key'] =
      have h : key' ∈ map := by grind
      if _ : key' = key then f (map[key']'h) else (map[key']'h) := by
  unfold modify
  grind

end modify

noncomputable def erase (map : ExtMap α β) (key : α) : ExtMap α β :=
  .mk
    (valid := fun key' => key ≠ key' ∧ map.valid key')
    (map := fun key' _ => map[key'])
    (size := if key ∈ map then map.size - 1 else map.size)

section erase
variable {key : α}
attribute [local simp, local grind] erase

@[simp, grind =]
theorem size_erase :
    (map.erase key).size = if key ∈ map then map.size - 1 else map.size := by
  grind

@[simp, grind =]
theorem mem_erase {key' : α} :
    key' ∈ map.erase key ↔ key' ≠ key ∧ key' ∈ map := by
  grind

@[simp, grind =]
theorem getElem_erase {key' : α} (mem' : key' ∈ map.erase key) :
    (map.erase key)[key'] =
    have h : key' ∈ map := by grind
    map[key']'h := by
  grind

end erase

set_option linter.unusedVariables false in
noncomputable def move (map : ExtMap α β) (old new : α)
    (mem : old ∈ map := by grind) (notmem : new ∉ map ∨ new = old := by grind) : ExtMap α β :=
  .mk
    (valid := fun key => (map.valid key ∧ key ≠ old) ∨ key = new)
    (map := fun key valid => if _ : key = new then map[old] else map[key])
    (size := map.size)

section move
variable {old new : α} (mem : old ∈ map) (notmem : new ∉ map ∨ new = old)
attribute [local simp, local grind] move

@[simp, grind =]
theorem size_move :
    (map.move old new mem notmem).size = map.size := by
  grind

@[simp, grind =]
theorem mem_move {key : α} :
    key ∈ map.move old new mem notmem ↔ (key ∈ map ∧ key ≠ old) ∨ key = new := by
  grind

@[simp, grind =]
theorem getElem_move {key : α} (mem' : key ∈ map.move old new mem notmem) :
    (map.move old new mem notmem)[key]'mem' =
      if _ : key = new then
        map[old]'mem
      else
        have h : key ∈ map := by grind
        map[key]'h := by
  grind

end move

def mapVal {γ : Type} (map : ExtMap α β) (f : β -> γ) : ExtMap α γ :=
  .mk
    (valid := map.valid)
    (map := fun key valid => f map[key])
    (size := map.size)

section mapVal
variable {γ : Type} {f : β -> γ} {key : α} {value : β}
attribute [local simp, local grind] mapVal

@[simp, grind =]
theorem size_mapVal :
    (map.mapVal f).size = map.size := by
  grind

@[simp, grind =]
theorem mem_mapVal :
    key ∈ (map.mapVal f) ↔ key ∈ map := by
  grind

@[simp, grind =]
theorem getElem_mapVal (mem : key ∈ map.mapVal f) :
    (map.mapVal f)[key] =
      have h : key ∈ map := by grind
      f map[key] := by
  grind

@[simp, grind =]
theorem mapVal_empty :
    (empty : ExtMap α β).mapVal f = (empty : ExtMap α γ) := by
  apply ext'
  <;> grind [empty]

@[simp, grind =]
theorem mapVal_push (new : key ∉ map) :
    (map.push key value).mapVal f = (map.mapVal f).push key (f value) := by
  unfold push
  grind

@[simp, grind =]
theorem mapVal_insert :
    (map.insert key value).mapVal f = (map.mapVal f).insert key (f value) := by
  unfold mapVal insert
  grind

@[simp, grind =]
theorem mapVal_set (mem : key ∈ map) :
    (map.set key value).mapVal f = (map.mapVal f).set key (f value) := by
  grind [set]

@[simp, grind =]
theorem mapVal_erase :
    (map.erase key).mapVal f = (map.mapVal f).erase key := by
  unfold erase
  apply ext' <;> grind

@[simp, grind =]
theorem mapVal_move {old new : α} mem notmem:
    (map.move old new mem notmem).mapVal f = (map.mapVal f).move old new := by
  unfold move
  apply ext' <;> grind

end mapVal

end classical

@[always_inline, expose, specialize map]
def ofHashMap [BEq α] [Hashable α] (map : Std.HashMap α β) : ExtMap α β :=
  .mk
    (valid := (· ∈ map))
    (map := fun key valid => map[key])
    (size := map.size)

section ofHashMap
variable [BEq α] [Hashable α] {map : Std.HashMap α β} {key : α}

@[simp, grind =]
theorem mem_ofHashMap :
    key ∈ ofHashMap map ↔ key ∈ map := by
  rfl

@[simp, grind =]
theorem getElem_ofHashMap (mem : key ∈ ofHashMap map) :
    (ofHashMap map)[key]'mem = map[key] := by
  rfl

@[simp, grind =]
theorem size_ofHashMap :
    (ofHashMap map).size = map.size := by
  rfl

@[always_inline]
instance : Decidable (key ∈ ofHashMap map) := by
  rw [mem_ofHashMap]
  infer_instance

@[simp, grind =]
theorem ofHashMap_emptyWithCapacity {n : Nat} :
    ofHashMap (.emptyWithCapacity n : Std.HashMap α β) = .empty := by
  unfold ofHashMap empty
  apply ext' <;> simp <;> grind

@[simp, grind =]
theorem ofHashMap_insert {val : β} [LawfulBEq α] :
    ofHashMap (map.insert key val) = (ofHashMap map).insert key val := by
  unfold ofHashMap insert
  apply ext' <;> simp <;> grind

end ofHashMap

attribute [simp, grind =] valid_iff map_eq

end ExtMap
end Valaig.Data.Abstract
