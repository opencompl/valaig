module

public import Valaig.Data.Map.Basic
import Valaig.ForLean.Function
import Valaig.ForLean.Prelude

public section
namespace Valaig.Data.Map

/--
  Ext is an extensional view of HashMap style datastructures with a validity predicate,
  map for valid keys and size. It is useful for proofs as to abstract away from the concrete
  details of a datastructure to an extensional view with well behaved equality.
-/
@[ext, local grind ext]
structure Ext (α β : Type _) where
  mem (key : α) : Prop
  map (key : α) (h : mem key) : β
  size : Nat

namespace Ext
variable {α β : Type _}

instance : Map α β (Ext α β) where
  mem := mem
  map := map
  size := size

@[local simp, local grind =]
theorem mem_eq_mem {k : α} {map : Ext α β} :
    k ∈ map ↔ map.mem k := by
  rfl

@[local simp, local grind =]
theorem map_eq_map {map : Ext α β} {k : α} h :
    map[k]'h = map.map k h := by
  rfl

@[simp, grind =, local grind =_]
theorem size_eq_size {map : Ext α β} :
    map.size = Data.Map.size map := by
  rfl

@[simp, grind =]
theorem mem_mk {mem map size} {k : α} :
    k ∈ (Ext.mk mem map size : Ext α β) ↔ mem k := by
  rfl

@[simp, grind =]
theorem getElem_mk {mem map size} {k : α} h :
    (Ext.mk mem map size : Ext α β)[k]'h = map k h := by
  rfl

@[simp, grind =]
theorem size_mk {mem map size} :
    Data.Map.size (Ext.mk mem map size : Ext α β) = size := by
  rfl

@[always_inline]
instance {map : Ext α β} [DecidablePred map.mem] : DecidablePred (Map.mem map) := by
  infer_instance

@[ext (iff := false), grind ext]
theorem ext' (a b : Ext α β)
      (mem : ∀ (k : α), k ∈ a ↔ k ∈ b)
      (map : ∀ (k : α) h, a[k]'h = b[k])
      (size : a.size = b.size) :
    a = b := by
  cases a
  cases b
  simp_all only [mem_eq_mem, mk.injEq, and_true]
  simp only [mem_eq_mem] at mem
  constructor
  · grind
  · apply hfunext
    · grind
    · intros
      apply hfunext
      <;> grind

section ofMap
variable {σ : Type _} [Map α β σ] {map : σ}

@[inline, expose]
def ofMap (map : σ) : Ext α β where
  mem k := k ∈ map
  map k h := map[k]
  size := Map.size map

@[always_inline]
instance {map : σ} [DecidableMem σ] : DecidablePred (ofMap map).mem := by
  simp only [ofMap]
  infer_instance

@[simp, grind =]
theorem mem_ofMap {k : α} :
    k ∈ ofMap map ↔ k ∈ map := by
  rfl

@[simp, grind =]
theorem getElem_ofMap {k : α} h :
    (ofMap map)[k]'h = map[k] := by
  rfl

@[simp, grind =]
theorem size_ofMap :
    Map.size (ofMap map) = Map.size map := by
  rfl

end ofMap

section mapVal
variable {γ : Type _} {f : β -> γ}  {map : Ext α β}

@[inline, expose]
def mapVal (map : Ext α β) (f : β -> γ) : Ext α γ where
  mem := map.mem
  map key valid := f map[key]
  size := map.size

@[simp, grind =]
theorem mem_mapVal {k : α} :
    k ∈ map.mapVal f ↔ k ∈ map := by
  rfl

@[simp, grind =]
theorem getElem_mapVal {k : α} h :
    (map.mapVal f)[k]'h = f map[k] := by
  rfl

@[simp, grind =]
theorem size_mapVal :
    Map.size (map.mapVal f) = map.size := by
  rfl

@[always_inline]
instance [DecidablePred map.mem] : DecidablePred (map.mapVal f).mem := by
  simp only [mapVal]
  infer_instance

end mapVal

open Classical
noncomputable section
variable {map : Ext α β} {k : α} {v : β}

@[local simp, local grind]
def empty : Ext α β where
  mem _ := False
  map := by grind
  size := 0

instance : Empty (Ext α β) where
  empty _ := empty

@[simp, grind norm]
theorem empty_eq :
    (empty : Ext α β) = Map.empty := by
  rfl

@[local simp, local grind]
def insert (map : Ext α β) (key : α) (val : β) : Ext α β where
  mem k := k ∈ map ∨ k = key
  map k h := if _ : k = key then val else map[k]
  size := if _ : key ∈ map then map.size else map.size + 1

instance : Insert (Ext α β) where
  insert := insert

@[simp, grind norm]
theorem insert_eq :
    map.insert k v = Map.insert map k v := by
  rfl

@[local simp, local grind]
def push (map : Ext α β) (key : α) (val : β) (_ : key ∉ map := by grind) : Ext α β where
  mem k := k ∈ map ∨ k = key
  map k h := if _ : k = key then val else map[k]
  size := map.size + 1

section push
variable {key : α} {val : β}

@[simp, grind =]
theorem mem_push k h :
    k ∈ (map.push key val h) ↔ k ∈ map ∨ k = key := by
  rfl

@[simp, grind =]
theorem getElem_push (k : α) h mem :
    (map.push key val h)[k]'mem = if _ : k = key then val else map[k] := by
  rfl

@[simp, grind =]
theorem size_push h :
    Map.size (map.push key val h) = map.size + 1 := by
  rfl

@[simp, grind! .]
theorem mono_push h :
    map ≤ (map.push key val h) := by
  constructor <;> grind

end push

set_option linter.unusedVariables false in
def move (map : Ext α β) (old new : α)
    (mem : old ∈ map := by grind) (notmem : new ∉ map ∨ new = old := by grind) : Ext α β where
  mem key := (key ∈ map ∧ key ≠ old) ∨ key = new
  map key valid := if _ : key = new then map[old] else map[key]
  size := map.size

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

@[local simp, local grind]
def set (map : Ext α β) (key : α) (val : β) (_ : key ∈ map := by grind) : Ext α β where
  mem := map.mem
  map k h := if _ : k = key then val else map[k]
  size := map.size

instance : Set (Ext α β) where
  set map k v h := set map k v h

@[simp, grind norm]
theorem set_eq h :
    map.set k v h = Map.set map k v := by
  rfl

@[local simp, local grind]
def erase (map : Ext α β) (key : α) : Ext α β where
  mem k := k ∈ map ∧ k ≠ key
  map k h := map[k]
  size := if key ∈ map then map.size - 1 else map.size

instance : Erase (Ext α β) where
  erase := erase

@[simp, grind norm]
theorem erase_eq :
    map.erase k = Map.erase map k := by
  rfl

end
end Valaig.Data.Map.Ext
