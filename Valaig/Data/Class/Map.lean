module

public import Valaig.Data.Abstract.ExtMap
public import Std.Data.HashMap
import Valaig.ForLean.List

public section
namespace Valaig.Data.Class

/--
  A generic type class to declare that γ can act as some form of map between values of α and β,
  such as a hashmap or array. Individual operations on this map are declared separately.
-/
class Map (α β : outParam (Type _)) (γ : Type _)

namespace Map
variable {α β γ : Type _} [Map α β γ]

/--
  An extensional view of the map that allow it to be defined and reasoned about generically.
-/
class Ext {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  ext : γ -> Abstract.ExtMap α β

instance [e : Ext γ] {val : γ} : CoeDep γ val (Abstract.ExtMap α β) where
  coe := e.ext val

@[simp]
abbrev DecidableExt (γ : Type _) [Map α β γ] [Ext γ] :=
  DecidableRel fun (m : γ) k => k ∈ Ext.ext m

@[always_inline, simp, grind unfold]
abbrev Ext.size [Ext γ] (s : γ) : Nat :=
  (ext s).size

export Ext (ext size)

/--
  A generalization of EmptyCollection that allows for a size hint.
-/
class Empty (γ : Type _) where
  empty (size : Nat := 1) : γ

export Empty (empty)

@[always_inline]
instance (priority := low) [EmptyCollection γ] : Empty γ where
  empty _ := EmptyCollection.emptyCollection

@[always_inline]
instance (priority := low) [Empty γ] : Inhabited γ where
  default := empty

class LawfulEmpty {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [Empty γ] where
  ext_empty : ∀ n, ext (empty n : γ) = .empty := by grind

attribute [simp, grind =] LawfulEmpty.ext_empty

class LawfulGetElem {α β : outParam (Type _)} (γ : (Type _)) {valid : outParam (γ -> α -> Prop)}
    [Map α β γ] [Ext γ] [GetElem γ α β valid] where
  mem_ext : ∀ a s, a ∈ ext s ↔ valid s a := by grind
  getElem_ext : ∀ (a : α) (s : γ) h, s[a]'h = (ext s)[a] := by grind

attribute [simp, grind =] LawfulGetElem.getElem_ext
attribute [grind =] LawfulGetElem.mem_ext

/--
  The map supports an insert operation that does not change any other keys.
-/
class Insert {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  insert : γ -> α -> β -> γ

export Insert (insert)

class LawfulInsert {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [Insert γ] where
  ext_insert : ∀ (s : γ) a b, ext (insert s a b) = (ext s).insert a b := by grind

attribute [simp, grind =] LawfulInsert.ext_insert

/--
  The map supports an insert operation that may require adding some other unused keys, which
  are all set to a default value. This is the case for insert on flat arrays, where growing the
  array requires a default value.
-/
class InsertD {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  insertD : γ -> α -> (val : β) -> (default : β) -> γ

export InsertD (insertD)

open Classical in
class LawfulInsertD {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [InsertD γ] where
  size_insertD (s : γ) k v d : size (insertD s k v d) ≥ size s := by grind
  valid_insertD (s : γ) k v d k' : k' ∈ ext s → k' ∈ ext (insertD s k v d) := by grind
  valid_insertD_self (s : γ) k v d : k ∈ ext (insertD s k v d) := by grind
  getElem_insertD (s : γ) k v d (k' : α) h :
      (ext (insertD s k v d))[k']'h =
        if h : k' ∈ (ext s).insert k v then
          ((ext s).insert k v)[k']'h
        else
          d := by grind

grind_pattern LawfulInsertD.size_insertD => size (InsertD.insertD s k v d)
attribute [simp, grind .] LawfulInsertD.valid_insertD LawfulInsertD.valid_insertD_self
attribute [simp, grind =] LawfulInsertD.getElem_insertD

@[always_inline]
instance (priority := low) [Insert γ] : InsertD γ where
  insertD s a b _ := insert s a b

@[simp, grind =]
theorem insertInsertDOfInsert_eq [Insert γ] {s : γ} {a : α} {b d : β} :
    insertD s a b d = insert s a b := by
  rfl

instance [Insert γ] [Ext γ] [LawfulInsert γ] : LawfulInsertD γ where

/--
  Adds a new element to the datastructure at an arbitrary key.
-/
class Push {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  nextKey : γ -> α
  push : γ -> β -> γ

export Push (push)

class LawfulPush {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [Push γ] where
  not_mem_nextKey (s : γ) : Push.nextKey s ∉ ext s := by grind
  ext_push (s : γ) v : ext (push s v) = (ext s).push (Push.nextKey s) v := by grind

attribute [simp, grind .] LawfulPush.not_mem_nextKey
attribute [simp, grind =] LawfulPush.ext_push

/--
  Returns a list of the keys valid in the datastructure, useful mainly for reasoning about
  how valid keys relates to size.
-/
class Keys {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  keys : γ -> List α

export Keys (keys)

class LawfulKeys {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [Keys γ] where
  length_keys (s : γ) : (Keys.keys s).length = size s := by grind
  mem_keys (s : γ) k : k ∈ (Keys.keys s) ↔ k ∈ ext s := by grind
  nodup_keys (s : γ) : (Keys.keys s).Nodup := by grind

attribute [simp, grind =] LawfulKeys.mem_keys LawfulKeys.length_keys
attribute [simp, grind .] LawfulKeys.nodup_keys

section keys
variable [Keys γ] [Ext γ] [lk : LawfulKeys γ] {map : γ}

@[simp, grind =]
theorem keys_empty [e : Empty γ] [LawfulEmpty γ] {n : Nat} :
    keys (e.empty n) = [] := by
  simp [List.eq_nil_iff_length_eq_zero]

variable [DecidableEq α]

theorem keys_insert [Insert γ] [LawfulInsert γ] {key : α} {val : β} :
    (keys (insert map key val)).Perm <|
      if key ∈ keys map then
        keys map
      else
        key :: (keys map) := by
  rw [List.perm_ext_iff_of_nodup]
  <;> grind

variable [DecidableEq β] [DecidableExt γ]

theorem filter_keys_insertD [InsertD γ] [LawfulInsertD γ] {key : α} {val default : β} :
    ((keys (insertD map key val default)).filter
          (∃ h, (ext (insertD map key val default))[·]'h ≠ default)).Perm <|
      if key ∈ keys map then
        (keys map).filter
          (∃ h, (ext (insertD map key val default))[·]'h ≠ default)
      else
        (key :: keys map).filter
          (∃ h, (ext (insertD map key val default))[·]'h ≠ default) := by
  rw [List.perm_ext_iff_of_nodup]
  <;> grind

theorem countP_keys_insertD [InsertD γ] [LawfulInsertD γ] (map : γ) (key : α) (val default : β) :
    (keys (insertD map key val default)).countP
        (∃ h, (ext (insertD map key val default))[·]'h ≠ default) =
      if key ∈ keys map then
        (keys map).countP
          (∃ h, (ext (insertD map key val default))[·]'h ≠ default)
      else
        (key :: keys map).countP
          (∃ h, (ext (insertD map key val default))[·]'h ≠ default) := by
    simp only [List.countP_eq_length_filter]
    split
    <;> apply List.Perm.length_eq
    <;> grind [filter_keys_insertD]

theorem countP_keys_insertD' [InsertD γ] [LawfulInsertD γ] (map : γ) (key : α) (val default : β)
      (hval : val ≠ default) :
    (keys (insertD map key val default)).countP
        (∃ h, (ext (insertD map key val default))[·]'h ≠ default) =
      if h : key ∈ keys map then
        if (ext map)[key] ≠ default then
          (keys map).countP (∃ h, (ext map)[·]'h ≠ default)
        else
          (keys map).countP (∃ h, (ext map)[·]'h ≠ default) + 1
      else
        (keys map).countP (∃ h, (ext map)[·]'h ≠ default) + 1 := by
    split
    next h =>
      simp only [countP_keys_insertD, h, ↓reduceIte]
      split
      · apply List.countP_congr; grind
      next hopt =>
        have := List.filter_append_perm (· ≠ key) (Keys.keys map)
        simp only [←@List.Perm.countP_eq (s := this), List.countP_append, Nat.add_assoc]
        congr 1
        · apply List.countP_congr
          simp only [LawfulInsertD.getElem_insertD]
          grind
        · simp only [List.countP_eq_length_filter, decide_not, Bool.not_not, List.filter_eq]
          simp only [List.Nodup.count (lk.nodup_keys map), h, ↓reduceIte, List.replicate_one]
          simp only [List.filter_cons, List.filter_nil]
          simp [hval, hopt]
    next h =>
      simp only [countP_keys_insertD, h, ↓reduceIte]
      rw [List.countP_cons_of_pos (by simp [hval]), Nat.add_right_cancel_iff]
      apply List.countP_congr
      grind

end keys

class Cache (α β : outParam (Type _)) (γ : Type _) (valid : outParam (γ -> α -> Prop)) extends
  Map α β γ, Empty γ, GetElem? γ α β valid, Insert γ

instance {valid : γ -> α -> Prop}
  [Map α β γ] [Empty γ] [GetElem? γ α β valid] [Insert γ] : Cache α β γ valid where

class LawfulCache (α β : outParam (Type _)) (γ : Type _) (valid : outParam (γ -> α -> Prop))
    [Cache α β γ valid] extends
  Ext γ, LawfulEmpty γ, LawfulGetElem γ, toRootLawfulGetElem : _root_.LawfulGetElem γ α β valid, LawfulInsert γ

namespace HashMap
variable {α β : Type _} [BEq α] [Hashable α]

instance : Map α β (Std.HashMap α β) where

instance : Insert (Std.HashMap α β) where
  insert := Std.HashMap.insert

@[simp, grind =]
theorem insert_eq (s : Std.HashMap α β) (k : α) (v : β) :
    insert s k v = Std.HashMap.insert s k v := by
  rfl

instance : Empty (Std.HashMap α β) where
  empty n := .emptyWithCapacity n

@[simp, grind =]
theorem empty_eq (n : Nat) :
    (empty n : Std.HashMap α β) = .emptyWithCapacity n := by
  rfl

instance : Ext (Std.HashMap α β) where
  ext := .ofHashMap

@[simp, grind =]
theorem ext_eq (s : Std.HashMap α β) :
    ext s = .ofHashMap s := by
  rfl

@[always_inline]
instance : DecidableExt (Std.HashMap α β) := by
  simp only [DecidableExt, ext_eq]
  infer_instance

instance : Keys (Std.HashMap α β) where
  keys s := s.keys

@[simp, grind =]
theorem keys_eq (s : Std.HashMap α β) :
    keys s = s.keys := by
  rfl

instance [LawfulBEq α] : LawfulKeys (Std.HashMap α β) where
  nodup_keys := by simp [Std.HashMap.nodup_keys]

instance [LawfulBEq α] : LawfulCache α β (Std.HashMap α β) Membership.mem where

end HashMap

end Valaig.Data.Class.Map
