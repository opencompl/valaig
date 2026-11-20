module

public import Valaig.Data.Abstract.ExtMap
public import Std.Data.HashMap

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

@[always_inline, simp, grind unfold]
abbrev ext [e : Ext γ] : γ -> Abstract.ExtMap α β :=
  e.ext

@[always_inline, simp, grind unfold]
abbrev size [Ext γ] (s : γ) : Nat :=
  (ext s).size

instance [e : Ext γ] {val : γ} : CoeDep γ val (Abstract.ExtMap α β) where
  coe := e.ext val

@[simp]
abbrev DecidableExt (γ : Type _) [Map α β γ] [Ext γ] :=
  DecidableRel fun (m : γ) k => k ∈ ext m

/--
  A generalization of EmptyCollection that allows for a size hint.
-/
class Empty (γ : Type _) where
  empty (size : Nat := 1) : γ

@[always_inline, simp, grind unfold]
abbrev empty [e : Empty γ] (size : Nat := 1) : γ :=
  e.empty size

@[always_inline]
instance (priority := low) {γ : Type _} [EmptyCollection γ] : Empty γ where
  empty _ := EmptyCollection.emptyCollection

class LawfulEmpty {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [Empty γ] where
  ext_empty : ∀ n, ext (empty n : γ) = .empty := by grind

attribute [simp, grind =] LawfulEmpty.ext_empty

class LawfulGetElem {α β : outParam (Type _)} (γ : (Type _)) {valid : outParam (γ -> α -> Prop)}
    [Map α β γ] [Ext γ] [GetElem γ α β valid] where
  getElem_ext : ∀ (a : α) (s : γ) h, ∃ h', s[a]'h = (ext s)[a]'h' := by grind
  valid_iff_ext : ∀ a s, valid s a ↔ a ∈ ext s := by grind

@[grind =_]
theorem LawfulGetElem.valid_iff {valid} [Ext γ] [GetElem γ α β valid] [LawfulGetElem γ] s a :
    valid s a ↔ a ∈ Ext.ext s := by
  grind [LawfulGetElem.valid_iff_ext]

@[simp, grind =]
theorem LawfulGetElem.getElem_eq {valid} [Ext γ] [GetElem γ α β valid] [LawfulGetElem γ] (s : γ) (a : α) h :
    s[a]'h = (ext s)[a] := by
  grind [LawfulGetElem.getElem_ext]

/--
  The map supports an insert operation that does not change any other keys.
-/
class Insert {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  insert : γ -> α -> β -> γ

@[always_inline, simp, grind unfold]
abbrev insert [i : Insert γ] (map : γ) (key : α) (val : β) : γ :=
  i.insert map key val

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

@[always_inline, simp, grind unfold]
abbrev insertD [i : InsertD γ] (map : γ) (key : α) (val default : β) : γ :=
  i.insertD map key val default

open Classical in
class LawfulInsertD {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [InsertD γ] where
  size_insertD :
    ∀ (s : γ) a b d, size (InsertD.insertD s a b d) ≥ size s := by grind
  valid_insertD :
    ∀ (s : γ) a b d a',
      (Ext.ext s).valid a' → (Ext.ext (InsertD.insertD s a b d)).valid a' := by grind
  valid_insertD_self :
    ∀ (s : γ) a b d, (Ext.ext (InsertD.insertD s a b d)).valid a := by grind
  getElem_insertD :
    ∀ (s : γ) a b d (a' : α) h,
      (Ext.ext (InsertD.insertD s a b d))[a']'h =
        if a = a' then b else (Ext.ext s)[a']?.getD d := by grind

@[always_inline]
instance (priority := low) [Insert γ] : InsertD γ where
  insertD s a b _ := Insert.insert s a b

@[simp, grind =]
theorem insertInsertDOfInsert_eq [Insert γ] {s : γ} {a : α} {b d : β} :
    InsertD.insertD s a b d = Insert.insert s a b := by
  rfl

instance [Insert γ] [Ext γ] [LawfulInsert γ] : LawfulInsertD γ where
  getElem_insertD := by
    classical
    grind

/--
  Returns a list of the keys valid in the datastructure, useful mainly for reasoning about
  how valid keys relates to size.
-/
class Keys {α β : outParam (Type _)} (γ : Type _) [Map α β γ] where
  keys : γ -> List α

class LawfulKeys {α β : outParam (Type _)} (γ : Type _) [Map α β γ] [Ext γ] [Keys γ] where
  length_keys (s : γ) : (Keys.keys s).length = size s := by grind
  mem_keys (s : γ) k : k ∈ (Keys.keys s) ↔ k ∈ ext s := by grind
  nodup_keys (s : γ) : (Keys.keys s).Nodup := by grind

attribute [simp, grind =] LawfulKeys.mem_keys LawfulKeys.length_keys
attribute [simp, grind .] LawfulKeys.nodup_keys

@[always_inline, simp, grind unfold]
abbrev keys [k : Keys γ] (map : γ) : List α :=
  k.keys map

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
