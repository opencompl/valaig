module

public import Valaig.Data.Map.Basic
public import Std.Data.HashMap

public section
namespace Valaig.Data.Map.HashMap
variable {α β : Type _} [BEq α] [Hashable α] {map : Std.HashMap α β} {k : α} {v : β}

instance : Map α β (Std.HashMap α β) where
  mem := Membership.mem
  map := getElem
  size := Std.HashMap.size

@[simp, grind norm]
theorem mem_iff :
    (instMem (σ := Std.HashMap α β)).mem = Membership.mem := by
  rfl

@[simp, grind norm]
theorem map_eq :
    (instGetElem (σ := Std.HashMap α β)).getElem = getElem := by
  rfl

@[simp, grind norm]
theorem size_eq :
    size (σ := Std.HashMap α β) = Std.HashMap.size := by
  rfl

instance : DecidableMem (Std.HashMap α β) := by
  simp only [DecidableMem, Map.mem]
  infer_instance

instance [LawfulBEq α] [LawfulHashable α] : Keys (Std.HashMap α β) where
  keys := Std.HashMap.keys
  nodup_keys := by simp [Std.HashMap.nodup_keys]

instance : Empty (Std.HashMap α β) where
  empty n := .emptyWithCapacity n

instance [LawfulBEq α] [LawfulHashable α] : Insert (Std.HashMap α β) where
  insert := Std.HashMap.insert

instance [LawfulBEq α] [LawfulHashable α] : Erase (Std.HashMap α β) where
  erase := Std.HashMap.erase

end Valaig.Data.Map.HashMap
