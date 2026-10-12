module

public import Valaig.Data.Mapping

public section
namespace Valaig.Data

class Niche (α : Type _) (β : outParam (Type _)) extends Injection α β where
  niche : β
  unreachable : ∀ a, map a ≠ niche := by grind

namespace Niche
variable {α β : Type _}
attribute [simp, grind .] Niche.unreachable

instance {n : Nat} : Niche (Fin n) Nat where
  niche := n
  unreachable := by simp [Injection.map]; grind

instance : Niche α (Option α) where
  niche := none
  unreachable := by simp

end Niche

@[ext, local grind ext]
structure NicheOption (α β : Type _) [map : Niche α β] where
  ofRaw ::
    raw : β
    h : raw = map.niche ∨ ∃ a, map.map a = raw := by grind

namespace NicheOption
variable {α β : Type _} [map : Niche α β]
attribute [local grind .] NicheOption.h

@[always_inline]
instance [DecidableEq β] : DecidableEq (NicheOption α β) :=
  fun a b => by
    rw [NicheOption.ext_iff]
    exact decEq a.raw b.raw

@[always_inline]
def none : NicheOption α β :=
  .ofRaw map.niche

@[simp, grind =]
theorem raw_none :
    (none : NicheOption α β).raw = map.niche := by
  rfl

@[always_inline]
def some (val : α) : NicheOption α β :=
  .ofRaw (map.map val)

@[simp, grind =]
theorem raw_some {val : α} :
    (some val).raw = map.map val := by
  rfl

@[grind inj]
theorem some_inj :
    Function.Injective (some (map := map)) := by
  grind [map.inj]

variable [DecidableEq β]

@[always_inline]
def isSome (val : NicheOption α β) : Bool :=
  val ≠ none

@[always_inline]
def get (val : NicheOption α β) (h : val.isSome := by grind) : α :=
  map.inv val.raw (by grind [isSome])

@[inline]
def unpack (val : NicheOption α β) : Option α :=
  if h : val.isSome then
    .some val.get
  else
    .none

@[simp]
theorem ext_iff_unpack {a b : NicheOption α β} :
    a = b ↔ a.unpack = b.unpack := by
  grind [isSome, unpack, get]

@[ext, grind ext]
theorem ext_of_unpack {a b : NicheOption α β} (h : a.unpack = b.unpack) :
    a = b :=
  ext_iff_unpack.mpr h

@[grind inj]
theorem unpack_inj :
    Function.Injective (unpack (map := map)) := by
  simp [Function.Injective]

@[simp, grind =]
theorem unpack_none :
    (none : NicheOption α β).unpack = .none := by
  simp [unpack, isSome]

@[simp, grind =]
theorem unpack_some {val : α} :
    (some val).unpack = .some val := by
  simp [unpack, some, get, isSome, none, -ext_iff_unpack]

@[simp, grind =]
theorem isSome_eq {val : NicheOption α β} :
    val.isSome = val.unpack.isSome := by
  grind [unpack]

@[simp, grind =]
theorem get_eq {val : NicheOption α β} (h : val.isSome = true) :
    val.get h = val.unpack.get (by grind) := by
  simp [unpack, -isSome_eq]

@[inline]
def pack : Option α -> NicheOption α β
| .none => none
| .some v => some v

@[simp, grind =]
theorem unpack_pack {val : Option α} :
    (pack val).unpack = val := by
  cases val
  <;> grind [unpack, pack]

@[always_inline]
instance : Coe α (NicheOption α β) where
  coe := some

@[always_inline]
instance {var : α} : CoeDep (NicheOption α β) (some var) α where
  coe := var

@[always_inline]
instance : Coe (Option α) (NicheOption α β) where
  coe := pack

@[always_inline]
instance : Coe (NicheOption α β) (Option α) where
  coe := unpack

end NicheOption

end Valaig.Data
