module

public import Valaig.Data.Class.Niche

public section
namespace Valaig.Data.Niche
open Class

/--
   A niche optimized Option uses the equivalent of Rust's niche optimizations to store the
   `none` case of an Option within unused encoding space, defined by the `Niche` instance.
-/
@[ext, local grind ext]
structure Option {β : Type _} (α : Type _) [map : Niche α β] where
  ofRaw ::
    raw : β
    h : raw = map.niche ∨ ∃ a, map.map a = raw := by grind

namespace Option
variable {α β : Type _} [map : Niche α β]
attribute [local grind .] Option.h

@[always_inline]
instance [DecidableEq β] : DecidableEq (Option α) :=
  fun a b => by
    rw [Option.ext_iff]
    exact decEq a.raw b.raw

@[always_inline]
def none : Option α :=
  .ofRaw map.niche

@[simp, grind =]
theorem raw_none :
    (none : Option α).raw = map.niche := by
  rfl

@[always_inline]
def some (val : α) : Option α :=
  .ofRaw (map.map val)

@[simp, grind =]
theorem raw_some {val : α} :
    (some val).raw = map.map val := by
  rfl

@[grind inj]
theorem some_inj :
    Function.Injective (some (map := map)) := by
  grind

variable [DecidableEq β]

@[always_inline]
def isSome (val : Option α) : Bool :=
  val ≠ none

@[always_inline]
def get (val : Option α) (h : val.isSome := by grind) : α :=
  map.inv val.raw (by grind [isSome])

@[inline]
def unpack (val : Option α) : _root_.Option α :=
  if h : val.isSome then
    .some val.get
  else
    .none

@[simp]
theorem ext_iff_unpack {a b : Option α} :
    a = b ↔ a.unpack = b.unpack := by
  grind [isSome, unpack, get]

@[ext, grind ext]
theorem ext_of_unpack {a b : Option α} (h : a.unpack = b.unpack) :
    a = b :=
  ext_iff_unpack.mpr h

@[grind inj]
theorem unpack_inj :
    Function.Injective (unpack (map := map)) := by
  simp

@[simp, grind =]
theorem unpack_none :
    (none : Option α).unpack = .none := by
  simp [unpack, isSome]

@[simp, grind =]
theorem unpack_some {val : α} :
    (some val).unpack = .some val := by
  simp [unpack, some, get, isSome, none, -ext_iff_unpack]

@[simp, grind =]
theorem isSome_eq {val : Option α} :
    val.isSome = val.unpack.isSome := by
  grind [unpack]

@[simp, grind =]
theorem get_eq {val : Option α} (h : val.isSome = true) :
    val.get h = val.unpack.get (by grind) := by
  simp [unpack, -isSome_eq]

@[inline]
def pack : _root_.Option α -> Option α
| .none => none
| .some v => some v

@[simp, grind =]
theorem unpack_pack {val : _root_.Option α} :
    (pack val).unpack = val := by
  cases val
  <;> grind [unpack, pack]

@[always_inline]
instance : Coe α (Option α) where
  coe := some

@[always_inline]
instance {var : α} : CoeDep (Option α) (some var) α where
  coe := var

@[always_inline]
instance : Coe (_root_.Option α) (Option α) where
  coe := pack

@[always_inline]
instance : Coe (Option α) (_root_.Option α) where
  coe := unpack

instance : Bijection (Option α) (_root_.Option α) where
  map := unpack
  inv := pack
  left_inv := by simp

@[always_inline]
instance [Hashable β] : Hashable (Option α) where
  hash o := hash o.raw

instance [Hashable β] [LawfulHashable β] : LawfulHashable (Option α) where
  hash_eq := by grind

end Option

end Valaig.Data.Niche
