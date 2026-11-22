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
structure Option {β : Type _} (α : Type _) [niche : Niche α β] where
  ofRaw ::
    raw : β
    h : raw = niche.niche ∨ raw ∈ niche.domain := by grind

namespace Option
variable {α β γ δ : Type _} [niche : Niche α β] [Niche γ δ]
attribute [local grind .] Option.h

@[always_inline]
instance [DecidableEq β] : DecidableEq (Option α) :=
  fun a b => by
    rw [Option.ext_iff]
    exact decEq a.raw b.raw

@[always_inline]
def none : Option α :=
  .ofRaw niche.niche

@[simp, grind =]
theorem raw_none :
    (none : Option α).raw = niche.niche := by
  rfl

instance : Inhabited (Option α) where
  default := .none

@[always_inline]
def some (val : α) : Option α :=
  .ofRaw (niche.map val)

@[simp, grind =]
theorem raw_some {val : α} :
    (some val).raw = niche.map val := by
  rfl

@[grind inj]
theorem some_inj :
    Function.Injective (some (niche := niche)) := by
  grind

variable [DecidableEq β]

@[always_inline]
def isSome (val : Option α) : Bool :=
  val ≠ none

theorem isSome_eq_ne_none {val : Option α} :
    val.isSome = decide (val ≠ none) := by
  rfl

@[always_inline]
def get (val : Option α) (h : val.isSome := by grind) : α :=
  niche.inv val.raw (by grind [isSome])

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
    Function.Injective (unpack (niche := niche)) := by
  simp

@[simp, grind =]
theorem unpack_none :
    (none : Option α).unpack = .none := by
  simp [unpack, isSome]

@[simp, grind =]
theorem unpack_some {val : α} :
    (some val).unpack = .some val := by
  grind [unpack, some, isSome, get, none, niche.unreachable]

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
instance : Coe (_root_.Option α) (Option α) where
  coe := pack

@[always_inline]
instance {a : α} : CoeDep (_root_.Option α) (.some a) (Option α) where
  coe := .some a

@[always_inline]
instance {β : Type} : CoeDep (_root_.Option β) .none (Option α) where
  coe := .none

@[always_inline]
instance : Coe (Option α) (_root_.Option α) where
  coe := unpack

instance : Bijection (Option α) (_root_.Option α) where
  map := unpack
  inv := pack
  left_inv := by simp

@[always_inline]
instance : InjectionC (Option α) β where
  map := raw
  inv b h := ⟨b, by grind⟩

instance [Repr α] : Repr (Option α) where
  reprPrec x n := reprPrec x.unpack n

@[always_inline]
instance [Hashable β] : Hashable (Option α) where
  hash o := hash o.raw

instance [Hashable β] [LawfulHashable β] : LawfulHashable (Option α) where
  hash_eq := by grind

end Option

end Valaig.Data.Niche
