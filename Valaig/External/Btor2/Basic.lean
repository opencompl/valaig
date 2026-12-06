module

public import Std.Data.ExtHashMap
public meta import Valaig.Meta.FlatInd
public import Valaig.Data.Niche.Option
public import Valaig.Data.ArrayMap
public import Valaig.Data.Class.DecidableExists

public section
namespace Valaig.Btor2

structure BVSort where
  width : Nat
deriving DecidableEq, Hashable, Repr

instance : Add BVSort where
  add := (⟨·.width + ·.width⟩)

mutual

structure ArraySort where
  idx : BVSort
  elem : «Sort»
deriving DecidableEq, Hashable, Repr

inductive «Sort» : Type where
| bv : BVSort -> «Sort»
| arr : ArraySort -> «Sort»
deriving Hashable, Repr

end

@[inline]
instance : DecidableEq «Sort»
| .bv a, .bv b
| .arr a, .arr b => decidable_of_bool (a = b) (by grind)
| .bv _, .arr _
| .arr _, .bv _ => isFalse (by grind)

instance {n : Nat} : OfNat BVSort n where
  ofNat := .mk n

instance : Coe Nat BVSort where
  coe := .mk

instance : Coe BVSort «Sort» where
  coe := .bv

instance : Coe ArraySort «Sort» where
  coe := .arr

abbrev BVSort.Value (bv : BVSort) : Type :=
  BitVec bv.width

abbrev «Sort».Value : «Sort» -> Type
| .bv w => w.Value
| .arr ⟨idx, elem⟩ => Std.ExtHashMap idx.Value (Value elem)

abbrev ArraySort.Value (arr : ArraySort) : Type :=
  «Sort».Value arr

instance : ToString «Sort» where
  toString := go
where
  go : «Sort» -> String
  | .bv n => s!"bv {n.width}"
  | .arr { idx, elem } => s!"array ({go idx}) -> ({go elem})"

structure Idx where
  ofIdx ::
    idx : Nat
deriving DecidableEq, Hashable, Repr, Ord

namespace Idx

instance : LT Idx where lt := (·.idx < ·.idx)
instance : DecidableLT Idx := fun a b =>
  decidable_of_bool (a.idx < b.idx) (by simp +instances [instLT])

theorem lt_idx (a b : Idx) :
    a < b ↔ a.idx < b.idx := by
  simp +instances [instLT]

grind_pattern lt_idx => a.idx, b.idx, a < b

@[always_inline]
instance instBij : Data.Class.BijectionC Idx Nat where
  map := idx
  inv := ofIdx

end Idx

@[ext, grind ext]
structure NamedIdx where
  idx : Idx
  name : String
deriving DecidableEq, Hashable, Repr

inductive ConstTag : Type where
| constd
| consth
| const
deriving DecidableEq, Hashable, Repr

@[flatten Valaig.Btor2.Op Idx]
inductive Raw.Op : (sort : «Sort») -> Type where
-- Unary predicates
| redand  {n : BVSort} (x : Op n) : Op (.bv 1)
| redor   {n : BVSort} (x : Op n) : Op (.bv 1)
| redxor  {n : BVSort} (x : Op n) : Op (.bv 1)

-- Binary predicates
| iff     (x y : Op (.bv 1)) : Op (.bv 1)
| implies (x y : Op (.bv 1)) : Op (.bv 1)
| eq      {s : «Sort»} (x y : Op s) : Op (.bv 1)
| neq     {s : «Sort»} (x y : Op s) : Op (.bv 1)

| ugt     {n : BVSort} (x y : Op n) : Op (.bv 1)
| sgt     {n : BVSort} (x y : Op n) : Op (.bv 1)
| ugte    {n : BVSort} (x y : Op n) : Op (.bv 1)
| sgte    {n : BVSort} (x y : Op n) : Op (.bv 1)
| ult     {n : BVSort} (x y : Op n) : Op (.bv 1)
| slt     {n : BVSort} (x y : Op n) : Op (.bv 1)
| ulte    {n : BVSort} (x y : Op n) : Op (.bv 1)
| slte    {n : BVSort} (x y : Op n) : Op (.bv 1)

| uaddo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| saddo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| udivo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| sdivo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| umulo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| smulo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| usubo   {n : BVSort} (x y : Op n) : Op (.bv 1)
| ssubo   {n : BVSort} (x y : Op n) : Op (.bv 1)

-- Nil
| one     (n : BVSort) : Op n
| ones    (n : BVSort) : Op n
| zero    (n : BVSort) : Op n

-- Indexed
-- The uext/sext/slice bitwidths are encoded directly in the input/output types for convenience
| uext    (n : BVSort) {m : BVSort} (x : Op m) : Op n
| sext    (n : BVSort) {m : BVSort} (x : Op m) : Op n
| slice   (n : BVSort) {m : BVSort} (x : Op m) (l : Nat) : Op n

-- Unary
| not     (n : BVSort) (x : Op n) : Op n
| inc     (n : BVSort) (x : Op n) : Op n
| dec     (n : BVSort) (x : Op n) : Op n
| neg     (n : BVSort) (x : Op n) : Op n

-- Binary
| and     (n : BVSort) (x y : Op n) : Op n
| nand    (n : BVSort) (x y : Op n) : Op n
| nor     (n : BVSort) (x y : Op n) : Op n
| or      (n : BVSort) (x y : Op n) : Op n
| xnor    (n : BVSort) (x y : Op n) : Op n
| xor     (n : BVSort) (x y : Op n) : Op n
| rol     (n : BVSort) (x y : Op n) : Op n
| sll     (n : BVSort) (x y : Op n) : Op n
| sra     (n : BVSort) (x y : Op n) : Op n
| srl     (n : BVSort) (x y : Op n) : Op n

| add     (n : BVSort) (x y : Op n) : Op n
| mul     (n : BVSort) (x y : Op n) : Op n
| udiv    (n : BVSort) (x y : Op n) : Op n
| sdiv    (n : BVSort) (x y : Op n) : Op n
| smod    (n : BVSort) (x y : Op n) : Op n
| urem    (n : BVSort) (x y : Op n) : Op n
| srem    (n : BVSort) (x y : Op n) : Op n
| sub     (n : BVSort) (x y : Op n) : Op n

| ite     (n : BVSort) (c : Op (.bv 1)) (t f : Op n) : Op n
| concat  (out : BVSort) {n m : BVSort} (x : Op n) (y : Op m) {h : n + m = out} : Op out

-- Array
| read    (s : ArraySort) (arr : Op s) (idx : Op s.idx) : Op s.elem
| write   (s : ArraySort) (arr : Op s) (idx : Op s.idx) (val : Op s.elem) : Op s

-- Leaves
| const   (n : BVSort) (val : n.Value) (tag : ConstTag) : Op n
| input   (s : «Sort») : Op s
-- We encode state arguments with Idx directly as next does not have the same ordering
-- requirement as other fields and Lean's nested inductive support prevents us having
-- Option Op parameters
| state (s : «Sort») (init next : Data.Niche.Option Idx) : Op s

namespace Op

deriving instance DecidableEq, Hashable, Repr, Inhabited for Op

instance : DecidableRel ordered :=
  fun idx op => by
    unfold Op.ordered
    cases op
    <;> infer_instance

section ext
variable {γ : Type} [Data.Class.Map Idx Op γ] [Data.Class.Map.Ext γ]

open Data.Class.DecidableExists in
instance {a : «Sort»} : Matcher (a = .bv ·) (match a with | .bv bv => bv | _ => none) (fun _ _ => True) where

@[specialize]
instance [Data.Class.Map.DecidableExt γ] {op : @& Op} {map : @& γ} : Decidable (op.validIn map) := by
  unfold validIn
  cases op
  <;> infer_instance

private theorem validIn_mono {op : Op} {old new : γ}
      (mono : (Data.Class.Map.ext old) ≤ (Data.Class.Map.ext new)) (h : op.validIn old) :
    op.validIn new := by
  revert h
  unfold validIn
  cases op
  <;> grind

grind_pattern validIn_mono => op.validIn old, (Data.Class.Map.ext old) ≤ (Data.Class.Map.ext new)

end ext

@[local simp, grind =]
private theorem idx_lt_nextKey_iff_mem {idx : Idx} {map : Data.ArrayMap Idx Op} :
    idx < map.nextKey ↔ idx ∈ map := by
  rw [Data.ArrayMap.mem_iff_lt_size]
  simp [Idx.lt_idx, Data.ArrayMap.nextKey_eq]

@[simp, grind .]
private theorem ordered_nextKey_of_validIn {op : Op} {map : Data.ArrayMap Idx Op}
     (h : op.validIn map) :
    op.ordered map.nextKey := by
  revert h
  unfold ordered validIn
  cases op
  <;> grind

end Btor2.Op

structure Btor2 where
  nodes : Data.ArrayMap Btor2.Idx Btor2.Op

  outputs : Array Btor2.NamedIdx
  bads : Array Btor2.NamedIdx
  constraints : Array Btor2.NamedIdx

  symbols : Std.HashMap Btor2.Idx String
  comments : Array String

  wf : ∀ i (h : i ∈ nodes), nodes[i].ordered i ∧ nodes[i].validIn nodes := by grind
  houtputs : ∀ i ∈ outputs, i.idx ∈ nodes := by grind
  hbads : ∀ i ∈ bads, i.idx ∈ nodes := by grind
  hconstraints : ∀ i ∈ constraints, i.idx ∈ nodes := by grind

namespace Btor2

attribute [local grind .] wf houtputs hbads hconstraints

def empty : Btor2 where
  nodes := .empty

  outputs := #[]
  bads := #[]
  constraints := #[]

  symbols := .emptyWithCapacity
  comments := #[]

  wf := by simp

instance : Inhabited Btor2 where
  default := empty

@[always_inline]
def size (btor : Btor2) : Nat :=
  btor.nodes.size

@[always_inline]
def nextIdx (btor : Btor2) : Idx :=
  btor.nodes.nextKey

instance instMem : Membership Idx Btor2 where
  mem btor idx := idx ∈ btor.nodes

@[local grind =]
theorem mem_iff_mem_nodes {idx : Idx} {btor : Btor2} :
    idx ∈ btor ↔ idx ∈ btor.nodes := by
  rfl

@[inline]
instance : DecidableRel instMem.mem := by
  simp +instances only [instMem]
  infer_instance

instance instGetElem? : GetElem? Btor2 Idx Op Membership.mem where
  getElem btor idx h := btor.nodes[idx]'h
  getElem? btor idx := btor.nodes[idx]?

instance : LawfulGetElem Btor2 Idx Op Membership.mem where
  getElem?_def := by simp +instances only [instGetElem?, getElem?_def, instMem]; simp

instance : Data.Class.Map Idx Op Btor2 where
instance : Data.Class.Map.Ext Btor2 where
  ext e := Data.Class.Map.ext e.nodes

instance : Data.Class.Map.DecidableExt Btor2 := by
  simp only [Data.Class.Map.DecidableExt, Data.Class.Map.ext]
  infer_instance

variable {btor : Btor2}

@[local grind =, local grind =_]
theorem validIn_iff_validIn_nodes {op : Op} :
    op.validIn btor ↔ op.validIn btor.nodes := by
  unfold Op.validIn
  simp +instances only [instExtIdxOp]

@[always_inline]
def add (btor : Btor2) (op : Op) (valid : op.validIn btor := by grind) : Btor2 × Idx :=
  let idx := btor.nextIdx
  let btor := {
    btor with
    nodes := btor.nodes.push op
    wf := by grind
    houtputs := by grind
    hbads := by grind
    hconstraints := by grind
  }
  (btor, idx)

@[always_inline]
def add? (btor : Btor2) (op : Op) : Btor2 × Option Idx :=
  if h : op.validIn btor then
    btor.add op h |>.map id some
  else
    (btor, none)

@[always_inline]
def addOutput (btor : Btor2) (idx : Idx) (name : String) (mem : idx ∈ btor := by grind) : Btor2 :=
  { btor with
    outputs := btor.outputs.push { idx, name }
    houtputs := by grind
  }

@[always_inline]
def addBad (btor : Btor2) (idx : Idx) (name : String) (mem : idx ∈ btor := by grind) : Btor2 :=
  { btor with
    bads := btor.bads.push { idx, name }
    hbads := by grind
  }

@[always_inline]
def addConstraint (btor : Btor2) (idx : Idx) (name : String) (mem : idx ∈ btor := by grind) : Btor2 :=
  { btor with
    constraints := btor.constraints.push { idx, name }
    hconstraints := by grind
  }

def addSymbol (btor : Btor2) (idx : Idx) (symb : String) : Btor2 :=
  { btor with symbols := btor.symbols.insert idx symb }

def addComment (btor : Btor2) (comment : String) : Btor2 :=
  { btor with comments := btor.comments.push comment }

end Valaig.Btor2
