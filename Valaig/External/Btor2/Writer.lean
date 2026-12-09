module

public import Valaig.External.Btor2.Basic

namespace Valaig.Btor2.Writer

structure State where
  idx : Nat := 1
  sorts : Std.HashMap «Sort» Nat := .emptyWithCapacity
  nodes : Data.ArrayNicheMap Idx Nat := .empty
  states : Std.HashMap Idx Op := .emptyWithCapacity
deriving Repr

variable {M : Type -> Type} [Monad M] [MonadLiftT IO M] [MonadStateOf State M] [MonadExcept String M]
variable [MonadReaderOf Btor2 M]

@[inline]
def inc : M Nat := do
  modifyGet fun s => (s.idx, { s with idx := s.idx + 1 })

@[inline]
def getNid (idx : Idx) : M Nat := do
  let some n := (←get).nodes[idx]?
    | throw "Internal error: tried to access undefined node"
  return n

def emitSort (sort : «Sort») : M Nat := do
  if let some n := (←get).sorts[sort]? then
    return n

  match sort with
  | .bv { width } => emit s!"bitvec {width}"
  | .arr { idx, elem } =>
    let idx ← emitSort idx
    let elem ← emitSort elem
    emit s!"array {idx} {elem}"

where
  emit (s : String) : M Nat := do
    let n ← inc
    modify fun s => { s with sorts := s.sorts.insert sort n }
    IO.println s!"{n} sort {s}"
    return n

def hexStr {w : Nat} (bv : BitVec w) : String :=
  let s := Nat.toDigits 16 bv.toNat
  let diff := (w + 3) / 4 - s.length
  let s := List.replicate diff '0' ++ s
  String.ofList s

/--
info: "a8"
-/
#guard_msgs in
#eval! hexStr (0xa8 : BitVec 8)

/--
info: "0a8"
-/
#guard_msgs in
#eval! hexStr (0xa8 : BitVec 12)

/--
info: "00a8"
-/
#guard_msgs in
#eval! hexStr (0xa8 : BitVec 13)

def binStr {w : Nat} (bv : BitVec w) : String :=
  let s := Nat.toDigits 2 bv.toNat
  let diff := w - s.length
  let s := List.replicate diff '0' ++ s
  String.ofList s

/--
info: "0011"
-/
#guard_msgs in
#eval! binStr (0b11 : BitVec 4)

def emitOpArgs (idx : Idx) (op : Op) : M Unit := do
  match op with
  | .one _
  | .ones _
  | .zero _ => return

  | .redand x
  | .redor x
  | .redxor x
  | .not _ x
  | .inc _ x
  | .dec _ x
  | .neg _ x => nid x

  | .iff x y
  | .implies x y
  | .eq x y
  | .neq x y
  | .ugt x y
  | .sgt x y
  | .ugte x y
  | .sgte x y
  | .ult x y
  | .slt x y
  | .ulte x y
  | .slte x y
  | .uaddo x y
  | .saddo x y
  | .udivo x y
  | .sdivo x y
  | .umulo x y
  | .smulo x y
  | .usubo x y
  | .ssubo x y
  | .and _ x y
  | .nand _ x y
  | .nor _ x y
  | .or _ x y
  | .xnor _ x y
  | .xor _ x y
  | .rol _ x y
  | .sll _ x y
  | .sra _ x y
  | .srl _ x y
  | .add _ x y
  | .mul _ x y
  | .udiv _ x y
  | .sdiv _ x y
  | .smod _ x y
  | .urem _ x y
  | .srem _ x y
  | .sub _ x y
  | .concat _ x y
  | .read _ x y => nid x; nid y

  | .ite _ x y z
  | .write _ x y z => nid x; nid y; nid z

  | .uext out x
  | .sext out x => let n ← asBV x; nid x; nat (out.width - n.width)

  | .slice out x l => nid x; nat (out.width + l - 1); nat l

  | .input _ => return
  | .state _ _ _ => modify fun s => { s with states := s.states.insert idx op }

  | .const _ v .constd => nat v.toNat
  | .const _ v .consth => IO.print s!" {hexStr v}"
  | .const _ v .const  => IO.print s!" {binStr v}"

where
  @[inline]
  nid (idx : Idx) : M Unit := do
    IO.print s!" {←getNid idx}"

  @[inline]
  nat (n : Nat) : M Unit :=
    IO.print s!" {n}"

  asBV (idx : Idx) : M BVSort := do
    let some n := (←read)[idx]? >>= (·.sort.asBV)
      | throw s!"Internal error: failed to interpret index {idx} as bitvec"
    return n

def emitOp (idx : Idx) (op : Op) : M Unit := do
  let s ← emitSort op.sort
  let n ← inc
  IO.print s!"{n} {op.tagStr} {s}"
  emitOpArgs idx op

  if let some symb := (←read).symbols[idx]? then
    IO.print s!" {symb}"

  IO.println ""
  modify fun s => { s with nodes := s.nodes.insert idx n }

def emitOps : M Unit := do
  for i in 0...(←read).size do
    let idx := Idx.ofIdx i
    let op := (←read)[idx]!
    Writer.emitOp idx op

def emitStateParams : M Unit := do
  for (idx, s) in (←get).states do
    if let .state sort init next := s then
      let sort ← emitSort sort

      if let some init := init.unpack then
        IO.println s!"{←inc} init {sort} {←getNid idx} {←getNid init}"

      if let some next := next.unpack then
        IO.println s!"{←inc} next {sort} {←getNid idx} {←getNid next}"

def emitProps : M Unit := do
  (←read).constraints.forM (emitIdx "constraint")
  (←read).bads.forM (emitIdx "bad")
  (←read).outputs.forM (emitIdx "output")

where
  emitIdx (type : String) (idx : NamedIdx) : M Unit := do
    let symb := if idx.name.isEmpty then "" else " " ++ idx.name
    IO.println s!"{←inc} {type} {←getNid idx.idx}{symb}"

def write : M Unit := do
  emitOps
  emitStateParams
  emitProps

end Writer

public def write (btor : Btor2) (file : IO.FS.Stream) : IO Unit := do
  IO.withStdout file do
  StateT.run' (s := ({} : Writer.State)) do
  ReaderT.run (r := btor) do
  IO.ofExcept <| ← ExceptT.run (ε := String) <| do
  Writer.write

end Valaig.Btor2
