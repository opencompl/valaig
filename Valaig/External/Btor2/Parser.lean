module

public import Valaig.External.Btor2.Basic
public import Valaig.Data.Map.Array
public import Std.Internal.Parsec

public section
namespace Valaig.Btor2.Parser

structure State where
  sorts : Data.ArrayNicheMap Nat «Sort»
  nodes : Data.ArrayNicheMap Nat Idx
  btor : Btor2
deriving Inhabited

@[inline]
def State.empty : State where
  sorts := .empty
  nodes := .empty
  btor := .empty

section Parser

open Std.Internal.Parsec ByteArray

abbrev M := StateT State Parser

@[inline]
def tryParse {α : Type} (parse : Parser α) : Parser (Option α) := do
    attempt (parse <&> Option.some) <|> pure Option.none

def skipSpace : Parser Unit := do
  skipWhile (· = ' '.toUInt8)

@[inline]
def skipSpace1 : Parser Unit := do
  skipByteChar ' ' <|> fail "expected at least one space"

@[inline]
def skipNewline : Parser Unit :=
  skipByteChar '\n' <|> fail "newline expected"

@[inline]
def parseNat : Parser Nat := do
  skipSpace
  digits

@[inline]
def parseId : Parser Nat := do
  let n ← parseNat
  if n = 0 then
    fail "expected non-zero integer"
  return n

@[inline]
def parseString : Parser String := do
  skipSpace
  let s ← takeUntil (· = '\n'.toUInt8)
  let some s := String.fromUTF8? s.toByteArray | fail "couldn't decode non-UTF8 symbol"
  return s

def parseSymbol : Parser String := do
  skipSpace
  let s ← takeUntil (fun c => c = '\n'.toUInt8 ∨ c = ' '.toUInt8)
  if s.size = 0 then
    fail "symbol is empty"
  let some s := String.fromUTF8? s.toByteArray | fail "couldn't decode non-UTF8 symbol"
  return s

def maybeSymbol : Parser (Option String) := do
  tryParse parseSymbol

@[inline]
def parseComment : Parser String := do
  skipSpace
  skipByteChar ';'
  parseString

def parseTag : Parser String := do
  skipSpace
  let s ← takeWhile (fun c => c ≥ 'a'.toUInt8 ∧ c ≤ 'z'.toUInt8)
  let some s := String.fromUTF8? s.toByteArray | fail "couldn't decode non-UTF8 symbol"
  return s

partial def parseBinConst : Parser ((w : Nat) × BitVec w) := do
  skipSpace
  go
where
  go (w : Nat := 0) (bv : BitVec w := 0) : Parser ((w : Nat) × BitVec w) := do
    match (←peek?).map Char.ofUInt8 with
    | some '0' => skip; go (w + 1) (bv.concat false)
    | some '1' => skip; go (w + 1) (bv.concat true)
    | none | some ' ' | some '\n' => return ⟨w, bv⟩
    | some c => fail s!"Unexpected character {c} in binary const"

/--
info: Except.ok ⟨9, 0x073#9⟩
-/
#guard_msgs in
#eval! parseBinConst.run "001110011".toByteArray

def parseDecConst (w : Nat) : Parser (BitVec w) := do
  skipSpace
  let neg ← tryParse <| skipByteChar '-'
  let n ← parseNat

  if n > (BitVec.allOnes w).toNat then
    fail s!"Decimal constant {n} is too large for expected width {w}"

  if neg.isSome then
    return -n
  else
    return n

/--
info: Except.ok 237
-/
#guard_msgs in
#eval! (parseDecConst 8).run "-019".toByteArray |>.map (·.toNat)

/--
info: Except.ok 127
-/
#guard_msgs in
#eval! (parseDecConst 7).run "127".toByteArray |>.map (·.toNat)

/--
info: false
-/
#guard_msgs in
#eval! (parseDecConst 7).run "128".toByteArray |>.isOk

/--
info: Except.ok 1
-/
#guard_msgs in
#eval! (parseDecConst 7).run "-127".toByteArray |>.map (·.toNat)

/--
info: false
-/
#guard_msgs in
#eval! (parseDecConst 7).run "-128".toByteArray |>.isOk

partial def parseHexConst : Parser ((w : Nat) × BitVec w) := do
  skipSpace
  go
where
  go (w : Nat := 0) (bv : BitVec w := 0) : Parser ((w : Nat) × BitVec w) := do
    match (←peek?).map Char.ofUInt8 with
    | none | some ' ' | some '\n' => return ⟨w, bv⟩
    | some c => do
      let inRange (low high : Char) : Option (BitVec 4) :=
        if c ≥ low ∧ c ≤ high then
          (c.toUInt8 - low.toUInt8).toBitVec.truncate 4
        else
          none

      if let some n := inRange '0' '9' then
        skip; go (w + 4) (bv.append n)
      else if let some n := inRange 'a' 'f' then
        skip; go (w + 4) (bv.append (n + 10))
      else if let some n := inRange 'A' 'F' then
        skip; go (w + 4) (bv.append (n + 10))
      else
        fail s!"Unexpected character {c} in hexadecimal const"

/--
info: Except.ok ⟨40, 0x01affbea90#40⟩
-/
#guard_msgs in
#eval! parseHexConst.run "01afFBeA90".toByteArray

-- Lean can't automatically convert out of Parsec to our type so we use this
@[inline]
def failM {α : Type _} (msg : String) : M α :=
  (Std.Internal.Parsec.fail msg : Parser _)

@[inline]
def sid : M «Sort» := do
  let id ← parseId
  let some sort := (←get).sorts[id]?
    | failM s!"Referenced undeclared sort with id {id}"
  return sort

def nid : M Idx := do
  let id ← parseId
  let some sort := (←get).nodes[id]?
    | failM s!"Referenced undeclared node with id {id}"
  return sort

def parseSort (id : Nat) : M Unit := do
  let sort ← go
  modify fun s => { s with sorts := s.sorts.insert id sort }

where
  go : M «Sort» := do
    let sort ← parseTag
    match sort with
    | "bitvec" =>
      let width ← parseNat
      return .bv { width }
    | "array" =>
      let .bv idx := ← sid
        | failM "Only bitvectors are supported as index types"
      let elem ← sid
      return .arr { idx, elem }
    | _ => liftM (m := Parser) <| fail s!"Unrecognised sort {sort}"

def parseOpBody (id : Nat) (sort : «Sort») (tag : String) : M Idx := do
  match tag with
  | "const"   => let ⟨w, n⟩ ← parseBinConst; addOp (.const w n .const)
  | "constd"  => let w ← bv; addOp (.const w (←parseDecConst w.width) .constd)
  | "consth"  => let ⟨w, n⟩ ← parseHexConst; addOp (.const w n .consth)

  | "input"   => addOp (.input sort)
  | "state"   => addOp (.state sort none none)

  | "init"
  | "next"    => let s ← nid; let _ ← nid; return s

  | "one"     => addOp (.one (←bv))
  | "ones"    => addOp (.ones (←bv))
  | "zero"    => addOp (.zero (←bv))

  | "not"     => addOp (.not (←bv) (←nid))
  | "inc"     => addOp (.inc (←bv) (←nid))
  | "dec"     => addOp (.dec (←bv) (←nid))
  | "neg"     => addOp (.neg (←bv) (←nid))
  | "redand"  => addOp (.redand (←nid))
  | "redor"   => addOp (.redand (←nid))
  | "redxor"  => addOp (.redxor (←nid))

  | "iff"     => addOp (.iff (←nid) (←nid))
  | "implies" => addOp (.implies (←nid) (←nid))
  | "eq"      => addOp (.eq (←nid) (←nid))
  | "neq"     => addOp (.neq (←nid) (←nid))
  | "ugt"     => addOp (.ugt (←nid) (←nid))
  | "sgt"     => addOp (.sgt (←nid) (←nid))
  | "ugte"    => addOp (.ugte (←nid) (←nid))
  | "sgte"    => addOp (.sgte (←nid) (←nid))
  | "ult"     => addOp (.ult (←nid) (←nid))
  | "slt"     => addOp (.slt (←nid) (←nid))
  | "ulte"    => addOp (.ulte (←nid) (←nid))
  | "slte"    => addOp (.slte (←nid) (←nid))

  | "and"     => addOp (.and (←bv) (←nid) (←nid))
  | "nand"    => addOp (.nand (←bv) (←nid) (←nid))
  | "nor"     => addOp (.nor (←bv) (←nid) (←nid))
  | "or"      => addOp (.or (←bv) (←nid) (←nid))
  | "xnor"    => addOp (.xnor (←bv) (←nid) (←nid))
  | "xor"     => addOp (.xor (←bv) (←nid) (←nid))
  | "rol"     => addOp (.rol (←bv) (←nid) (←nid))
  | "sll"     => addOp (.sll (←bv) (←nid) (←nid))
  | "sra"     => addOp (.sra (←bv) (←nid) (←nid))
  | "srl"     => addOp (.srl (←bv) (←nid) (←nid))

  | "add"     => addOp (.add (←bv) (←nid) (←nid))
  | "mul"     => addOp (.mul (←bv) (←nid) (←nid))
  | "udiv"    => addOp (.udiv (←bv) (←nid) (←nid))
  | "sdiv"    => addOp (.sdiv (←bv) (←nid) (←nid))
  | "smod"    => addOp (.smod (←bv) (←nid) (←nid))
  | "urem"    => addOp (.urem (←bv) (←nid) (←nid))
  | "srem"    => addOp (.srem (←bv) (←nid) (←nid))
  | "sub"     => addOp (.sub (←bv) (←nid) (←nid))

  | "uaddo"   => addOp (.uaddo (←nid) (←nid))
  | "saddo"   => addOp (.saddo (←nid) (←nid))
  | "udivo"   => addOp (.udivo (←nid) (←nid))
  | "sdivo"   => addOp (.sdivo (←nid) (←nid))
  | "umulo"   => addOp (.umulo (←nid) (←nid))
  | "smulo"   => addOp (.smulo (←nid) (←nid))
  | "usubo"   => addOp (.usubo (←nid) (←nid))
  | "ssubo"   => addOp (.ssubo (←nid) (←nid))

  | "uext"    => parseExt (.uext · ·)
  | "sext"    => parseExt (.sext · ·)
  | "slice"   =>
    let node ← nid
    let u ← parseNat
    let l ← parseNat
    addOp (.slice (u + 1 - l) node l)

  | "concat"  =>
    let x ← nid
    let y ← nid
    let some («Sort».bv n) := (←get).btor[x]?.map (·.sort)
      | failM s!"Expected bitvector input sort at {id}"
    let some («Sort».bv m) := (←get).btor[y]?.map (·.sort)
      | failM s!"Expected bitvector input sort at {id}"
    addOp (.concat (n + m) x y)

  | "read"    => addOp (.read (←arr) (←nid) (←nid))

  | "ite"     => addOp (.ite (←bv) (←nid) (←nid) (←nid))
  | "write"   => addOp (.write (←arr) (←nid) (←nid) (←nid))

  | _ => failM s!"Unrecognised op {tag}"

where
  addOp (op : Op) : M Idx := do
    if op.sort ≠ sort then
      failM s!"Expected sort {op.sort} at {id} but got {sort}"

    let some idx ← modifyGet fun s =>
        let (btor, idx) := s.btor.add? op
        (idx, { s with btor })
      | failM s!"Argument validation failed for {id}"

    modify fun s => { s with nodes := s.nodes.insert id idx }
    return idx

  bv : M BVSort := do
    let .bv s := sort
      | failM s!"Expected bitvector sort at {id}, got {sort}"
    return s

  arr : M ArraySort := do
    let .arr s := sort
      | failM s!"Expected array sort at {id}, got {sort}"
    return s

  @[inline]
  parseExt (f : BVSort -> Idx -> Op) : M Idx := do
    let node ← nid
    let w ← parseNat
    let some («Sort».bv n) := (←get).btor[node]?.map (·.sort)
      | failM s!"Expected bitvector input sort at {id}"
    addOp (f (n + w) node)

def parseLineBody (id : Nat) (tag : String) : M Unit := do
  match tag with
  -- TODO: Validate sort
  | "bad"        => parseOutput (·.addBad · · ·)
  | "constraint" => parseOutput (·.addConstraint · · ·)
  | "output"     => parseOutput (·.addOutput · · ·)
  | "fair"       => failM "fairness not yet supported"
  | "justice"    => failM "justice not yet supported"
  | "sort"       => parseSort id
  | _            =>
    let idx ← parseOpBody id (←sid) tag
    if let some symb ← maybeSymbol then
      modify fun s => { s with btor := s.btor.addSymbol idx symb }

where
  parseOutput (f : (btor : Btor2) -> (idx : Idx) -> String -> idx ∈ btor -> Btor2) : M Unit := do
    let n ← nid
    let symb := (←maybeSymbol).getD ""

    let success ← modifyGet fun s =>
      if h : n ∈ s.btor then
        (true, { s with btor := f s.btor n symb h })
      else
        (false, s)

    if !success then
      failM s!"Could not find input in btor at {id}"

def parseLine : M Unit := do
  let idx ← parseId
  let tag ← parseTag
  parseLineBody idx tag

  if let some c ← tryParse parseComment then
    modify fun s => { s with btor := s.btor.addComment c }

def run : M Unit := do
  while !(←(isEof : Parser _)) do
    if let some c ← liftM (tryParse parseComment) then
      let _ := c
    else
      parseLine
    skipNewline

end Parser.Parser

def parse (s : ByteArray) : Except String Btor2 := do
  let (_, s) ← Parser.run.run (.empty) |>.run s
  return s.btor

end Valaig.Btor2
