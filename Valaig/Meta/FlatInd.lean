module

public import Valaig.Data.Map.Basic
public import Lean.Elab.Term
import Lean.Elab.Match
import Lean.Util.CollectLooseBVars
import Lean.Meta.Constructions
import Lean.Meta.Constructions.CtorIdx
import Lean.Meta.Constructions.CtorElim
import Lean.Meta.Tactic.Simp.SimpTheorems
import Lean.Meta.Tactic.Simp.Attr
import Lean.Meta.Tactic.Grind.EMatchTheorem
import Lean.Meta.Tactic.Grind.Attr

namespace Veir.Meta.FlatInd

open Lean Meta

structure Info where
  origName : Name
  flatName : Name
  numArgs : Nat
  indexType : Expr
deriving Repr, Inhabited

variable {M : Type -> Type} [Monad M] [MonadReaderOf Info M] [MonadLiftT Elab.Term.TermElabM M]
variable [MonadError M] [MonadControlT MetaM M] [MonadLiftT MetaM M] [MonadEnv M] [MonadAttach M]
variable [MonadLCtx M] [MonadLiftT CoreM M]

@[inline]
def name : M Name := do
  return (←read).flatName

@[inline]
def tagName : M Name := do
  return (←name) ++ `Tag

@[inline]
def indexType : M Expr := do
  return (←read).indexType

@[inline]
def type : M Expr := do
  return mkConst (←name)

@[inline]
def tagType : M Expr := do
  return mkConst (←tagName)

structure Instance where
  args : Array Expr
deriving Repr, Inhabited

namespace Instance

def fromExpr (e : Expr) : OptionT M Instance := do
  let (fn, args) := e.getAppFnArgs
  if fn ≠ (←read).origName then
    failure

  if args.size ≠ (←read).numArgs then
    liftM (m := M) <| throwError s!"Expected {(←read).numArgs} args to {(←read).origName}, got {e}"

  return { args }

def looseBVars (inst : Instance) : Std.HashSet Nat :=
  inst.args.foldl (init := .emptyWithCapacity) (·.union ·.collectLooseBVars)

def instantiateRev (inst : Instance) (subst : Array Expr) : Instance :=
  { args := inst.args.map (·.instantiateRev subst) }

end Instance

structure Binder where
  name : Name
  type : Expr
  info : BinderInfo
  used : Bool := true
  inst : Option Instance := none
deriving Repr, Inhabited

namespace Binder

def isInst (b : Binder) : Bool :=
  b.inst.isSome

def instantiateRev (b : Binder) (subst : Array Expr) : Binder :=
  { b with type := b.type.instantiateRev subst, inst := b.inst.map (·.instantiateRev subst) }

def fromExpr (e : Expr) (used : Bool := true) : OptionT M (Binder × Expr) := do
  let .forallE name type body info := e | failure
  let (type, inst) ← mapInst type
  return ({ name, type, info, used, inst }, body)

where
  mapInst (type : Expr) : M (Expr × Option Instance) := do
    match ← Instance.fromExpr type with
    | none => return (type, none)
    | some i => return (←indexType, some i)

end Binder

structure Constructor where
  name : String
  args : Array Binder
  result : Instance
deriving Repr, Inhabited

namespace Constructor

partial def fromInfo (info : ConstructorVal) : M Constructor := do
  let (.str .anonymous name) := info.name.replacePrefix info.induct .anonymous
    | throwError s!"failed to get name for constructor {info.name}"
  let (args, result) ← go info.type
  let ctor := { name,  args, result }
  markUses ctor

where
  -- Collect arguments and result, initially marking all args as unused
  go (e : Expr) (args : Array Binder := #[]) : M (Array Binder × Instance) := do
    if let some (b, body) ← Binder.fromExpr (used := false) e then
      return ←go body (args.push b)

    if let some i ← Instance.fromExpr e then
      return (args, i)

    throwError s!"Unexpected expr {e} in {info.name}"

  markUses (ctor : Constructor) (i : Nat := 0) (looseBVars : Std.HashSet Nat := ctor.result.looseBVars) : M Constructor := do
    if _ : i ≥ ctor.args.size then
      return ctor
    else
      let revI := ctor.args.size - i - 1
      let b := ctor.args[revI]

      -- Mark variables as used if they aren't implicit or if they have a later use
      let used := i ∈ looseBVars ∨ ¬b.info.isImplicit
      let ctor := { ctor with args := ctor.args.modify revI fun b => { b with used } }

      let mut bvars := looseBVars
      -- If used and not an instance, mark all used variables as uses
      if used ∧ ¬b.isInst then
        for v in b.type.collectLooseBVars do
          bvars := bvars.insert (v + i)

      markUses ctor (i + 1) bvars

def fullName (ctor : Constructor) : M Name := do
  return (←FlatInd.name).mkStr ctor.name

def tagName (ctor : Constructor) : M Name := do
  return (←FlatInd.tagName).mkStr ctor.name

/--
  Instantiate fresh variables for each argument in the constructor, then call a callback with
  the array of used arguments, unused arguments and result type.
-/
def telescope {α : Type} (ctor : Constructor)
    (f : Array (Binder × Expr) -> Array (Binder × Expr) -> Instance -> M α)
    (implicit : Bool := false) : M α :=
  go

where
  go (args unused : Array (Binder × Expr) := #[]) (subst : Array Expr := #[]) : M α := do
    match _ : ctor.args[subst.size]? with
    | none => f args unused (ctor.result.instantiateRev subst)
    | some b =>
      let b := b.instantiateRev subst
      let info := if implicit then .implicit else b.info
      withLocalDecl b.name info b.type fun e =>
        if b.used then
          go (args.push (b, e)) unused (subst.push e)
        else
          go args (unused.push (b, e)) (subst.push e)
  termination_by ctor.args.size - subst.size
  decreasing_by all_goals grind

def matchBody (ctor : Constructor) (f : Array (Binder × Expr) -> Array (Binder × Expr) -> Instance -> M Expr) :
    M Expr :=
  ctor.telescope fun args unused res => do
    let body ← f args unused res
    if args.isEmpty then
      return mkLambda `_ .default (mkConst ``Unit) body
    else
      mkLambdaFVars (args.map (·.snd)) body

end Constructor

structure Inductive where
  ctors : Array Constructor
  fields : Array Binder
deriving Repr, Inhabited

namespace Inductive

def fromInfo (info : InductiveVal) : M Inductive := do
  let env ← getEnv
  let ctors ← Std.IterM.toArray <| info.ctors.iter.mapM fun name => do
    let some (.ctorInfo ctorInfo) := env.find? name
      | throwError s!"Constructor {name} is not defined."
    let ctor ← Constructor.fromInfo ctorInfo
    return ctor

  let fields := foldType info.type

  -- Give names public names if needed
  let fields := fields.mapIdx fun i f =>
    match f.name with
    | (.str .anonymous _) => f
    | _ => {f with name := (.str .anonymous s!"arg{i}") }

  return { ctors, fields }

where
  foldType (e : Expr) (binders : Array Binder := #[]) : Array Binder :=
    match e with
    | .forallE name type b info =>
      foldType b <| binders.push { name, type, info }
    | _ => binders

end Inductive

def mkExistsFVars (xs : Array Expr) (body : Expr) (usedOnly : Bool := false) : M Expr := do
  let bodyIsProp ← isProp body
  xs.foldrM (init := body) fun var body => do
    let id := var.fvarId!
    -- delete unused arguments, except if argument is a proof and expr is prop
    if usedOnly ∧ ¬(bodyIsProp ∧ (←isProof var)) ∧ ¬body.containsFVar id then
      return body

    -- Ensure binder type is default
    let lctx := (← getLCtx).setBinderInfo id .default
    withLCtx lctx (← getLocalInstances) do

    let pred ← mkLambdaFVars #[var] body
    mkAppM ``Exists #[pred]

def withExists (n : Name) (type : Expr) (f : Expr -> M Expr) : M Expr :=
  withLocalDecl n .default type fun e => do
    let body ← f e
    mkExistsFVars #[e] body (usedOnly := true)

variable [MonadReaderOf Inductive M]

def fieldName (i : Nat) : M Name :=
  return (←name) ++ (←read).fields[i]!.name

def ctors : M (Array Constructor) :=
  return (←read).ctors

def fields : M (Array Binder) :=
  return (←read).fields

def mkInductive (name : Name) (type : Expr) (ctors : List Lean.Constructor) : M Unit := do
  addDecl (.inductDecl [] 0 [{ name, type, ctors }] false)
  compileDecls #[name]

  mkCasesOn name
  mkRecOn name
  mkCtorIdx name
  mkCtorElim name
  mkNoConfusion name
  mkBelow name
  mkBRecOn name

def matcher (type : Name) (dependent : Bool := false) : M Name := do
  let matcherName := type ++ if dependent then `match_dep else `match_nondep
  let env ← getEnv

  if let some _ := env.find? matcherName then
    return matcherName

  let some (.inductInfo info) := env.find? type
    | throwError s!"Type {type} is not defined or not an inductive."

  let lhss ← info.ctors.mapM fun ctor => do
    let some (.ctorInfo ctorInfo) := env.find? ctor
      | throwError s!"Constructor {ctor} is not defined."

    forallTelescope ctorInfo.type fun args _ => do
      return {
        ref := ←getRef
        fvarDecls := ←Std.IterM.toList <| args.iter.mapM (·.fvarId!.getDecl)
        patterns := [.ctor ctor [] [] (Std.Iter.toList <| args.iter.map (.var ·.fvarId!))]
      }

  let res ← Match.mkMatcher {
    matcherName
    matchType := mkForall `x .default (mkConst type) (mkConst ``Unit)
    discrInfos  := #[if dependent then ⟨`h⟩ else {}]
    lhss
    isSplitter  := none
  }
  res.addMatcher

  return matcherName

def mkDecl (name : Name) (fvars : Array Expr) (body : Expr) : M Unit := do
  let value ← mkLambdaFVars fvars body
  addAndCompile <| .defnDecl {
    name
    levelParams := []
    type := ←inferType value
    value
    hints := .regular (getMaxHeight (←getEnv) value)
    safety := .safe
  }
  enableRealizationsForConst name

def mkTheorem (name : Name) (fvars : Array Expr) (type proof : Expr) : M Unit := do
  let type ← mkForallFVars fvars type
  let proof ← mkLambdaFVars fvars proof
  addDecl <| .thmDecl {
    name,
    levelParams := []
    type
    value := proof
  }

def mkEqOrIff (lhs rhs : Expr) : M (Expr × Expr) := do
  let proof ← mkEqRefl lhs
  if !(←isProp lhs) then
    return (←mkEq lhs rhs, proof)
  return (mkIff lhs rhs, ←mkIffOfEq proof)

def mkMatch (name type : Name) (matchVar motive : Expr) (fvars : Array Expr) (cases : Array Expr) : M Unit := do
  let m ← matcher type
  let motive ← mkLambdaFVars #[matchVar] motive
  let body ← mkAppM' (←mkAppM m #[motive, matchVar]) cases
  mkDecl name (fvars.push matchVar) body

  let env ← getEnv
  let some (.inductInfo info) := env.find? type
    | throwError s!"Type {type} is not defined or not an inductive."

  info.ctors.zipIdx.forM fun (ctor, i) => do
    let some (.ctorInfo ctorInfo) := env.find? ctor
      | throwError s!"Constructor {ctor} is not defined."

    forallTelescope ctorInfo.type fun args _ => do
      if ctorInfo.numFields = 0 then
        return

      let val ← mkAppM ctorInfo.name args
      let lhs ← mkAppOptM name ((fvars.push val).map some)
      let rhs := cases[i]!.beta args
      let (eq, proof) ← mkEqOrIff lhs rhs
      let name := ctorInfo.name.replacePrefix type name
      mkTheorem name (fvars ++ args) eq proof

      addSimpTheorem simpExtension name
        (post := true)
        (inv := false)
        (attrKind := .global)
        (prio := eval_prio default)

      Grind.Extension.addEMatchAttr Grind.grindExt name .global (.eqLhs false) {}

def mkMatchTelescope (name type : Name) (matchVar motive : Expr) (fvars : Array Expr)
    (f : ConstructorVal -> Array Expr -> Expr -> M Expr) : M Unit := do
  let env ← getEnv
  let some (.inductInfo info) := env.find? type
    | throwError s!"Type {type} is not defined or not an inductive."

  let cases ← Std.IterM.toArray <| info.ctors.iter.mapM fun ctor => do
    let some (.ctorInfo ctorInfo) := env.find? ctor
      | throwError s!"Constructor {ctor} is not defined."
    forallTelescope ctorInfo.type fun args res => do
      let empty := args.isEmpty
      let res ← f ctorInfo args res
      -- Constructors with no args seem to want a single unit param
      if empty then
        return mkLambda `_ .default (mkConst ``Unit) res
      mkLambdaFVars args res

  mkMatch name type matchVar motive fvars cases

/--
  Adds the main flattened type with matching constructors.
-/
def mkFlattenedInd : M Unit := do
  mkInductive (←name) (mkSort 1) <| ← Std.IterM.toList <| (←ctors).iter.mapM fun c => do
    c.telescope fun args _ _ => do
      let type ← args.foldrM (init := ←type) fun (_, e) body =>
        mkForallFVars #[e] body
      return { name := ←c.fullName, type }

/--
  Adds a `Tag` type which has had all parameters erased.
-/
def mkTagInd : M Unit := do
  let type := mkConst (←tagName)
  mkInductive (←tagName) (mkSort 1) <| ← Std.IterM.toList <| (←ctors).iter.mapM fun c => do
      return { name := ←c.tagName, type }

/--
  Convert the flattened type to the equivalent `Tag` constructor.
-/
def mkToTag : M Unit := do
  withLocalDecl `x .default (←type) fun x => do
  let fn := (←name) ++ `tag
  mkMatchTelescope fn (←name) x (←tagType) #[] <| fun c _ _ =>
    return mkConst (c.name.replacePrefix (←name) (←tagName))

/--
  Convert the tag type to the equivalent string.
-/
def mkTagToString : M Unit := do
  withLocalDecl `tag .default (←tagType) fun tag => do
  let fn := (←tagName) ++ `toString

  mkMatchTelescope fn (←tagName) tag (mkConst ``String) #[] <|
    fun c _ _ => do
      let (.str _ name) := c.name
        | throwError s!"Unexpected anonymous name in {c.name}"
      return mkStrLit name

/--
  Convert a string to the equivalent tag, if there is one, otherwise none.
-/
def mkTagFromString : M Unit := do
  withLocalDecl `s .default (mkConst ``String) fun s => do
  let name := (←tagName) ++ `fromString

  -- Build matcher for string, with default case last
  let lhss ← (←ctors).mapM fun ctor => do
    return {
      ref := ←getRef
      fvarDecls := []
      patterns := [.val (mkStrLit ctor.name)]
    }

  let lhss := lhss.push {
    ref := ←getRef
    fvarDecls := [←s.fvarId!.getDecl]
    patterns := [.var s.fvarId!]
  }

  let res ← Match.mkMatcher {
    matcherName := name ++ `match
    matchType   := ←mkForallFVars #[s] (mkConst ``Unit)
    discrInfos  := #[{}]
    lhss        := lhss.toList
    isSplitter  := none
  }
  res.addMatcher

  let cases ← (←ctors).mapM fun ctor => do
    return mkLambda `_ .default (mkConst ``Unit)
      (←mkSome (←tagType) (mkConst (←ctor.tagName)))
  let cases := cases.push (←mkLambdaFVars #[s] (←mkNone (←tagType)))

  let motive ← mkLambdaFVars #[s] (←mkAppM ``Option #[←tagType])
  let body ← mkAppM' (←mkAppM' res.matcher #[motive, s]) cases
  mkDecl name #[s] body

/--
  A dependent constructor for the type that takes the tag as argument.
-/
def mkFromTag : M Unit := do
  withLocalDecl `tag .default (←tagType) fun tag => do

  let typeName := (←name) ++ `fromTag.Type
  mkMatchTelescope typeName (←tagName) tag (mkSort 1) #[] <|
    fun c _ _ => do
      let name := c.name.replacePrefix (←tagName) (←name)
      inferType (mkConst name)
  setReducibleAttribute typeName

  let ctorName := (←name) ++ `fromTag
  setInlineAttribute ctorName .alwaysInline
  mkMatchTelescope ctorName (←tagName) tag (←mkAppM typeName #[tag]) #[] <|
    fun c _ _ => do
      let name := c.name.replacePrefix (←tagName) (←name)
      mkAppM name #[]

  withLocalDecl `x .implicit (←tagType) fun x => do
  withLocalDecl `y .implicit (←tagType) fun y => do
  withLocalDecl `h .default (←mkEq x y) fun h => do
  let ctorHName := (←name) ++ `fromTagOf
  setInlineAttribute ctorHName .alwaysInline
  mkDecl ctorHName #[x, y, h] (←mkAppM ctorName #[y])

/--
  Adds getters for each of the arguments to the original type, computing them from the
  stored values.
-/
def mkComputedParams : M Unit := do
  let fields ← fields
  for h : i in 0...fields.size do
    withLocalDecl `x .default (←type) fun x => do

    let fn := ←fieldName i
    mkMatch fn (←name) x fields[i].type #[] <|
      ←(←ctors).mapM fun c =>
        c.matchBody fun _ _ res => do
          let some arg := res.args[i]?
            | throwError "Incorrect number of arguments in constructor result"
          return arg

def conjTerms (terms : Array Expr) : M Expr :=
  if _ : terms.size = 0 then
    return mkConst ``True
  else
    terms.foldrM (init := terms.back) (start := terms.size - 1) (mkAppM ``And #[·, ·])

/--
  Adds predicate to flattened type that requires instance arguments to be
  ordered before the current index.
-/
def mkOrdered : M Unit := do
  withLocalDecl `x .default (←type) fun x => do
  withLocalDecl `idx .default (←indexType) fun idx => do

  let fn := (←name) ++ `ordered
  mkMatch fn (←name) x (mkSort 0) #[idx] <|
    ←(←ctors).mapM fun c =>
      c.matchBody fun args _ _ => do
        conjTerms <| ←args.filterMapM fun (b, e) => do
          if !b.isInst then
            return none
          mkLt e idx

/--
  Adds predicate to flattened type that requires computed parameters to be consistent with the
  values obtained from their arguments.
-/
def mkValidIn : M Unit := do
  withLocalDecl `γ .implicit (mkSort 1) fun γ => do
  withLocalDecl `instMap .instImplicit (←mkAppM ``Valaig.Data.Map #[(←indexType), (←type), γ]) fun instMap => do
  withLocalDecl `map .default γ fun map => do
  withLocalDecl `x .default (←type) fun x => do
  let fn := (←name) ++ `validIn

  mkMatch fn (←name) x (mkSort 0) #[γ, instMap, map] <|
    ←(←ctors).mapM fun c => do
      c.matchBody fun args unused _ => do
        mkExistsFVars (unused.map (·.snd)) (usedOnly := true) <| ←
          conjTerms <| Array.flatten <| ←args.filterMapM fun (b, e) =>
            b.inst.mapM fun args => do
              let hType ← mkAppM ``Membership.mem #[map, e]

              let mut equalities := #[]
              for h : i in 0...args.args.size do
                let computed := args.args[i]
                equalities := equalities.push <| ←withExists `_h hType fun h => do
                  let val ← mkAppM ``getElem #[map, e, h]
                  let stored ← mkAppM (←fieldName i) #[val]
                  mkEq stored computed
              return equalities

def addFlattenedInductive (info : InductiveVal) (flatName : Ident) (idx : Term) : AttrM Unit := do
  MetaM.run' <| Elab.Term.TermElabM.run' <| do
  let origName := info.name
  let flatName := flatName.getId
  let numArgs := info.numParams + info.numIndices
  let indexType ← instantiateMVars <| ← Elab.Term.elabType idx
  let cfg : Info := { origName, flatName, numArgs, indexType }

  ReaderT.run (r := cfg) do
  let ind ← Inductive.fromInfo info
  ReaderT.run (r := ind) do
  StateT.run' (s := ({} : State)) do

  mkFlattenedInd
  mkComputedParams
  mkOrdered
  mkValidIn

  mkTagInd
  mkToTag
  mkTagToString
  mkTagFromString
  mkFromTag

syntax (name := Flatten) "flatten" ident term : attr

def flatten (name : Name) (stx : Syntax) (kind : AttributeKind) : AttrM Unit := do
  if let .global := kind then
    match stx with
    | `(Flatten| flatten $flatName:ident $idx:term) => do
      let env ← getEnv
      let some (.inductInfo info) := env.find? name
        | throwError s!"Type {name} is not defined or not an inductive."

      if info.numParams > 0 then
        throwError s!"Inducive parameters are not currently supported"

      addFlattenedInductive info flatName idx
    | _ => throwError s!"Unexpected syntax {stx}"
  else
    throwError s!"flatten can only be applied as a global attribute"

initialize registerBuiltinAttribute {
  name := `Flatten
  descr := "Mark an inductive type"
  add := flatten
}

end Veir.Meta.FlatInd
