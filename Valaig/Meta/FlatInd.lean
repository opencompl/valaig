module

public import Valaig.Data.Class.Map
public import Lean.Elab.Term
public import Lean.Elab.Match
public import Lean.Util.CollectLooseBVars
public import Lean.Meta.Constructions
public import Lean.Meta.Constructions.CtorIdx
public import Lean.Meta.Constructions.CtorElim

public section
namespace Veir.Meta.FlatInd

open Lean Meta

structure Info where
  origName : Name
  flatName : Name
  numArgs : Nat
  indexType : Expr
deriving Repr, Inhabited

abbrev M := ReaderT Info Elab.Term.TermElabM

def flatNameC (post : Name) : M Name := do
  let cfg ← read
  let name := cfg.flatName
  return name ++ post

def flatName (post : Option String := none) : M Name := do
  let cfg ← read
  let name := cfg.flatName
  match post with
  | none => return name
  | some s => return (.str name s)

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
    | some i => return ((←read).indexType, some i)

end Binder

structure Constructor where
  strName : String
  args : Array Binder
  result : Instance
deriving Repr, Inhabited

namespace Constructor

partial def fromInfo (info : ConstructorVal) : M Constructor := do
  let (.str .anonymous strName) := info.name.replacePrefix info.induct .anonymous
    | throwError s!"failed to get name for constructor {info.name}"
  let (args, result) ← go info.type
  let ctor := { strName,  args, result }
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

/--
  Instantiate fresh variables for each argument in the constructor, then call a callback with
  the array of used arguments, unused arguments and result type.
-/
def telescope {α : Type} (ctor : Constructor) (f : Array (Binder × Expr) -> Array (Binder × Expr) -> Instance -> M α) : M α :=
  go

where
  go (args unused : Array (Binder × Expr) := #[]) (subst : Array Expr := #[]) : M α := do
    match _ : ctor.args[subst.size]? with
    | none => f args unused (ctor.result.instantiateRev subst)
    | some b =>
      let b := b.instantiateRev subst
      withLocalDecl b.name b.info b.type fun e =>
        if b.used then
          go (args.push (b, e)) unused (subst.push e)
        else
          go args (unused.push (b, e)) (subst.push e)
  termination_by ctor.args.size - subst.size
  decreasing_by all_goals grind

@[inline]
def name (ctor : Constructor) : Name :=
  (.str .anonymous ctor.strName)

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

/--
  Adds the main flattened type with matching constructors.
-/
def mkFlattenedInd (ind : Inductive) : M Unit := do
  let name ← flatName
  mkInductive name (mkSort 1) <| ← Std.IterM.toList <| ind.ctors.iter.mapM fun c => do
    c.telescope fun args _ _ => do
      let type ← args.foldrM (init := mkConst name) fun (_, e) body =>
        mkForallFVars #[e] body
      return { name := name ++ c.name, type }

def mkMatcher (ind : Inductive) (dependent : Bool := false) : M Unit := do
  let name ← flatName
  let lhss ← Std.IterM.toList <| ind.ctors.iter.mapM fun c => do
    c.telescope fun args _ _ =>
      return {
        ref := ←getRef
        fvarDecls := ← Std.IterM.toList <| args.iter.mapM (·.snd.fvarId!.getDecl)
        patterns := [.ctor (name ++ c.name) [] [] (Std.Iter.toList <| args.iter.map (.var ·.snd.fvarId!))]
      }

  let matchType ← withLocalDecl `x BinderInfo.default (mkConst name) fun x =>
    mkForallFVars #[x] (mkConst ``Unit)

  let res ← Match.mkMatcher {
    matcherName := name ++ (.str .anonymous (if dependent then "match_dep" else "match_nondep"))
    matchType
    discrInfos  := #[if dependent then ⟨`h⟩ else {}]
    lhss
    isSplitter  := none
  }
  res.addMatcher

def mkMatcherInst (name : Name) (type : Expr) (args : Array Expr) (cases : Array Expr) : M Unit := do
  withLocalDecl `x .default (mkConst (←flatName)) fun x => do

  let motive := mkLambda `_ .default (mkConst (←flatName)) type
  let matcher := (←flatName) ++ `match_nondep
  let body ← mkAppM matcher (#[motive, x] ++ cases)
  let value ← mkLambdaFVars (args.push x) body

  addAndCompile <| .defnDecl {
    name
    levelParams := []
    type := ←inferType value
    value
    hints := .regular (getMaxHeight (←getEnv) value)
    safety := .safe
  }

/--
  Adds getters for each of the arguments to the original type, computing them from the
  stored values.
-/
def mkComputedParams (ind : Inductive) : M Unit := do
  for h : i in 0...ind.fields.size do
    let name ← flatNameC ind.fields[i].name
    mkMatcherInst name ind.fields[i].type #[] <|
      ←ind.ctors.mapM fun c =>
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
def mkArgsOrdered (ind : Inductive) : M Unit := do
  withLocalDecl `idx .default (←read).indexType fun idx => do

  mkMatcherInst (←flatName "argsOrdered") (mkSort 0) #[idx] <|
    ←ind.ctors.mapM fun c =>
      c.matchBody fun args _ _ => do
        conjTerms <| ←args.filterMapM fun (b, e) => do
          if !b.isInst then
            return none
          mkLt e idx

/--
  Adds predicate to flattened type that requires computed parameters to be consistent with the
  values obtained from their arguments.
-/
def mkArgsMatching (ind : Inductive) : M Unit := do
  let indexType := (←read).indexType
  let flatType := mkConst (←flatName)
  withLocalDecl `γ .implicit (mkSort 1) fun γ => do
  withLocalDecl `instMap .instImplicit (←mkAppM ``Valaig.Data.Class.Map #[indexType, flatType, γ]) fun instMap => do
  withLocalDecl `instExt .instImplicit (←mkAppOptM ``Valaig.Data.Class.Map.Ext #[indexType, flatType, γ, none]) fun instExt => do
  withLocalDecl `map .default γ fun map => do

  let extView ← mkAppM ``Valaig.Data.Class.Map.ext #[map]

  let cases ← ind.ctors.mapM fun c => do
    c.matchBody fun args unused _ => do
      mkExistsFVars (unused.map (·.snd)) (usedOnly := true) <| ←
        conjTerms <| Array.flatten <| ←args.filterMapM fun (b, e) =>
          b.inst.mapM fun args => do
            let hType ← mkAppM ``Membership.mem #[extView, e]

            let mut equalities := #[]
            for h : i in 0...args.args.size do
              let computed := args.args[i]
              equalities := equalities.push <| ←withExists `_h hType fun h => do
                let val ← mkAppM ``getElem #[extView, e, h]
                let stored ← mkAppM (←flatNameC ind.fields[i]!.name) #[val]
                mkEq stored computed
            return equalities

  let args := #[γ, instMap, instExt, map]
  mkMatcherInst (←flatName "argsMatching") (mkSort 0) args cases

def addFlattenedInductive (info : InductiveVal) (flatName : Ident) (idx : Term) : AttrM Unit := do
  MetaM.run' <| Elab.Term.TermElabM.run' <| do
  let origName := info.name
  let flatName := flatName.getId
  let numArgs := info.numParams + info.numIndices
  let indexType ← instantiateMVars <| ← Elab.Term.elabType idx
  let cfg : Info := { origName, flatName, numArgs, indexType }
  ReaderT.run (r := cfg) do

  let ind ← Inductive.fromInfo info

  mkFlattenedInd ind
  mkMatcher ind
  mkComputedParams ind
  mkArgsOrdered ind
  mkArgsMatching ind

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
