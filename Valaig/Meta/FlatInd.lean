module

public import Valaig.Data.Class.Map
public import Lean.Elab.Command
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
  isPrivate : Bool
deriving Repr, Inhabited

variable {M : Type -> Type} [Monad M] [MonadReaderOf Info M] [MonadError M]
variable [MonadEnv M] [MonadAttach M] [MonadControlT MetaM M] [MonadQuotation M]
variable [MonadLiftT MetaM M] [MonadWithOptions M] [MonadLiftT CoreM M]
variable [MonadLiftT IO M] [MonadLCtx M] [MonadNameGenerator M]

def vis : M (TSyntax ``Lean.Parser.Command.visibility) := do
  let cfg ← read
  return Parser.Command.visibility.ofBool !cfg.isPrivate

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

def flatId (post : Option String := none) : M Ident := do
  return mkIdent (←flatName post)

def flatIdC (post : Name) : M Ident := do
  return mkIdent (←flatNameC post)

def delab (e : Expr) : M Term := do
  withOptions (·.set `pp.all true) do
  PrettyPrinter.delab e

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

def id (b : Binder) : Ident :=
  mkIdent b.name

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

@[inline]
def id (ctor : Constructor) : Ident :=
  mkIdent ctor.name

@[inline]
def flatId (ctor : Constructor) : M Ident :=
  FlatInd.flatId ctor.strName

def flatMatcher (ctor : Constructor) (f : Array (Binder × Expr) -> Array (Binder × Expr) -> Instance -> M Expr) :
    M (TSyntax ``Parser.Term.matchAlt) :=
  ctor.telescope fun args unused res => do
    let body ← f args unused res
    let body ← delab body
    let args ← args.mapM fun (arg, _) => `(Parser.Term.argument | $arg.id:ident)
    let lhs := Syntax.mkApp (←`(@$(←ctor.flatId))) (.mk args)
    `(Parser.Term.matchAltExpr | | $lhs => $body)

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

def binder (n : Name) (t : Term) : BinderInfo -> (_ : Option Term := none) -> M (TSyntax ``Parser.Term.bracketedBinder)
  | .default, none => `(Parser.Term.bracketedBinderF | ( $(mkIdent n) : $t ) )
  | .default, some d => `(Parser.Term.bracketedBinderF | ( $(mkIdent n) : $t := $d ) )
  | .implicit, _ => `(Parser.Term.bracketedBinderF | { $(mkIdent n) : $t } )
  | .instImplicit, _ => `(Parser.Term.bracketedBinderF | [ $(mkIdent n) : $t ] )
  | .strictImplicit, _ => `(Parser.Term.bracketedBinderF | ⦃ $(mkIdent n) : $t ⦄ )

def withBinder {α : Type} (n : Name) (type : Expr) (bi : BinderInfo)
    (f : TSyntax ``Parser.Term.bracketedBinder -> Expr -> M α) : M α := do
  withLocalDecl n bi type fun e => do
    let b ← binder n (←delab type) bi
    f b e

def withForall (n : Name) (type : Expr) (bi : BinderInfo) (f : Expr -> M Expr) : M Expr :=
  withLocalDecl n bi type fun e => do
    let b ← f e
    mkForallFVars #[e] b (usedOnly := true)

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

@[inline]
def elabCommand (cmd : TSyntax `command) : M Unit :=
  liftCommandElabM <| Elab.Command.elabCommand cmd

def elabInductive (name : Name) (type : Expr) (ctors : List Lean.Constructor) : M Unit := do
  addDecl (.inductDecl [] 0 [{ name, type, ctors }] false)
  compileDecls #[name]

  mkCasesOn name
  mkRecOn name
  mkCtorIdx name
  mkCtorElim name
  mkNoConfusion name
  mkBelow name
  mkBRecOn name

def elabMatcher (name : Ident) (binders : TSyntaxArray ``Parser.Term.bracketedBinder)
    (type result : Term) (cases : TSyntaxArray ``Parser.Term.matchAlt) : M Unit := do
  let decls := mkNode ``Parser.Term.matchAlts #[mkNullNode cases]
  let stx ← `(@[expose] $(←vis):visibility def $name $binders* : @& $type -> $result $decls:matchAlts)
  elabCommand stx

/--
  Adds the main flattened type with matching constructors.
-/
def elabFlattenedInd (ind : Inductive) : M Unit := do
  let name ← flatName
  elabInductive name (mkSort 1) <| ← Std.IterM.toList <| ind.ctors.iter.mapM fun c => do
    c.telescope fun args _ _ => do
      let type ← args.foldrM (init := mkConst name) fun (_, e) body =>
        mkForallFVars #[e] body
      return { name := name ++ c.name, type }

/--
  Adds getters for each of the arguments to the original type, computing them from the
  stored values.
-/
def elabComputedParams (ind : Inductive) : M Unit := do
  for h : i in 0...ind.fields.size do
    let cases ← ind.ctors.mapM fun c => do
      c.flatMatcher fun _ _ res => do
        let some arg := res.args[i]?
          | throwError "Incorrect number of arguments in constructor result"
        return arg

    let fn ← flatIdC ind.fields[i].name
    let res ← delab ind.fields[i].type
    elabMatcher fn #[] (←flatId) res cases

def conjTerms (terms : Array Expr) : M Expr :=
  if _ : terms.size = 0 then
    return mkConst ``True
  else
    terms.foldrM (init := terms.back) (start := terms.size - 1) (mkAppM ``And #[·, ·])

/--
  Adds predicate to flattened type that requires instance arguments to be
  ordered before the current index.
-/
def elabArgsOrdered (ind : Inductive) : M Unit := do
  withBinder `_idx (←read).indexType .default fun idxBind idx => do

  let cases ← ind.ctors.mapM fun c => do
    c.flatMatcher fun args _ _ => do
      conjTerms <| ←args.filterMapM fun (b, e) => do
        if !b.isInst then
          return none
        mkLt e idx

  let binders := #[idxBind]
  elabMatcher (←flatId "argsOrdered") binders (←flatId) (←`(Prop)) cases

/--
  Adds predicate to flattened type that requires all arguments to each operation to be within
  the bounds of some map.
-/
def elabArgsInBounds (ind : Inductive) : M Unit := do
  let indexType := (←read).indexType
  let flatType := mkConst (←flatName)
  withBinder `_γ (mkSort 1) .implicit fun γBind γ => do
  withBinder `_instMap (←mkAppM ``Valaig.Data.Class.Map #[indexType, flatType, γ]) .instImplicit fun instMapBind _ => do
  withBinder `_instExt (←mkAppOptM ``Valaig.Data.Class.Map.Ext #[indexType, flatType, γ, none]) .instImplicit fun instExtBind _ => do
  withBinder `_map γ .default fun mapBind map => do

  let extView ← mkAppM ``Valaig.Data.Class.Map.ext #[map]
  let binders := #[γBind, instMapBind, instExtBind, mapBind]

  let cases ← ind.ctors.mapM fun c => do
    c.flatMatcher fun args _ _ => do
      conjTerms <| ←args.filterMapM fun (b, e) => do
        if !b.isInst then
          return none
        mkAppM ``Membership.mem #[extView, e]

  elabMatcher (←flatId "argsInBounds") binders (←flatId) (←`(Prop)) cases

/--
  Adds predicate to flattened type that requires computed parameters to be consistent with the
  values obtained from their arguments.
-/
def elabArgsMatching (ind : Inductive) : M Unit := do
  let indexType := (←read).indexType
  let flatType := mkConst (←flatName)
  withBinder `_γ (mkSort 1) .implicit fun γBind γ => do
  withBinder `_instMap (←mkAppM ``Valaig.Data.Class.Map #[indexType, flatType, γ]) .instImplicit fun instMapBind _ => do
  withBinder `_instExt (←mkAppOptM ``Valaig.Data.Class.Map.Ext #[indexType, flatType, γ, none]) .instImplicit fun instExtBind _ => do
  withBinder `_map γ .default fun mapBind map => do

  let extView ← mkAppM ``Valaig.Data.Class.Map.ext #[map]
  let binders := #[γBind, instMapBind, instExtBind, mapBind]

  let cases ← ind.ctors.mapM fun c => do
    c.flatMatcher fun args unused _ => do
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

  elabMatcher (←flatId "argsMatching") binders (←flatId) (←`(Prop)) cases

def addFlattenedInductive (info : InductiveVal) (flatName : Ident) (idx : Term) : AttrM Unit := do
  MetaM.run' <| Elab.Term.TermElabM.run' <| do
  let origName := info.name
  let flatName := flatName.getId
  let numArgs := info.numParams + info.numIndices
  let indexType ← instantiateMVars <| ← Elab.Term.elabType idx
  let isPrivate := isPrivateName info.name
  let cfg : Info := { origName, flatName, numArgs, indexType, isPrivate }
  ReaderT.run (r := cfg) do

  let ind ← Inductive.fromInfo info

  elabFlattenedInd ind
  elabComputedParams ind
  elabArgsOrdered ind
  elabArgsInBounds ind
  elabArgsMatching ind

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
