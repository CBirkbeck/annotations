module

public import TrustAnnotations.Core
public meta import TrustAnnotations.Core
public meta import Lean.Elab.Command

@[expose] public section

/-!
# Bridges between the old and the new version of a definition

When a definition is rewritten, everything above it changes meaning hash. A **bridge** proves that
the old version equals the new one, so that what was reviewed above it can be carried to the new
version.

* `bridge_import "cone.json"` rebuilds, in the current environment, the old versions of the
  constants of a *cone* (the constants a set of old declarations needs, from where the two versions
  differ), exported from the old version by `trust-extract bridge-export`. Each old constant `c` is
  added through the kernel as `<ns>.OLD.c`, a reference to another cone constant going to its `OLD`
  copy and any other reference to the constant of the same name. For each declaration the cone
  marks, it adds a **goal** `<ns>.goal.c : Prop`: `∀ args, OLD.c args = c args` for a definition,
  `(statement of OLD.c) = (statement of c)` for a theorem. The goal carries a `bridge_goal`
  annotation with the old version's meaning hash, which a tool compares with the `OLD` copy's: equal
  hashes mean the copy is the old version itself.
* `bridge_rebuild "file.json"` handles the declarations above: those written the same in both
  versions (a review's subject, stale underneath) whose meaning moved because something they rest
  on was rewritten. Their old version is their current one with each changed constant replaced by
  its old copy: the copies `bridge_import` made in the namespaces the file `uses`, and those it makes
  itself, as `<ns>.OLD.c`, for every definition in between. No old source or toolchain is needed,
  and the hash check is the same: the copy is the old version when its meaning hash is the one the
  file gives (a record's). A definition is rebuilt with its value substituted; an inductive type
  (neither mutual nor nested), with its constructors' types; a theorem inside a definition, with its
  proof substituted, when that still checks. A theorem the file asks a goal for
  is not rebuilt: its goal equates the two statements, and once a bridge proves it, `bridge_complete`
  adds its old copy, proved from the bridge and the current theorem.
* `@[bridge]` marks a theorem whose type is a goal, `@[bridge_refuted]` one whose type is its
  negation. Both check this when applied, so a theorem cannot claim to settle a goal it does not
  state.

The annotations are recorded in the generic extension of `TrustAnnotations.Core`, like every other.
-/

open Lean Elab Command Meta

syntax (name := bridge) (priority := high) &"bridge" : attr
syntax (name := bridge_refuted) (priority := high) &"bridge_refuted" : attr
/-- `bridge_import "file.json"`: rebuilds the old versions of a cone exported by
`trust-extract bridge-export`, and adds a goal for each declaration it marks. The path is relative to
the root of the module's package (where its lakefile is), so that the module builds as a dependency
too. -/
syntax (name := bridgeImport) "bridge_import " str : command
/-- `bridge_rebuild "file.json"`: rebuilds, by substitution, the old versions of declarations that
read the same in both versions but rest on rewritten ones, and adds a goal for each. -/
syntax (name := bridgeRebuild) "bridge_rebuild " str : command
/-- `bridge_complete NS`: adds the old copy of each theorem whose goal in `NS` is proved. -/
syntax (name := bridgeComplete) "bridge_complete " ident : command
/-- `bridge_equations NS using U₁ U₂`: for each bridge of a goal in `NS` or the `Uᵢ`, the equation it
proves, as a theorem `NS.eq.c` that `simp` and `rw` can use. -/
syntax (name := bridgeEquations) "bridge_equations " ident (" using" (ppSpace ident)+)? : command

namespace TrustAnnotations.Bridge

/-! ## The cone file -/

/-- A name, from its components. -/
meta def decName (j : Json) : Except String Name := do
  (← j.getArr?).foldlM (init := Name.anonymous) fun n c => match c with
    | .str s => pure (n.str s)
    | .num k => pure (n.num k.mantissa.toNat)
    | _ => throw "bad name component"

/-- The levels and expressions of a cone file, decoded in order: each node refers only to earlier
ones. `map` renames the constants. -/
meta def decode (j : Json) (map : Name → Name) : Except String (Array Expr) := do
  let mut levels : Array Level := #[]
  for l in ← (← j.getObjVal? "levels").getArr? do
    let a ← l.getArr?
    let get (k : Nat) : Except String Level := do return levels[(← a[k]!.getNat?)]!
    let lv ← match ← a[0]!.getStr? with
      | "zero" => pure Level.zero
      | "succ" => do pure (Level.succ (← get 1))
      | "max" => do pure (Level.max (← get 1) (← get 2))
      | "imax" => do pure (Level.imax (← get 1) (← get 2))
      | "param" => do pure (Level.param (← decName a[1]!))
      | k => throw s!"bad level {k}"
    levels := levels.push lv
  let mut exprs : Array Expr := #[]
  for e in ← (← j.getObjVal? "exprs").getArr? do
    let a ← e.getArr?
    let get (k : Nat) : Except String Expr := do return exprs[(← a[k]!.getNat?)]!
    let bi (k : Nat) : BinderInfo := match a[k]!.getStr? with
      | .ok "i" => .implicit | .ok "s" => .strictImplicit | .ok "c" => .instImplicit | _ => .default
    let x ← match ← a[0]!.getStr? with
      | "bvar" => do pure (Expr.bvar (← a[1]!.getNat?))
      | "sort" => do pure (Expr.sort levels[(← a[1]!.getNat?)]!)
      | "const" => do
        let ls ← (← a[2]!.getArr?).mapM fun l => do return levels[(← l.getNat?)]!
        pure (Expr.const (map (← decName a[1]!)) ls.toList)
      | "app" => do pure (Expr.app (← get 1) (← get 2))
      | "lam" => do pure (Expr.lam (← decName a[1]!) (← get 3) (← get 4) (bi 2))
      | "pi" => do pure (Expr.forallE (← decName a[1]!) (← get 3) (← get 4) (bi 2))
      | "let" => do pure (Expr.letE (← decName a[1]!) (← get 2) (← get 3) (← get 4) (← a[5]!.getBool?))
      | "nat" => do pure (Expr.lit (.natVal (← a[1]!.getStr?).toNat!))
      | "str" => do pure (Expr.lit (.strVal (← a[1]!.getStr?)))
      | "alias" => get 1
      | "proj" => do pure (Expr.proj (map (← decName a[1]!)) (← a[2]!.getNat?) (← get 3))
      | k => throw s!"bad expression {k}"
    exprs := exprs.push x
  return exprs

/-- One constant of a cone file. -/
structure Const where
  name : Name
  kind : String
  levelParams : List Name
  type : Expr
  value? : Option Expr
  hints : ReducibilityHints
  /-- The old version's meaning hash, recorded on its goal. -/
  oldHash : String
  /-- Whether the cone asks for a goal on it. -/
  goal : Bool

meta def decConst (exprs : Array Expr) (c : Json) : Except String Const := do
  let e (k : String) : Except String Expr := do return exprs[(← c.getObjValAs? Nat k)]!
  let hints := match c.getObjValD "hints" with
    | .str "opaque" => ReducibilityHints.opaque
    | .str "abbrev" => ReducibilityHints.abbrev
    | .num k => .regular k.mantissa.toNat.toUInt32
    | _ => .opaque
  return { name := ← decName (← c.getObjVal? "name"), kind := ← c.getObjValAs? String "kind"
           levelParams := ← (← (← c.getObjVal? "levelParams").getArr?).toList.mapM decName
           type := ← e "type", value? := (e "value").toOption, hints
           oldHash := (c.getObjValAs? String "oldHash").toOption.getD ""
           goal := (c.getObjValAs? Bool "goal").toOption.getD false }

/-! ## Rebuilding the old versions -/

/-- The declaration that adds the old version of `c` as `old c.name`. -/
meta def oldDecl (old : Name → Name) (c : Const) : Except String Declaration := do
  let some value := c.value? | throw s!"{c.name}: no value"
  match c.kind with
  | "defn" => return .defnDecl (mkDefinitionValEx (old c.name) c.levelParams c.type value c.hints .safe [old c.name])
  | "thm" => return .thmDecl ⟨⟨old c.name, c.levelParams, c.type⟩, value, [old c.name]⟩
  | k => throw s!"{c.name}: cannot rebuild a {k}"

/-- The goal for `c`: `∀ args, OLD.c args = c args` for a definition, the equality of the two
statements for a theorem. -/
meta def goalValue (old : Name → Name) (c : Const) : MetaM Expr := do
  let some info := (← getEnv).find? c.name | throwError "{c.name} is not in this version"
  let us := info.levelParams.map Level.param
  if c.levelParams.length != us.length then
    throwError "{c.name} has {c.levelParams.length} universe parameters in the old version, {us.length} here"
  if c.kind == "thm" then
    let some oinfo := (← getEnv).find? (old c.name) | throwError "no old copy of {c.name}"
    let oldType := oinfo.type.instantiateLevelParams oinfo.levelParams us
    mkEq oldType info.type
  else
    forallTelescope info.type fun xs _ => do
      let g ← mkForallFVars xs (← mkEq (mkAppN (.const (old c.name) us) xs) (mkAppN (.const c.name us) xs))
      check g
      return g

/-- A path relative to the root of the current module's package: the source file's directory, up one
directory per component of the module's name. Lake elaborates a dependency's modules from the root
of the workspace, not of the dependency. Falls back to the path as given (relative to where Lean runs). -/
meta def packagePath (p : String) : CommandElabM System.FilePath := do
  let fp : System.FilePath := p
  if fp.isAbsolute then return fp
  let mut root : System.FilePath := ← getFileName
  for _ in [0:(← getMainModule).components.length] do
    root := root.parent.getD "."
  let here := root / fp
  return if ← here.pathExists then here else fp

meta def elabBridgeImport : CommandElab := fun stx => do
  let path ← packagePath (stx[1].isStrLit?.getD "")
  let j ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throwError "{path}: {e}"
  let ns ← match (j.getObjValAs? String "namespace") with
    | .ok s => pure s.toName
    | .error _ => throwError "{path}: no namespace"
  let fromJ := j.getObjValD "from"
  let names : Except String (Array Name) := do
    (← j.getObjValAs? (Array Json) "consts").mapM fun c => do decName (← c.getObjVal? "name")
  let consts ← match names with
    | .ok ns => pure ns
    | .error e => throwError "{path}: {e}"
  let cone : NameSet := consts.foldl (fun s n => s.insert n) {}
  let old (n : Name) : Name := ns ++ `OLD ++ n
  let map (n : Name) : Name := if cone.contains n then old n else n
  let parsed := do
    let exprs ← decode j map
    (← j.getObjValAs? (Array Json) "consts").mapM (decConst exprs)
  let cs ← match parsed with
    | .ok cs => pure cs
    | .error e => throwError "{path}: {e}"
  -- in dependency order: each constant after the cone constants it refers to
  let refs (c : Const) : Array Name :=
    (c.type.getUsedConstants ++ (c.value?.map (·.getUsedConstants)).getD #[]).filter fun r =>
      r != old c.name && (ns ++ `OLD).isPrefixOf r
  let mut added : NameSet := {}
  let mut pending := cs
  while !pending.isEmpty do
    let isReady (c : Const) : Bool := (refs c).all fun r => added.contains r
    let ready := pending.filter isReady
    let rest := pending.filter fun c => !isReady c
    if ready.isEmpty then
      throwError "{path}: {rest.size} constants refer to cone constants that are not in the cone: {rest.map (·.name) |>.extract 0 5}"
    for c in ready do
      let decl ← match oldDecl old c with
        | .ok d => pure d
        | .error e => throwError "{path}: {e}"
      liftCoreM (addDecl decl)
      added := added.insert (old c.name)
    pending := rest
  -- the goals, each recorded with the old version's hash
  for c in cs.filter (·.goal) do
    let gname := ns ++ `goal ++ c.name
    let some info := (← getEnv).find? c.name
      | logWarning m!"no goal for {c.name}: it is not in this version"; continue
    let value ← liftTermElabM (goalValue old c)
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx gname info.levelParams (.sort 0) value
      ReducibilityHints.abbrev .safe [gname]))
    let payload := Json.mkObj [("old", toString (old c.name)), ("of", toString c.name),
      ("oldHash", c.oldHash), ("relation", "eq"), ("from", fromJ)]
    liftCoreM <| addEntry { attr := `bridge_goal, decl := gname, payload := payload.compress } gname

attribute [command_elab bridgeImport] elabBridgeImport

/-! ## Rebuilding by substitution -/

/-- The constants `e` refers to, and the structures its projections name. -/
meta def refsOf (e : Expr) : NameSet := Id.run do
  let mut s : NameSet := e.foldConsts {} fun n s => s.insert n
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    match x with
    | .proj st _ b => s := s.insert st; todo := todo.push b
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  return s

meta def union (a b : NameSet) : NameSet := b.foldl (·.insert ·) a

/-- What a constant's meaning rests on: a definition's type and value, a theorem's statement, an
inductive type's type and constructors. With `proofs`, a theorem's proof too: what rebuilding it
needs. -/
meta def depsOf (env : Environment) (c : Name) (proofs := false) : Array Name :=
  let refs : NameSet := match env.find? c with
    | some (.defnInfo v) => union (refsOf v.type) (refsOf v.value)
    | some (.thmInfo v) => if proofs then union (refsOf v.type) (refsOf v.value) else refsOf v.type
    | some (.opaqueInfo v) => union (refsOf v.type) (refsOf v.value)
    | some (.inductInfo v) => v.ctors.foldl (init := refsOf v.type) fun s k =>
        match env.find? k with
        | some i => union s (refsOf i.type)
        | none => s
    | some (.ctorInfo v) => (refsOf v.type).insert v.induct
    | some (.recInfo v) => (refsOf v.type).insert v.getMajorInduct
    | some i => refsOf i.type
    | none => {}
  refs.toArray.filter (· != c)

/-- Which constants are **affected**: one with an old copy already (`used`), or resting on an affected
one. Computed depth first, without recursion, and kept: `Affected.run` extends it to more constants. -/
structure Affected where
  aff : NameMap Bool := {}
  expanded : NameSet := {}

meta def Affected.run (env : Environment) (used : NameMap Name) (a : Affected) (roots : Array Name) :
    Affected := Id.run do
  let mut a := a
  let mut deps : NameMap (Array Name) := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, finish) := stack.back!
    stack := stack.pop
    if a.aff.contains n then continue
    if used.contains n then
      a := { a with aff := a.aff.insert n true }
    else if finish then
      -- a constant met again on its own path (recursion) counts as unaffected there
      let ds := deps.getD n #[]
      a := { a with aff := a.aff.insert n (ds.any fun d => a.aff.getD d false) }
    else if !a.expanded.contains n then
      let ds := depsOf env n
      deps := deps.insert n ds
      a := { a with expanded := a.expanded.insert n }
      stack := stack.push (n, true)
      for d in ds do
        if !a.aff.contains d && !a.expanded.contains d then stack := stack.push (d, false)
  return a

meta def Affected.is (a : Affected) (n : Name) : Bool := a.aff.getD n false

/-- `e` with each constant of `m` replaced by its image. -/
meta def substConsts (m : NameMap Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => (m.get? n).map (Expr.const · ls)
    | _ => none

/-- The old copies of a namespace `bridge_import` filled: `c ↦ ns.OLD.c`. -/
meta def oldCopies (env : Environment) (ns : Name) : NameMap Name :=
  let pre := ns ++ `OLD
  env.constants.fold (init := {}) fun m n _ =>
    if pre.isPrefixOf n && n != pre then m.insert (n.replacePrefix pre .anonymous) n else m

meta def addDeclSync (d : Declaration) : CoreM Unit :=
  withOptions (fun o => o.setBool `Elab.async false) (addDecl d)

meta def elabBridgeRebuild : CommandElab := fun stx => do
  let path ← packagePath (stx[1].isStrLit?.getD "")
  let j ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error e => throwError "{path}: {e}"
  let read : Except String (Name × Array Name × Array (Name × String)) := do
    let ns := (← j.getObjValAs? String "namespace").toName
    let uses := (← j.getObjValAs? (Array String) "uses").map String.toName
    let goals ← (← j.getObjValAs? (Array Json) "goals").mapM fun g => do
      return ((← g.getObjValAs? String "name").toName, ← g.getObjValAs? String "oldHash")
    return (ns, uses, goals)
  let (ns, uses, goals) ← match read with
    | .ok r => pure r
    | .error e => throwError "{path}: {e}"
  let fromJ := j.getObjValD "from"
  let env ← getEnv
  if uses.all fun u => (oldCopies env u).isEmpty then throwError "{path}: no old copies in {uses}"
  -- the old copies there are: in the namespaces used, and those an earlier run made in this one
  let used : NameMap Name := (uses.push ns).foldl (init := {}) fun m u =>
    (oldCopies env u).foldl (init := m) fun m c o => m.insert c o
  for (g, _) in goals do
    unless env.contains g do throwError "{path}: unknown declaration {g}"
  let mut a := Affected.run env used {} (goals.map (·.1))
  -- what to rebuild, in dependency order: the affected constants the goals rest on (a theorem's
  -- proof included, when it is rebuilt), but the goals' theorems themselves
  let isThm (n : Name) : Bool := (env.find? n).any (· matches .thmInfo _)
  let goalNames : NameSet := goals.foldl (·.insert ·.1) {}
  let mut order : Array Name := #[]
  let mut visited : NameSet := {}
  let mut stack : Array (Name × Bool) := goals.filterMap fun (g, _) =>
    if a.is g && !used.contains g then some (g, false) else none
  while !stack.isEmpty do
    let (n, finish) := stack.back!
    stack := stack.pop
    if finish then order := order.push n; continue
    if visited.contains n then continue
    visited := visited.insert n
    stack := stack.push (n, true)
    let proofs := !(goalNames.contains n && isThm n)
    let ds := depsOf env n proofs
    a := a.run env used ds
    for d in ds do
      if a.is d && !used.contains d && !visited.contains d then stack := stack.push (d, false)
  -- rebuild: each constant once its affected dependencies have copies
  let mut copy : NameMap Name := used
  let mut failed : NameMap String := {}
  for n in order do
    if goalNames.contains n && isThm n then
      failed := failed.insert n "a theorem with a goal: its old copy comes from its bridge, by bridge_complete"
      continue
    let proofs := isThm n
    let missing := (depsOf env n proofs).filter fun d => a.is d && !copy.contains d
    if let some d := missing[0]? then
      let why := failed.getD d "it cannot be rebuilt"
      failed := failed.insert n s!"rests on {d}, which has no old copy ({why})"
      continue
    let o := ns ++ `OLD ++ n
    -- a constructor or recursor comes with its inductive type
    let ind? : Option Name := match env.find? n with
      | some (.ctorInfo c) => some c.induct
      | some (.recInfo r) => some r.getMajorInduct
      | _ => none
    if let some ind := ind? then
      if let some oi := copy.get? ind then
        copy := copy.insert n (oi ++ n.replacePrefix ind .anonymous)
      else
        let why := failed.getD ind "it cannot be rebuilt"
        failed := failed.insert n s!"comes with {ind}, which has no old copy ({why})"
      continue
    let decl? : Except String Declaration := match env.find? n with
      | some (.defnInfo v) => .ok (.defnDecl (mkDefinitionValEx o v.levelParams (substConsts copy v.type)
          (substConsts copy v.value) v.hints v.safety [o]))
      | some (.thmInfo v) =>
        .ok (.thmDecl ⟨⟨o, v.levelParams, substConsts copy v.type⟩, substConsts copy v.value, [o]⟩)
      | some (.inductInfo v) =>
        if v.all.length != 1 || v.numNested != 0 then
          .error "a changed mutual or nested inductive type cannot be rebuilt"
        else
          -- its constructors' types refer to the type itself: to the copy, in the copy
          let self := copy.insert n o
          let ctors := v.ctors.filterMap fun k => match env.find? k with
            | some (.ctorInfo c) => some { name := o ++ k.replacePrefix n .anonymous, type := substConsts self c.type }
            | _ => none
          .ok (.inductDecl v.levelParams v.numParams [{ name := o, type := substConsts copy v.type, ctors }] v.isUnsafe)
      | some _ => .error "a changed constant of this kind cannot be rebuilt"
      | none => .error "unknown"
    match decl? with
    | .error e => failed := failed.insert n e
    | .ok d =>
      try
        liftCoreM (addDeclSync d)
        if d matches .inductDecl .. then
          -- what tactics such as `cases` need, as the elaborator adds for a declared type
          liftTermElabM do mkCasesOn o; mkRecOn o
        copy := copy.insert n o
      catch e =>
        failed := failed.insert n s!"its old version does not check: {(← e.toMessageData.toString).take 200}"
  -- the goals: the file's, and a helper goal for each definition and type rebuilt in between, which
  -- the file's goals are proved from (lowest first: `order` in the payload)
  let isPart (n : Name) : Bool := (env.find? n).any fun i => i matches .ctorInfo _ | .recInfo _
  let helpers := order.filter fun n => !goalNames.contains n && !isThm n && !isPart n &&
    (copy.get? n).any (ns.isPrefixOf ·)
  let all : Array (Name × String × Bool) :=
    helpers.map (·, "", true) ++ goals.map fun (g, h) => (g, h, false)
  for (g, oldHash, helper) in all do
    let some info := (← getEnv).find? g | continue
    unless a.is g do
      logWarning m!"no goal for {g}: nothing it rests on has an old copy here"; continue
    let gname := ns ++ `goal ++ g
    if (← getEnv).contains gname then continue
    let us := info.levelParams.map Level.param
    let value? : Option Expr ← match info with
      | .thmInfo v =>
        let missing := (refsOf v.type).toArray.filter fun d => a.is d && !copy.contains d
        if let some d := missing[0]? then
          let why := failed.getD d "it cannot be rebuilt"
          logWarning m!"no goal for {g}: its statement rests on {d}, which has no old copy ({why})"
          pure none
        else liftTermElabM do pure (some (← mkEq (substConsts copy v.type) v.type))
      | _ =>
        match copy.get? g with
        | none =>
          let why := failed.getD g "it has no old copy"
          logWarning m!"no goal for {g}: {why}"
          pure none
        | some o => liftTermElabM <| forallTelescope info.type fun xs _ => do
            let e ← mkForallFVars xs (← mkEq (mkAppN (.const o us) xs) (mkAppN (.const g us) xs))
            check e
            return some e
    let some value := value? | continue
    liftCoreM <| addDeclSync (.defnDecl (mkDefinitionValEx gname info.levelParams (.sort 0) value
      ReducibilityHints.abbrev .safe [gname]))
    let payload := Json.mkObj [("old", toString (ns ++ `OLD ++ g)), ("of", toString g),
      ("oldHash", oldHash), ("relation", "eq"), ("from", fromJ), ("helper", helper),
      ("order", (order.idxOf? g).getD order.size)]
    liftCoreM <| addEntry { attr := `bridge_goal, decl := gname, payload := payload.compress } gname
  let rebuilt := order.filter fun n => copy.contains n && !used.contains n
  let blocked := order.filter fun n => failed.contains n && !(goalNames.contains n && isThm n)
  logInfo m!"rebuilt {rebuilt.size} old versions, {blocked.size} could not be"

attribute [command_elab bridgeRebuild] elabBridgeRebuild

meta def elabBridgeComplete : CommandElab := fun stx => do
  let ns := stx[1].getId
  let env ← getEnv
  let es := entries env
  let mut added := 0
  for e in es.filter fun e => e.attr == `bridge_goal && (ns ++ `goal).isPrefixOf e.decl do
    let some p := (Json.parse e.payload).toOption | continue
    let some old := (p.getObjValAs? String "old").toOption | continue
    let some of := (p.getObjValAs? String "of").toOption | continue
    let (old, of) := (old.toName, of.toName)
    if (← getEnv).contains old then continue
    let some (.thmInfo t) := env.find? of | continue
    let some b := es.find? fun b => b.attr == `bridge &&
      ((Json.parse b.payload).toOption.bind fun q => (q.getObjValAs? String "goal").toOption) == some e.decl.toString
      | continue
    let some (.defnInfo g) := env.find? e.decl | continue
    let some (_, lhs, rhs) := g.value.eq? | continue
    let us := t.levelParams.map Level.param
    let value := mkApp4 (.const ``Eq.mpr [.zero]) lhs rhs (.const b.decl us) (.const of us)
    liftCoreM <| addDeclSync (.thmDecl ⟨⟨old, t.levelParams, lhs⟩, value, [old]⟩)
    added := added + 1
  logInfo m!"added {added} old theorems"

attribute [command_elab bridgeComplete] elabBridgeComplete

meta def elabBridgeEquations : CommandElab := fun stx => do
  let ns := stx[1].getId
  let uses := if stx[2].isNone then #[] else stx[2][1].getArgs.map (·.getId)
  let spaces := (uses.push ns).map (· ++ `goal)
  let env ← getEnv
  let es := entries env
  let ofOf : NameMap Name := es.foldl (init := {}) fun m e =>
    if e.attr == `bridge_goal then
      match (Json.parse e.payload).toOption.bind fun p => (p.getObjValAs? String "of").toOption with
      | some of => m.insert e.decl of.toName
      | none => m
    else m
  let mut added : Nat := 0
  for b in es.filter (·.attr == `bridge) do
    let some g := (Json.parse b.payload).toOption.bind fun p => (p.getObjValAs? String "goal").toOption
      | continue
    let g := g.toName
    unless spaces.any (·.isPrefixOf g) do continue
    let some of := ofOf.get? g | continue
    let name := ns ++ `eq ++ of
    if (← getEnv).contains name then continue
    let some (.defnInfo gv) := env.find? g | continue
    let us := gv.levelParams.map Level.param
    liftCoreM <| addDeclSync (.thmDecl ⟨⟨name, gv.levelParams, gv.value⟩, .const b.decl us, [name]⟩)
    added := added + 1
  logInfo m!"added {added} equations"

attribute [command_elab bridgeEquations] elabBridgeEquations

/-! ## `@[bridge]` and `@[bridge_refuted]` -/

/-- The goal a theorem's type states: a constant carrying a `bridge_goal` annotation. -/
def goalOf (attrName : Name) (decl : Name) (type : Expr) (what := "a bridge goal") (shown := type) :
    AttrM Name := do
  let some g := type.consumeMData.constName?
    | throwError "`@[{attrName}]` belongs on a theorem whose type is {what}, but `{decl}` states{indentExpr shown}"
  unless (entriesOn (← getEnv) g).any (·.attr == `bridge_goal) do
    throwError "`{g}` is not a bridge goal (it has no `bridge_goal` annotation)"
  return g

initialize
  registerAnnotationAttribute `bridge
    "mark this theorem as proving a bridge goal: the old version of a definition equals the new one"
    fun decl _ => do
      let some info := (← getEnv).find? decl | throwError "unknown declaration `{decl}`"
      unless ← isProof info do throwError "`@[bridge]` belongs on a theorem"
      let g ← goalOf `bridge decl info.type
      return { payload := Json.mkObj [("goal", toString g)], related? := some g }

initialize
  registerAnnotationAttribute `bridge_refuted
    "mark this theorem as refuting a bridge goal: the old version differs from the new one"
    fun decl _ => do
      let some info := (← getEnv).find? decl | throwError "unknown declaration `{decl}`"
      unless ← isProof info do throwError "`@[bridge_refuted]` belongs on a theorem"
      let some negated := info.type.consumeMData.not?
        | throwError "`@[bridge_refuted]` belongs on a theorem stating `¬ goal`, but `{decl}` states{indentExpr info.type}"
      let g ← goalOf `bridge_refuted decl negated "the negation of a bridge goal" info.type
      return { payload := Json.mkObj [("goal", toString g)], related? := some g }

end TrustAnnotations.Bridge
