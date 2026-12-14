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
  hashes mean the copy is the old version itself. With the library and the bridges in one
  environment, trust-extract's `bridge.restored` facet gives each declaration above a proved goal its
  meaning hash with the goal's declaration keeping its old hash: when that is a review's hash, the
  review can be carried.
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
    -- An old and a new version of different types (arguments added, removed, reordered or retyped, other
    -- universe parameters): no goal can state them equal. That goal is left out, with Lean's error, which
    -- says where they differ; the others are still stated.
    let value? ← tryCatch (some <$> liftTermElabM (goalValue old c)) fun e => do
      logWarning m!"no goal for {c.name}: its old and new versions have different types:{indentD e.toMessageData}"
      pure none
    let some value := value? | continue
    liftCoreM <| addDecl (.defnDecl (mkDefinitionValEx gname info.levelParams (.sort 0) value
      ReducibilityHints.abbrev .safe [gname]))
    let payload := Json.mkObj [("old", toString (old c.name)), ("of", toString c.name),
      ("oldHash", c.oldHash), ("relation", "eq"), ("from", fromJ)]
    liftCoreM <| addEntry { attr := `bridge_goal, decl := gname, payload := payload.compress } gname

attribute [command_elab bridgeImport] elabBridgeImport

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
