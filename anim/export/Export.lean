import Lean

/-!
# The `leanvid-export/1` exporter

Reads the typed manifest `Facts.lean`, elaborates it against the oleans of the current Lake
workspace, and writes one JSON document that `anim/leanvid/schema.json` describes. See `README.md`
for the commands, the dev/release contract and the merge of partial runs.

Everything is read from the environment, never from source text:

* a theorem fact's `statement` is `ppExpr` of the constant's type, its `axioms` are
  `collectAxioms`, and each role value is a closed literal found by following the manifest's path
  through the elaborated statement `Expr`;
* an evaluated fact is the manifest's elaborated term, evaluated (`Meta.evalExpr`) and written
  through the manifest's `Payload` instance; its `type` is read from the term's inferred type.
  In release mode the value is then re-checked by the kernel (`decide +kernel`, else `rfl`) in a
  generated `ReleaseChecks.lean`.

`tier` is computed here from `check` and `axioms`; the manifest has no way to state one.

This file is tooling, not part of the project's proofs: it uses `unsafe` (for `evalExpr`) and
`partial def`, and it needs no Mathlib. Run it from the repository root with
`lake env lean --run anim/export/Export.lean …`.
-/

open Lean Meta Elab

namespace LeanVid.Exporter

def schemaName : String := "leanvid-export/1"

/-! ### Small IO helpers -/

/-- Run a command, returning its exit code and trimmed standard output. -/
def run (cmd : String) (args : Array String) (cwd : Option System.FilePath := none) :
    IO (UInt32 × String) := do
  let out ← IO.Process.output { cmd, args, cwd }
  return (out.exitCode, out.stdout.trimAscii.toString)

def runOk (cmd : String) (args : Array String) : IO String := do
  let (code, out) ← run cmd args
  unless code == 0 do throw <| IO.userError s!"`{cmd} {" ".intercalate args.toList}` exited {code}"
  return out

/-- Like `runOk`, but `none` when the command fails (no git, not a repository, …). -/
def runOpt (cmd : String) (args : Array String) : IO (Option String) := do
  try
    let (code, out) ← run cmd args
    return if code == 0 then some out else none
  catch _ => return none

/-! ### Mirrors of the manifest's types -/

inductive Step where
  | arg (i : Nat) | rhs | lhs | body

/-- The manifest's `LeanVid.Project`, read back. -/
structure ProjectCfg where
  roots : List Name
  leanPaths : List String
  opens : List Name
  releaseGroups : List String
  releaseImports : List Name
  guards : List (String × String)

/-- The natural number a literal denotes: a raw literal or `OfNat.ofNat _ n _`. -/
def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => match n.consumeMData with
      | .lit (.natVal k) => some k
      | _ => none
    | _ => none

def strLit (e : Expr) : MetaM String := do
  match (← whnf (← instantiateMVars e)).consumeMData with
  | .lit (.strVal s) => return s
  | e => throwError "expected a string literal in the manifest, got {e}"

/-- The elements of a list-valued manifest term. -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return #[h] ++ (← listElems t)
  | (``List.nil, #[_]) => return #[]
  | _ => throwError "expected a list literal in the manifest, got {e}"

def decodeStep (e : Expr) : MetaM Step := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (`LeanVid.Step.arg, #[i]) =>
    match natLit? (← whnf i) with
    | some k => return .arg k
    | none => throwError "Step.arg needs a numeral, got {i}"
  | (`LeanVid.Step.rhs, _) => return .rhs
  | (`LeanVid.Step.lhs, _) => return .lhs
  | (`LeanVid.Step.body, _) => return .body
  | _ => throwError "not a Step: {e}"

/-- Read `LeanVid.project` out of the elaborated manifest. -/
unsafe def readProject : MetaM ProjectCfg := do
  unless (← getEnv).contains `LeanVid.project do
    throwError "the manifest defines no `LeanVid.project`"
  let p := mkConst `LeanVid.project
  let field (f : Name) : Expr := mkApp (mkConst (`LeanVid.Project ++ f)) p
  let listOf (t : Expr) := mkApp (mkConst ``List [.zero]) t
  let nameT := mkConst ``Name
  let strT := mkConst ``String
  let pairT := mkApp2 (mkConst ``Prod [.zero, .zero]) strT strT
  return {
    roots := ← evalExpr (List Name) (listOf nameT) (field `roots)
    leanPaths := ← evalExpr (List String) (listOf strT) (field `leanPaths)
    opens := ← evalExpr (List Name) (listOf nameT) (field `opens)
    releaseGroups := ← evalExpr (List String) (listOf strT) (field `releaseGroups)
    releaseImports := ← evalExpr (List Name) (listOf nameT) (field `releaseImports)
    guards := ← evalExpr (List (String × String)) (listOf pairT) (field `guards) }

/-! ### Reading values out of `Expr`s -/

/-- The export's type string of a Lean type, read structurally. The grammar is closed:
`Nat | Int | Bool | Char | String | UInt64 | Fin N | List T | Option T | Finset T | T × T`. -/
partial def typeStr (t : Expr) : MetaM String := do
  let t ← instantiateMVars t
  let paren (s : String) := if s.contains ' ' then s!"({s})" else s
  match t.consumeMData.getAppFnArgs with
  | (``Nat, #[]) => return "Nat"
  | (``Int, #[]) => return "Int"
  | (``Bool, #[]) => return "Bool"
  | (``Char, #[]) => return "Char"
  | (``String, #[]) => return "String"
  | (``UInt64, #[]) => return "UInt64"
  | (``Fin, #[n]) =>
    match natLit? (← whnf n) with
    | some k => return s!"Fin {k}"
    | none => throwError "Fin with a non-literal bound: {t}"
  | (``List, #[a]) => return s!"List {paren (← typeStr a)}"
  | (``Option, #[a]) => return s!"Option {paren (← typeStr a)}"
  | (`Finset, #[a]) => return s!"Finset {paren (← typeStr a)}"
  | (``Prod, #[a, b]) => return s!"{paren (← typeStr a)} × {paren (← typeStr b)}"
  | _ => throwError "unsupported value type {t}"

/-- The payload of a closed literal, read structurally (no evaluation, no string parsing). -/
partial def litPayload (e : Expr) : MetaM Json := do
  let e := e.consumeMData
  if let some n := natLit? e then return .str (toString n)
  match e.getAppFnArgs with
  | (``Bool.true, #[]) => return .bool true
  | (``Bool.false, #[]) => return .bool false
  | (``Prod.mk, #[_, _, a, b]) => return .arr #[← litPayload a, ← litPayload b]
  | (``Option.some, #[_, a]) => litPayload a
  | (``Option.none, #[_]) => return .null
  | (``List.nil, #[_]) => return .arr #[]
  | (``List.cons, #[_, h, t]) =>
    match ← litPayload t with
    | .arr xs => return .arr (#[← litPayload h] ++ xs)
    | _ => throwError "malformed list literal {e}"
  | (``Char.ofNat, #[n]) =>
    match natLit? n with
    | some k => return .str (Char.ofNat k).toString
    | none => throwError "Char.ofNat of a non-literal {e}"
  | _ => throwError "role value is not a closed literal: {e}"

/-- Follow a role path through a statement, after stripping its leading binders. -/
def follow (stmt : Expr) (path : List Step) : MetaM Expr := do
  let mut e := stmt.consumeMData
  while e.isForall do
    e := e.bindingBody!.consumeMData
  for s in path do
    let args := e.getAppArgs
    e ← match s with
      | .body => match e with
        | .lam _ _ b _ | .forallE _ _ b _ => pure b
        | _ => throwError "path step `body` at a non-binder {e}"
      | .rhs => if h : 0 < args.size then pure args[args.size - 1] else
          throwError "path step `rhs` at a non-application {e}"
      | .lhs => if h : 1 < args.size then pure args[args.size - 2] else
          throwError "path step `lhs` at an application with fewer than two arguments {e}"
      | .arg i => if h : i < args.size then pure args[i] else
          throwError "path step `arg {i}` out of range at {e}"
    e := e.consumeMData
  if e.hasLooseBVars then
    throwError "role value mentions a bound variable: {e}"
  return e

/-- `{"type": …, "dec": …}` for a closed literal. -/
def literalValue (e : Expr) : MetaM Json := do
  return Json.mkObj [("type", .str (← typeStr (← inferType e))), ("dec", ← litPayload e)]

/-! ### Provenance helpers -/

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- An axiom that trusts compiled code: the per-use axiom `native_decide` mints in recent Lean
(`<decl>._native.native_decide.ax_<i>_<j>`), or the older global `Lean.ofReduceBool` /
`Lean.trustCompiler`. -/
def isNativeAxiom (n : Name) : Bool :=
  (n.toString.splitOn "._native.native_decide.ax_").length > 1 ||
    n == `Lean.ofReduceBool || n == `Lean.trustCompiler

/-- `tier`, computed: `K` (standard axioms only), `N` (standard plus native-code axioms),
`unchecked` (not checked at all: `eval`, `cached`, `stub`), `other` (any further axiom, such as
`sorryAx`, which release refuses). -/
def tierOf (check : String) (axioms : Array Name) : String :=
  if check == "eval" || check == "cached" || check == "stub" then "unchecked"
  else
    let extra := axioms.filter (· ∉ standardAxioms)
    if extra.isEmpty then "K"
    else if extra.all isNativeAxiom then "N"
    else "other"

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/-- Whether Lake considers `m` (and so everything it imports) up to date. Cached per module. A
module outside the project's roots (core, Std, a pinned dependency) is fixed by `lean-toolchain`
and `lake-manifest.json`, and counts as fresh. -/
def oleanFresh (roots : List Name) (cache : IO.Ref (Std.HashMap Name Bool)) (m : Name) :
    IO Bool := do
  unless roots.contains m.getRoot do return true
  if let some b := (← cache.get)[m]? then return b
  let (code, _) ← run "lake" #["build", "--no-build", m.toString]
  let b := code == 0
  cache.modify (·.insert m b)
  return b

/-- For an evaluated term: its "home" constant, the project constant it mentions whose module comes
last in import order (falling back to the head constant), so that `module` names the place where
every ingredient of the value is available. -/
def homeOf (env : Environment) (roots : List Name) (e : Expr) : Option (Name × Name) := Id.run do
  let mut best : Option (Name × Name × Nat) := none
  for c in e.getUsedConstants do
    let some idx := env.getModuleIdxFor? c | continue
    let some m := env.header.moduleNames[idx.toNat]? | continue
    unless roots.contains m.getRoot do continue
    match best with
    | some (_, _, i) => if idx.toNat > i then best := some (c, m, idx.toNat)
    | none => best := some (c, m, idx.toNat)
  match best with
  | some (c, m, _) => return some (c, m)
  | none =>
    let some c := e.getAppFn.constName? | return none
    let some m := moduleOf env c | return none
    return some (c, m)

/-! ### Building fact records -/

/-- What a release run accumulates: the environment the checks are added to (it grows by one
declaration per check), the text of `ReleaseChecks.lean`, and the options both are elaborated with. -/
structure ReleaseState where
  env : IO.Ref Environment
  chunks : IO.Ref (Array String)
  opts : Options

structure Ctx where
  env : Environment
  project : ProjectCfg
  fresh : IO.Ref (Std.HashMap Name Bool)
  /-- `some` in release mode: evaluated facts are then kernel-checked. -/
  release : Option ReleaseState := none

def ppStr (e : Expr) : MetaM String := return toString (← ppExpr e)

def jsonNames (ns : Array Name) : Json := .arr (ns.map fun n => .str n.toString)

def record (fields : List (String × Json)) : Json := Json.mkObj fields

def strList (e : Expr) : MetaM Json := do
  return .arr (← (← listElems e).mapM fun s => return Json.str (← strLit s))

/-! ### Release: one kernel check per evaluated value -/

/-- Pretty-printer options for terms written into `ReleaseChecks.lean`: full names (no `open`
needed), binder types, proofs and coercions spelled out, no field notation, no elision. A term that
still fails to round-trip fails the in-process check or the independent re-run, never silently. -/
def ppRoundTrip (o : Options) : Options :=
  let o := o.setBool `pp.fullNames true
  let o := o.setBool `pp.funBinderTypes true
  let o := o.setBool `pp.proofs true
  let o := o.setBool `pp.coercions false
  let o := o.setBool `pp.fieldNotation false
  let o := o.setBool `pp.deepTerms true
  let o := o.set `pp.maxSteps (100000000 : Nat)
  o

/-- One line of Lean source for `e`, printed with `ppRoundTrip`. -/
def ppLine (e : Expr) : MetaM String := do
  let f ← withOptions ppRoundTrip (ppExpr e)
  return f.pretty 1000000000

/-- Lean source for the value `j` (a payload) of type `t`, built structurally from the type. -/
partial def valueSrc (t : Expr) (j : Json) : MetaM String := do
  let t ← whnfR (← instantiateMVars t)
  let bad : MetaM String := throwError "payload {j.compress} does not fit the type {t}"
  match t.consumeMData.getAppFnArgs with
  | (``Nat, #[]) | (``UInt64, #[]) | (``Fin, #[_]) =>
    match j with
    | .str s => if s.all Char.isDigit && !s.isEmpty then return s else bad
    | _ => bad
  | (``Int, #[]) =>
    match j with
    | .str s => return if s.startsWith "-" then s!"({s})" else s
    | _ => bad
  | (``Bool, #[]) =>
    match j with
    | .bool true => return "true"
    | .bool false => return "false"
    | _ => bad
  | (``Char, #[]) =>
    match j with
    | .str s => match s.toList with
      | [c] => return c.quote
      | _ => bad
    | _ => bad
  | (``String, #[]) =>
    match j with
    | .str s => return s.quote
    | _ => bad
  | (``List, #[a]) =>
    match j with
    | .arr xs => return "[" ++ ", ".intercalate (← xs.toList.mapM (valueSrc a)) ++ "]"
    | _ => bad
  | (`Finset, #[a]) =>
    match j with
    | .arr #[] => return "∅"
    | .arr xs => return "{" ++ ", ".intercalate (← xs.toList.mapM (valueSrc a)) ++ "}"
    | _ => bad
  | (``Option, #[a]) =>
    match j with
    | .null => return "none"
    | j => return s!"(some {← valueSrc a j})"
  | (``Prod, #[a, b]) =>
    match j with
    | .arr #[x, y] => return s!"({← valueSrc a x}, {← valueSrc b y})"
    | _ => bad
  | _ => throwError "no source form for values of type {t}"

/-- The check declaration's name for a fact key: `LeanVidRelease.fact_<key>`, dots as `_`. -/
def checkDeclName (key : String) : Name :=
  `LeanVidRelease ++ Name.mkSimple ("fact_" ++ key.replace "." "_")

/-- Elaborate Lean commands `src` on top of `env`. Returns the new environment and the messages. -/
def elabSnippet (env : Environment) (opts : Options) (src : String) :
    IO (Environment × MessageLog) := do
  let inputCtx := Parser.mkInputContext src "<release-check>"
  let s ← Elab.IO.processCommands inputCtx {} (Command.mkState env {} opts)
  return (s.commandState.env, s.commandState.messages)

/-- The text of each message, without position (what `#guard_msgs` compares against). -/
def messageTexts (msgs : MessageLog) : IO (Array String) :=
  msgs.toList.toArray.mapM fun m => m.data.toString

def errorsOf (msgs : MessageLog) : IO String := do
  let mut out := ""
  for m in msgs.toList do
    if m.severity == .error then out := out ++ (← m.toString)
  return out

/-- `#guard_msgs in #print axioms <decl>` with the message the current environment prints, so the
independent re-run of the file fails if the axioms change. -/
def axiomsPin (rs : ReleaseState) (decl : Name) : IO String := do
  let (_, msgs) ← elabSnippet (← rs.env.get) rs.opts s!"#print axioms {decl}"
  if msgs.hasErrors then
    throw <| IO.userError s!"#print axioms {decl} failed:\n{← errorsOf msgs}"
  let texts ← messageTexts msgs
  let some t := texts[0]? | throw <| IO.userError s!"#print axioms {decl} printed nothing"
  if texts.size != 1 || (t.splitOn "-/").length > 1 then
    throw <| IO.userError s!"#print axioms {decl}: unexpected output {texts}"
  return s!"/-- info: {t} -/\n#guard_msgs in\n#print axioms {decl}\n"

/-- Kernel-check one evaluated value: add `theorem LeanVidRelease.fact_<key> : <expr> = <value>` by
`decide +kernel`, falling back to `rfl`, in process; keep the declaration and its source. Returns
the method, the declaration and its axioms. -/
def kernelCheck (rs : ReleaseState) (key : String) (e ty : Expr) (payload : Json) :
    MetaM (String × Name × Array Name) := do
  let decl := checkDeclName key
  let stmt := s!"({← ppLine e}) = ({← valueSrc ty payload} : {← ppLine ty})"
  let env0 ← rs.env.get
  if env0.contains decl then throwError "two facts map to the check declaration {decl}"
  let mut failures := ""
  for method in ["decide +kernel", "rfl"] do
    let src := s!"theorem {decl} :\n    {stmt} := by\n  {method}\n"
    let t0 ← IO.monoMsNow
    let (env1, msgs) ← elabSnippet env0 rs.opts src
    let ms := (← IO.monoMsNow) - t0
    if msgs.hasErrors || !env1.contains decl then
      failures := failures ++ s!"[{method}] " ++ (← errorsOf msgs)
      continue
    rs.env.set env1
    let axioms ← withEnv env1 do return (← collectAxioms decl).qsort Name.lt
    let pin ← axiomsPin rs decl
    rs.chunks.modify (·.push s!"-- {key}: {ms} ms\n{src}\n{pin}")
    if ms > 120000 then
      IO.eprintln s!"leanvid-export: kernel check of {key} took {ms} ms (over 2 min)"
    return (method, decl, axioms)
  throwError "kernel check of {key} failed by every method:\n{stmt}\n{failures}"

/-- A theorem fact: statement, axioms and roles, all read from the environment. -/
unsafe def thmFact (c : Ctx) (key : String) (declE rolesE conceptsE : Expr) : MetaM Json := do
  let t0 ← IO.monoMsNow
  let n ← evalExpr Name (mkConst ``Name) declE
  let some ci := c.env.find? n | throwError "declaration {n} is absent from the environment"
  let statement ← ppStr ci.type
  let axioms := (← collectAxioms n).qsort Name.lt
  let mut roles : Array (String × Json) := #[]
  for r in ← listElems rolesE do
    let r ← whnf r
    let #[nameE, pathE] := r.getAppArgs | throwError "not a Role: {r}"
    let path ← (← listElems pathE).toList.mapM decodeStep
    let leaf ← follow ci.type path
    roles := roles.push (← strLit nameE, ← literalValue leaf)
  let m := (moduleOf c.env n).getD .anonymous
  let fresh ← c.fresh |> (oleanFresh c.project.roots · m)
  let check := "theorem"
  -- An N fact's axioms are pinned again in the checks file.
  if let some rs := c.release then
    if tierOf check axioms == "N" then
      let pin ← axiomsPin rs n
      rs.chunks.modify (·.push s!"-- {key}: the N theorem's axioms\n{pin}")
  return record [
    ("key", .str key), ("provenance", "theorem-role"), ("decl", .str n.toString),
    ("roles", Json.mkObj roles.toList), ("expr", .null), ("statement", .str statement),
    ("value", .null), ("check", .str check), ("method", "statement-literal"),
    ("check_decl", .null), ("axioms", jsonNames axioms), ("tier", .str (tierOf check axioms)),
    ("module", .str m.toString), ("olean_fresh", .bool fresh),
    ("elapsed_ms", .num ((← IO.monoMsNow) - t0 : Nat)), ("concepts", ← strList conceptsE)]

/-- An evaluated or input fact: the manifest's term, evaluated (and kernel-checked in release). -/
unsafe def evalFact (c : Ctx) (provenance key : String) (α inst e : Expr) (concepts : Json) :
    MetaM Json := do
  let t0 ← IO.monoMsNow
  let ty ← typeStr (← inferType e)
  let payload ← evalExpr Json (mkConst ``Json)
    (mkApp3 (mkConst `LeanVid.Payload.payload) α inst e)
  if let some (_, why) := c.project.guards.find? (·.1 == key) then
    unless payload == .bool true do
      throwError "guard fact {key} evaluated to {payload.compress}, not true: {why}"
  let (decl, m) := (homeOf c.env c.project.roots e).getD (.anonymous, .anonymous)
  let fresh ← c.fresh |> (oleanFresh c.project.roots · m)
  let mut check := "eval"
  let mut method := "evalExpr"
  let mut checkDecl := Json.null
  let mut axiomsJ := Json.null
  let mut axs : Array Name := #[]
  if let some rs := c.release then
    let (m', d, a) ← kernelCheck rs key e (← inferType e) payload
    check := "kernel"; method := m'; checkDecl := .str d.toString; axiomsJ := jsonNames a; axs := a
  return record [
    ("key", .str key), ("provenance", .str provenance), ("decl", .str decl.toString),
    ("roles", .null), ("expr", .str (← ppStr e)), ("statement", .null),
    ("value", Json.mkObj [("type", .str ty), ("dec", payload)]), ("check", .str check),
    ("method", .str method), ("check_decl", checkDecl), ("axioms", axiomsJ),
    ("tier", .str (tierOf check axs)), ("module", .str m.toString),
    ("olean_fresh", .bool fresh), ("elapsed_ms", .num ((← IO.monoMsNow) - t0 : Nat)),
    ("concepts", concepts)]

/-- Expand and export one manifest entry. -/
unsafe def exportEntry (c : Ctx) (entry : Expr) : MetaM (Array Json) := do
  let entry ← whnf entry
  match entry.getAppFnArgs with
  | (`LeanVid.Fact.thm, #[key, decl, roles, concepts]) =>
    return #[← thmFact c (← strLit key) decl roles concepts]
  | (`LeanVid.Fact.eval, #[key, α, inst, e, concepts]) =>
    return #[← evalFact c "evaluation" (← strLit key) α inst e (← strList concepts)]
  | (`LeanVid.Fact.input, #[key, α, inst, e, concepts]) =>
    return #[← evalFact c "input" (← strLit key) α inst e (← strList concepts)]
  | (`LeanVid.Fact.table, #[pfx, w, namesE, concepts]) =>
    let pfx ← strLit pfx
    let names ← (← listElems namesE).mapM strLit
    for n in names do
      unless !n.isEmpty && n.all (fun ch => ch.isAlphanum || ch == '_') do
        throwError "table {pfx}: name {n.quote} is not an identifier"
    let concepts ← strList concepts
    let natTy := mkConst ``Nat
    let inst ← synthInstance (mkApp (mkConst `LeanVid.Payload) natTy)
    let mut out := #[]
    for i in [0:names.size] do
      for j in [0:names.size] do
        let key := s!"{pfx}.{names[i]!}.{names[j]!}"
        out := out.push (← evalFact c "input" key natTy inst (mkApp2 w (mkNatLit i) (mkNatLit j))
          concepts)
    return out
  | _ => throwError "not a manifest entry: {entry}"

/-! ### Elaborating the manifest -/

/-- Elaborate `Facts.lean` with its own header plus `extra` imports, failing on any error. Returns
the environment and the full import list (for the checks file's header). -/
def elabManifest (path : System.FilePath) (extra : Array Name) (opts : Options) :
    IO (Environment × Array Name) := do
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let imports := Elab.headerToImports header ++ extra.map fun m => { module := m }
  let env ← importModules imports opts (trustLevel := 1024) (loadExts := true)
  let env := env.setMainModule `LeanVidFacts
  let s ← Elab.IO.processCommands inputCtx parserState (Command.mkState env messages opts)
  let msgs := s.commandState.messages
  for msg in msgs.toList do
    IO.eprint (← msg.toString)
  if msgs.hasErrors then
    throw <| IO.userError s!"{path} failed to elaborate"
  return (s.commandState.env, imports.map (·.module))

/-! ### Top level -/

structure Cfg where
  facts : System.FilePath := "anim/export/Facts.lean"
  groups : Array String := #[]
  imports : Array Name := #[]
  out : Option System.FilePath := none
  label : String := "local"
  mode : String := "dev"
  inputs : Array System.FilePath := #[]

partial def parseArgs (cfg : Cfg) : List String → Except String Cfg
  | [] => .ok cfg
  | "--facts" :: p :: rest => parseArgs { cfg with facts := p } rest
  | "--group" :: g :: rest => parseArgs { cfg with groups := cfg.groups.push g } rest
  | "--import" :: m :: rest => parseArgs { cfg with imports := cfg.imports.push m.toName } rest
  | "--out" :: p :: rest => parseArgs { cfg with out := some p } rest
  | "--label" :: l :: rest => parseArgs { cfg with label := l } rest
  | "--mode" :: m :: rest => parseArgs { cfg with mode := m } rest
  | a :: rest =>
    if a.startsWith "--" then .error s!"unknown or incomplete option {a}"
    else parseArgs { cfg with inputs := cfg.inputs.push a } rest

def writeJson (out : Option System.FilePath) (j : Json) : IO Unit := do
  let s := j.pretty ++ "\n"
  match out with
  | some p =>
    if let some d := p.parent then
      if !d.toString.isEmpty then IO.FS.createDirAll d
    IO.FS.writeFile p s
  | none => IO.print s

/-- Mathlib's pinned revision from `lake-manifest.json`, or null (no Mathlib, no manifest). -/
def mathlibRev : IO Json := do
  try
    let some m := (Json.parse (← IO.FS.readFile "lake-manifest.json")).toOption | return .null
    let some pkgs := (m.getObjValD "packages").getArr?.toOption | return .null
    for p in pkgs do
      if p.getObjValD "name" == "mathlib" then return p.getObjValD "rev"
    return .null
  catch _ => return .null

def zeroSha : String := "".pushn '0' 40

/-- One export run: elaborate the manifest, export the requested groups, write a part. -/
unsafe def exportCmd (cfg : Cfg) : IO UInt32 := do
  let release ← match cfg.mode with
    | "dev" => pure false
    | "release" => pure true
    | m => throw <| IO.userError s!"--mode must be dev or release, not {m}"
  if cfg.groups.isEmpty then throw <| IO.userError "give at least one --group"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts : Options := {}
  let (env, headerImports) ← elabManifest cfg.facts cfg.imports opts
  let fresh ← IO.mkRef ({} : Std.HashMap Name Bool)
  let ctxCore0 : Core.Context := {
    fileName := "<leanvid-export>", fileMap := default, options := opts, maxHeartbeats := 0 }
  let (project, _) ← MetaM.toIO (ctxCore := ctxCore0) (sCore := { env }) readProject
  if release then
    let missingG := project.releaseGroups.filter (!cfg.groups.contains ·)
    let missingI := project.releaseImports.filter (!cfg.imports.contains ·)
    unless missingG.isEmpty && missingI.isEmpty do
      throw <| IO.userError s!"a release export is one run of every release group with every \
        release import (LeanVid.project); missing groups {missingG}, imports {missingI}"
  let exportDir := cfg.facts.parent.getD "."
  let checksPath := exportDir / "ReleaseChecks.lean"
  let rs? ← if release then do
      let checkOpts : Options := (opts.setBool `Elab.async false).set `maxHeartbeats (0 : Nat)
      pure (some ({ env := ← IO.mkRef env, chunks := ← IO.mkRef #[], opts := checkOpts } :
        ReleaseState))
    else pure none
  let c : Ctx := { env, project, fresh, release := rs? }
  let ctxCore : Core.Context := { ctxCore0 with
    openDecls := project.opens.map (OpenDecl.simple · []) }
  let facts ← Prod.fst <$> (MetaM.toIO (ctxCore := ctxCore) (sCore := { env }) do
    let mut facts := #[]
    for g in cfg.groups do
      let n := `LeanVid.Facts ++ g.toName
      unless env.contains n do
        throwError "group `{g}` was not elaborated: no constant {n} (missing an --import?)"
      for entry in ← listElems (mkConst n) do
        try facts := facts ++ (← exportEntry c entry)
        catch e => throwError "exporting an entry of group `{g}`: {e.toMessageData}"
    return facts)
  let mut seen : Std.HashSet String := {}
  for f in facts do
    let s := (f.getObjValD "key").compress
    if seen.contains s then throw <| IO.userError s!"duplicate fact key {s}"
    seen := seen.insert s
  -- Top-level provenance. Without git (dev only), `lean_rev` is zeros and the tree counts as dirty.
  let paths := project.leanPaths.toArray
  let leanRev := (← runOpt "git" (#["log", "-1", "--format=%H", "--"] ++ paths)).getD ""
  let leanRev := if leanRev.length == 40 then leanRev else zeroSha
  let headRev := (← runOpt "git" #["rev-parse", "HEAD"]).getD zeroSha
  let dirty := match ← runOpt "git" (#["status", "--porcelain", "--"] ++ paths) with
    | some s => !s.isEmpty
    | none => true
  let toolchain := (← IO.FS.readFile "lean-toolchain").trimAscii.toString
  let exporterRev := "+".intercalate
    ((← runOk "git" #["hash-object", (exportDir / "Export.lean").toString,
      cfg.facts.toString]).splitOn "\n")
  let importsFresh : Json ←
    if cfg.imports.isEmpty then pure .null
    else do
      let mut ok := true
      for m in cfg.imports do
        let (code, _) ← run "lake" #["build", "--no-build", m.toString]
        ok := ok && code == 0
      pure (.bool ok)
  -- Release: apply the release rules first (so a refused run writes nothing), then write the checks
  -- file and re-run it independently.
  if rs?.isSome then
    let mut offenders : Array String := #[]
    if dirty then offenders := offenders.push "lean_dirty (uncommitted Lean changes, or no git)"
    if leanRev == zeroSha then offenders := offenders.push "no git revision for the Lean sources"
    if importsFresh == .bool false then
      offenders := offenders.push "an --import module is not up to date (lake build it)"
    for f in facts do
      let k := (f.getObjValD "key").compress
      let chk := f.getObjValD "check"
      let tier := f.getObjValD "tier"
      unless chk == .str "theorem" || chk == .str "kernel" do
        offenders := offenders.push s!"{k} has check {chk.compress}"
      unless tier == .str "K" || tier == .str "N" do
        offenders := offenders.push s!"{k} has tier {tier.compress}"
      unless f.getObjValD "olean_fresh" == .bool true do
        offenders := offenders.push s!"{k} comes from a stale olean"
    unless offenders.isEmpty do
      throw <| IO.userError s!"release refused ({offenders.size}):\n{"\n".intercalate offenders.toList}"
  let mut checksSha := Json.null
  if let some rs := rs? then
    let importLines := "".intercalate (headerImports.toList.map fun m => s!"import {m}\n")
    let header := "-- Generated by `anim/export/Export.lean export --mode release`. Do not edit;\n\
      -- regenerate with a release export (anim/export/README.md, \"Release mode\").\n" ++
      importLines ++ "\n\
      /-!\n# Release kernel checks\n\n\
      One theorem per evaluated fact of `anim/data/export.json`: the manifest's term, printed \
      back as\nLean, equals the exported value, checked by the kernel (`decide +kernel`, else \
      `rfl`). Each is\nfollowed by a pin of its axioms, and each `N` theorem fact's axioms are \
      pinned again. The time\nafter each key is the in-process elaboration on the exporting \
      machine.\n-/\n\n\
      set_option maxHeartbeats 0\n\n\
      namespace LeanVid\n\
      /-- As in `Facts.lean`: `n`, tagged with the proof it was read from. -/\n\
      def ofStatement {P : Prop} (_h : P) (n : Nat) : Nat := n\n\
      end LeanVid\n\n"
    let body := "\n".intercalate (← rs.chunks.get).toList
    IO.FS.writeFile checksPath (header ++ body)
    IO.eprintln s!"leanvid-export: wrote {checksPath} ({(← rs.chunks.get).size} checks and pins); \
      re-running it with `lake env lean`"
    let t0 ← IO.monoMsNow
    let out ← IO.Process.output { cmd := "lake", args := #["env", "lean", checksPath.toString] }
    unless out.exitCode == 0 do
      throw <| IO.userError s!"release: {checksPath} failed to elaborate:\n{out.stdout}\n{out.stderr}"
    IO.eprintln s!"leanvid-export: {checksPath} re-checked in {(← IO.monoMsNow) - t0} ms"
    checksSha := .str (← runOk "git" #["hash-object", checksPath.toString])
  let generatedAt ← runOk "date" #["-u", "+%Y-%m-%dT%H:%M:%SZ"]
  let part := record [
    ("label", .str cfg.label), ("groups", .arr (cfg.groups.map .str)),
    ("imports", jsonNames cfg.imports), ("lean_rev", .str leanRev), ("head_rev", .str headRev),
    ("lean_dirty", .bool dirty), ("toolchain", .str toolchain),
    ("imports_fresh", importsFresh), ("generated_at", .str generatedAt)]
  writeJson cfg.out <| record [
    ("schema", .str schemaName), ("mode", .str cfg.mode), ("lean_rev", .str leanRev),
    ("lean_dirty", .bool dirty), ("toolchain", .str toolchain), ("mathlib_rev", ← mathlibRev),
    ("imports_fresh", importsFresh), ("exporter_rev", .str exporterRev),
    ("checks_sha", checksSha), ("generated_at", .str generatedAt), ("parts", .arr #[part]),
    ("facts", .arr facts)]
  let count (t : String) := (facts.filter (·.getObjValD "tier" == .str t)).size
  IO.eprintln s!"leanvid-export: {cfg.mode}: {facts.size} facts from groups {cfg.groups.toList} \
    (tiers: {count "K"} K, {count "N"} N, {count "unchecked"} unchecked, {count "other"} other)"
  return 0

/-- Merge partial dev runs into one document. The parts must agree on the schema, mode, Lean
revision, toolchain, mathlib and exporter; fact keys must be disjoint. -/
def mergeCmd (cfg : Cfg) : IO UInt32 := do
  if cfg.inputs.size < 1 then throw <| IO.userError "merge needs input files"
  let docs ← cfg.inputs.mapM fun p => do
    match Json.parse (← IO.FS.readFile p) with
    | .ok j => pure j
    | .error e => throw <| IO.userError s!"{p}: {e}"
  let first := docs[0]!
  let same (field : String) : IO Json := do
    let v := first.getObjValD field
    for d in docs do
      unless d.getObjValD field == v do
        throw <| IO.userError s!"parts disagree on `{field}`: {v.compress} vs {(d.getObjValD field).compress}"
    return v
  let schema ← same "schema"
  let mode ← same "mode"
  if mode == .str "release" then
    throw <| IO.userError "a release export is one run; there is no release merge"
  let leanRev ← same "lean_rev"
  let toolchain ← same "toolchain"
  let mathlib ← same "mathlib_rev"
  let exporter ← same "exporter_rev"
  let checksSha ← same "checks_sha"
  let dirty := docs.any fun d => d.getObjValD "lean_dirty" == .bool true
  let fresh := docs.map (·.getObjValD "imports_fresh")
  let importsFresh : Json :=
    if fresh.contains (.bool false) then .bool false
    else if fresh.contains (.bool true) then .bool true
    else .null
  let mut facts : Array Json := #[]
  let mut parts : Array Json := #[]
  let mut seen : Std.HashSet String := {}
  for d in docs do
    for p in (d.getObjValD "parts").getArr?.toOption.getD #[] do
      parts := parts.push p
    for f in (d.getObjValD "facts").getArr?.toOption.getD #[] do
      let k := (f.getObjValD "key").getStr?.toOption.getD ""
      if seen.contains k then throw <| IO.userError s!"fact key {k} appears in two parts"
      seen := seen.insert k
      facts := facts.push f
  let generatedAt ← runOk "date" #["-u", "+%Y-%m-%dT%H:%M:%SZ"]
  writeJson cfg.out <| record [
    ("schema", schema), ("mode", mode), ("lean_rev", leanRev), ("lean_dirty", .bool dirty),
    ("toolchain", toolchain), ("mathlib_rev", mathlib), ("imports_fresh", importsFresh),
    ("exporter_rev", exporter), ("checks_sha", checksSha), ("generated_at", .str generatedAt),
    ("parts", .arr parts), ("facts", .arr facts)]
  IO.eprintln s!"leanvid-export: merged {facts.size} facts from {docs.size} parts"
  return 0

end LeanVid.Exporter

open LeanVid.Exporter in
unsafe def main (args : List String) : IO UInt32 := do
  let usage := "usage: export --group G [--group G'] [--import M] [--facts PATH] [--label L] \
    [--mode dev|release] [--out PATH]\n       merge --out PATH PART.json PART.json …"
  match args with
  | "export" :: rest | "merge" :: rest =>
    match parseArgs {} rest with
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
    | .ok cfg =>
      try
        if args.head! == "export" then exportCmd cfg else mergeCmd cfg
      catch e =>
        IO.eprintln s!"leanvid-export: {e}"
        return (1 : UInt32)
  | _ => IO.eprintln usage; return 2
