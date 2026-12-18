import Lean
import Fern.Solver.Data.Mr
import Fern.Solver.Spec

/-!
# The `leanvid-export/1` fact manifest

Every number the video series shows or says comes from one of the entries in the `Facts.*` groups
at the bottom of this file, through `Export.lean` and `anim/data/export.json`. This file is the
*typed* half of that contract:

* A declaration is named with a double backtick, ``` ``MyProject.foo_card ```, which elaborates
  only if the constant exists. A renamed or deleted theorem is a compile error here, not a silent
  gap in the JSON.
* An evaluated term is an ordinary Lean term of a type that has a `Payload` instance, so a term
  that does not type-check, or a type the exporter cannot encode, is also a compile error.

Nothing here states a number. Theorem facts carry only *paths* into their statements (`Role`); the
exporter reads the literal it finds there. Evaluated facts carry only the term; the exporter
evaluates it (and, in release mode, has the kernel re-check it).

The file is plain (non-`module`) Lean. Check it on its own from the repository root with

    lake env lean anim/export/Facts.lean

The file has two parts. **Support** (down to the `ADAPT` banner) is generic: leave it alone. **The
manifest** (the `LeanVid.project` record and the `Facts.*` groups) is yours.
-/

open Lean Elab Command

namespace LeanVid

/-! ## Support (generic; do not edit) -/

/-- Elaborate `cmd` only when module `m` is part of the current import closure. Outside it the
command is parsed but not elaborated, so the names it mentions are not checked, and the exporter
refuses to export the group it defines (the group's constant does not exist). -/
elab "#when_imported " m:ident " in " cmd:command : command => do
  if (← getEnv).getModuleIdx? m.getId |>.isSome then
    elabCommand cmd

/-- The JSON payload of a value. The exporter derives the value's `type` string from the Lean type
itself; this class only fixes how each type's values are written. Naturals, integers and `Fin`
values are **decimal strings** (JavaScript loses integers above 2^53). -/
class Payload (α : Type) where
  payload : α → Json

instance : Payload Nat := ⟨fun n => .str (toString n)⟩
instance : Payload Int := ⟨fun n => .str (toString n)⟩
instance : Payload Bool := ⟨.bool⟩
instance : Payload Char := ⟨fun c => .str c.toString⟩
instance : Payload String := ⟨.str⟩
instance : Payload UInt64 := ⟨fun n => .str (toString n.toNat)⟩
instance {n : Nat} : Payload (Fin n) := ⟨fun i => .str (toString i.val)⟩
instance {α : Type} [Payload α] : Payload (List α) :=
  ⟨fun l => .arr (l.map Payload.payload).toArray⟩
instance {α β : Type} [Payload α] [Payload β] : Payload (α × β) :=
  ⟨fun p => .arr #[Payload.payload p.1, Payload.payload p.2]⟩
instance {α : Type} [Payload α] : Payload (Option α) :=
  ⟨fun | none => .null | some a => Payload.payload a⟩
-- Mathlib projects only: uncomment to export `Finset`s, written in increasing order. (The kernel
-- cannot reduce `Finset.sort`, so a Finset that release must check is better exported as a List.)
-- instance {α : Type} [Payload α] [LinearOrder α] : Payload (Finset α) :=
--   ⟨fun s => .arr ((s.sort (· ≤ ·)).map Payload.payload).toArray⟩

/-- One step of a path into a statement. The exporter first strips the statement's leading `∀`
binders (and hypotheses), then follows the steps through the conclusion as written. -/
inductive Step where
  /-- The `i`-th argument (0-based, implicit and instance arguments included). -/
  | arg (i : Nat)
  /-- The last argument: the right side of `=`, `∧`, `↔`, `≤`, `IsLeast s a`, `some a`, …, and the
  predicate of `∃`/`∃!`. -/
  | rhs
  /-- The second-to-last argument: the left side of `=`, `∧`, `*`, a pair's first component. -/
  | lhs
  /-- The body of a `fun` or `∀` (enter the predicate of `∃`/`∃!`). -/
  | body

/-- A named number inside a statement. The value at the end of `path` must be a closed literal
(numerals, `true`/`false`, pairs, `some`, lists of these); anything else fails the export. -/
structure Role where
  name : String
  path : List Step

/-- A manifest entry. `concepts` is free-form tags that feed the episode descriptions. -/
inductive Fact : Type 1 where
  /-- A theorem (or definition) whose statement is shown, with the numbers read out of it. -/
  | thm (key : String) (decl : Name) (roles : List Role := []) (concepts : List String := [])
  /-- A project term, evaluated by the exporter (plain evaluation in dev, `decide +kernel`/`rfl`
  in release). -/
  | eval (key : String) {α : Type} [Payload α] (expr : α) (concepts : List String := [])
  /-- A raw input (one entry of a data table): the same as `eval`, recorded as `input`. -/
  | input (key : String) {α : Type} [Payload α] (expr : α) (concepts : List String := [])
  /-- A square table of raw inputs, expanded by the exporter into one `input` fact per ordered
  pair of `names`, keyed `<prefix>.<names[i]>.<names[j]>`, with term `w i j`. Names must be
  identifiers (`[A-Za-z0-9_]+`). -/
  | table (keyPrefix : String) (w : Nat → Nat → Nat) (names : List String)
      (concepts : List String := [])

/-- What the exporter needs to know about the project. One value, `LeanVid.project`, below. -/
structure Project where
  /-- The project's top-level module names (`Demo` for `Demo.Basic`, …). An evaluated fact's
  `decl`/`module` is the project constant in its term whose module comes last in import order. -/
  roots : List Name
  /-- Git pathspecs (relative to the repository root) of the Lean sources. Their last commit is the
  export's `lean_rev`; uncommitted changes under them set `lean_dirty`, which release refuses. -/
  leanPaths : List String := [".", ":(exclude)anim"]
  /-- Namespaces opened when statements and terms are printed for display. -/
  opens : List Name := []
  /-- A release export is one run that exports all of these groups… -/
  releaseGroups : List String := ["main"]
  /-- …with all of these modules imported (libraries outside the default build). -/
  releaseImports : List Name := []
  /-- Bool-valued evaluated facts that must be `true`, with the reason. The export fails, in dev
  and release alike, when one is not. -/
  guards : List (String × String) := []

/-- `n`, tagged with the proof `h` whose statement it was read from (by `stmt_nat%`). Evaluates to
`n`; it exists so that the evaluated term names the theorem, which the exporter records as the
fact's `decl` and `module`. -/
def ofStatement {P : Prop} (_h : P) (n : Nat) : Nat := n

/-- `stmt_nat% decl [step, …]` is the natural-number literal found in `decl`'s statement by the
path, with the steps of `Step` (`rhs`, `lhs`, `body`, or a numeral for `arg i`), after the leading
binders are stripped, as the exporter reads roles. It elaborates to `ofStatement decl n`. A path
that does not end at a literal is an elaboration error, so an evaluated term can combine numbers
of a theorem (e.g. a difference of two roles) without any number typed into the manifest. -/
syntax (name := stmtNat) "stmt_nat% " ident " [" (ident <|> num),* "]" : term

@[term_elab stmtNat] def elabStmtNat : Term.TermElab := fun stx _ => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do throwError "stmt_nat%: {n} is universe polymorphic"
  let mut e := ci.type.consumeMData
  while e.isForall do
    e := e.bindingBody!.consumeMData
  for s in stx[3].getSepArgs do
    let args := e.getAppArgs
    e ← match s.isNatLit?, (if s.isIdent then s.getId.toString else "") with
      | some i, _ => if h : i < args.size then pure args[i] else throwError "stmt_nat%: arg {i}"
      | none, "rhs" => if h : 0 < args.size then pure args[args.size - 1] else
          throwError "stmt_nat%: rhs at a non-application {e}"
      | none, "lhs" => if h : 1 < args.size then pure args[args.size - 2] else
          throwError "stmt_nat%: lhs at {e}"
      | none, "body" => match e with
        | .lam _ _ b _ | .forallE _ _ b _ => pure b
        | _ => throwError "stmt_nat%: body at a non-binder {e}"
      | _, _ => throwError "stmt_nat%: unknown step {s}"
    e := e.consumeMData
  let k ← match e with
    | .lit (.natVal k) => pure k
    | _ => match e.getAppFnArgs with
      | (``OfNat.ofNat, #[_, .lit (.natVal k), _]) => pure k
      | _ => throwError "stmt_nat%: the path ends at {e}, not a numeral"
  return mkApp3 (mkConst ``ofStatement) ci.type (mkConst n) (mkNatLit k)

/-! ## Spore: from a keyboard to an optimal layout -/

open Fern.Solver Fern.Solver.Data

def project : Project where
  roots := [`Fern, `FernImpl]
  opens := [`Fern.Solver, `Fern.Ortholinear, `Fern.Solver.Data, `FernImpl]
  leanPaths := ["Fern", "FernImpl", "Fern.lean", "lake-manifest.json", "lean-toolchain", "data/mr.tsv"]

-- Each row holds the two triples in display order and the costs left, right, total.
-- Keep the expressions inline: the release checker imports Fern, not this manifest.
def Facts.main : List Fact := [
  .thm "grid" ``Fern.Ortholinear.grid_card [⟨"size", [.rhs]⟩],
  .thm "distinct" ``Fern.Ortholinear.Layout.usedKeys_card,
  .thm "fingers" ``Fern.Ortholinear.column_count [⟨"count", [.rhs]⟩],
  .thm "regions" ``Fern.Ortholinear.positions_card,
  .thm "pair" ``Fern.Ortholinear.isSFB_iff,
  .thm "possible" ``Fern.Ortholinear.Layout.sfbs_card [⟨"size", [.rhs]⟩],
  .thm "frequency" ``Fern.Ortholinear.Layout.sfbCountIn_eq_sfbWeight,
  .thm "equivalent" ``Fern.Ortholinear.Layout.equivalent_iff_sfbs_eq,
  .thm "pieces" ``Fern.Ortholinear.layoutClassEquiv,
  .thm "remaining" ``Fern.Solver.card_compl_of_card_twelve [⟨"size", [.rhs]⟩],
  .thm "index_split" ``Fern.Solver.indexCostTop_le,
  .thm "triple_min" ``Fern.Solver.bestTriplesRef_isLeast,
  .thm "layouts" ``Fern.Solver.optimumRef_isLeast_layouts,
  .thm "refine" ``Fern.Solver.solve_eq,
  .thm "returned" ``Fern.Solver.solve_isLeast,
  .thm "witness" ``Fern.Solver.Data.mr_upper [⟨"score", [.rhs, .body, .rhs]⟩],
  .eval "row_count" (List.finRange 3).length,
  .eval "width" (List.finRange 10).length,
  .eval "index_keys" (mrPieces.take 2).flatten.length,
  .eval "board" "qwertyuiopasdfghjkl;zxcvbnm,.'",
  .eval "winner" "avhgwmku.xosncytdeir'blfpjq;,z",
  .eval "baseline" (["qaz", "wsx", "edc", "rtfgvb", "yuhjnm", "ik,", "ol.", "p;'"] |>.map
    (fun p => listPieceWeight (fun a b => tableFn mrTable a.val b.val) (p.toList.filterMap keyOf))
    |>.sum),
  .eval "winning_groups" (mrPieces.map (fun g => g.map (fun i => keyChars.getD i.val '?'))),
  .eval "rt_cost" (listPieceWeight (fun a b => tableFn mrTable a.val b.val)
    ("rt".toList.filterMap keyOf)),
  .thm "group_cost" ``Fern.Ortholinear.Layout.sfbWeight_eq_pieceCost,
  .thm "step" ``Fern.Solver.bestTriplesRef_step,
  .eval "splits" (
    let pool := "xbvrs".toList
    let weight := fun a b : Fin 30 => tableFn mrTable a.val b.val
    pool.zipIdx.flatMap fun (b, i) => (pool.drop (i + 1)).map fun c =>
      let left := ['z', b, c]
      let right := "rvsbx".toList.filter fun k => !left.contains k
      let a := listPieceWeight weight (left.filterMap keyOf)
      let d := listPieceWeight weight (right.filterMap keyOf)
      (left ++ right).map Char.toNat ++ [a, d, a + d]),
  .eval "rs_cost" (listPieceWeight (fun a b => tableFn mrTable a.val b.val)
    ("rs".toList.filterMap keyOf)),
  .eval "key_count" ("zxrvsb".toList.filterMap keyOf).length,
  .eval "group_size" ("zxr".toList.filterMap keyOf).length
]

end LeanVid
