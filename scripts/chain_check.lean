import QEG
open Lean Meta

/-! Chain check of the F rows (2/1/2027). For every F row of the paper audits, each Lean theorem
named in it is classified:
* `anchored`: a binder's type mentions the single-substrate structure (`World`, `SingleSubstrate`,
  `PhaseCarrier`, the QEG constants of `N.Principle`), or the statement has no remaining
  propositional hypothesis (an unconditional statement);
* `generic`: otherwise (a mathematical lemma with hypotheses).
A row is anchored when at least one of its theorems is. Unanchored rows rely on the audit text for
the instantiation of their lemmas. -/

def anchorNames : List String := ["QEG.PaperI.World", "QEG.PaperI.World.SingleSubstrate",
  "QEG.Unification.Chain.PhaseCarrier", "QEG.N.Principle", "QEG.Principle.nuQEG",
  "QEG.Principle.gammaQEG", "QEG.Principle.alphaQEG", "QEG.Principle.alphaPrim"]

/-- Realization structures of the principle (listed in `CHAINS.md`): their fields are readings of the
clauses of the single-substrate principle. -/
def realizationTypes : List String := ["CarrierModel", "FlatRealization", "SectionRealization",
  "ScaledRealization", "PrimitiveRealization", "AnalyticRealization", "HistoryRealization",
  "CauchyRealization", "ReturnRealization", "JointRealization", "ProductRealization", "ModeData",
  "TTModeData", "ReturnData", "TTReturnData", "FieldState", "FieldReturn", "FieldClause",
  "BlockReturn", "HistoryReturn", "ChainData", "ChartSection", "ComparisonOperation",
  "PrimitiveOperation", "UnmarkedSection", "JointCarrier", "ChartCarrier", "QEG.PaperI.Carrier"]

def mentionsAnchor (e : Expr) : Bool :=
  e.getUsedConstants.any fun c =>
    anchorNames.any (fun a => c.toString.startsWith a) ||
    realizationTypes.any (fun a => (c.toString.splitOn a).length > 1 &&
      (c.toString.endsWith a || (c.toString.splitOn (a ++ ".")).length > 1))

def isCitedType (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some n => decide ((n.toString.splitOn ".Cited.").length > 1)
  | none => false

def isSide (e : Expr) : MetaM Bool := do
  let fv := (Lean.collectFVars {} e).fvarIds.size
  let e ← whnfR e
  match e.getAppFn.constName? with
  | some n =>
    let s := n.toString
    return fv ≤ 1 && (s == "LT.lt" || s == "LE.le" || s == "Ne" || s == "Not")
  | none => return false

#eval show MetaM Unit from do
  let env ← getEnv
  let txt ← IO.FS.readFile "/tmp/rows.txt"
  let rows := (txt.splitOn "\n").filter (· ≠ "")
  let mut tbl : Std.HashMap String (Array Name) := {}
  let mut wanted : Std.HashSet String := {}
  for r in rows do
    for n in ((r.splitOn "|").getD 2 "").splitOn "," do
      if n ≠ "" then wanted := wanted.insert n
  for (n, ci) in env.constants.toList do
    if !ci.isTheorem then continue
    let s := n.toString
    if s.startsWith "QEG." then
      let parts := s.splitOn "."
      for k in [1:parts.length] do
        let suf := ".".intercalate (parts.drop k)
        if wanted.contains suf then tbl := tbl.insert suf ((tbl.getD suf #[]).push n)
  let h ← IO.FS.Handle.mk "/tmp/chain.txt" IO.FS.Mode.write
  let mut nA := 0
  let mut nU := 0
  for r in rows do
    let parts := r.splitOn "|"
    let names := ((parts.getD 2 "").splitOn ",").filter (· ≠ "")
    let mut anchored := false
    let mut detail : Array String := #[]
    for w in names do
      for n in tbl.getD w #[] do
        let some ci := env.find? n | continue
        let anc := mentionsAnchor ci.type
        let hs ← forallTelescopeReducing ci.type fun xs _ => do
          let mut c := 0
          for x in xs do
            let ld ← x.fvarId!.getDecl
            if ld.binderInfo.isInstImplicit then continue
            let ty ← instantiateMVars ld.type
            if !(← isProp ty) then continue
            if isCitedType ty then continue
            if ← isSide ty then continue
            c := c + 1
          return c
        if anc || hs == 0 then anchored := true
        detail := detail.push s!"{n.toString.drop 4}[{if anc then "A" else ""}{hs}]"
    if anchored then nA := nA + 1 else nU := nU + 1
    h.putStrLn s!"{if anchored then "ANCHORED" else "UNANCHORED"} {parts.getD 0 ""} {parts.getD 1 ""} :: {" ".intercalate detail.toList}"
  IO.println s!"rows {rows.length}: anchored {nA}, unanchored {nU}"
