import QEG
open Lean Meta

/-- Hypothesis audit of the theorems that carry the F rows of the paper audits (2/1/2027).
For each resolved theorem, lists its explicit or implicit propositional binders, after removing
instance arguments, cited propositions (`QEG.Cited.*`, `*.Cited.*`) and one-variable side conditions. -/
def isCitedType (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some n => decide ((n.toString.splitOn ".Cited.").length > 1)
  | none => false

def isSideCondition (e : Expr) : MetaM Bool := do
  let fv := (Lean.collectFVars {} e).fvarIds.size
  let e ← whnfR e
  match e.getAppFn.constName? with
  | some n =>
    let s := n.toString
    if fv ≤ 1 && (s == "LT.lt" || s == "LE.le" || s == "Ne" || s == "Not") then return true
    return false
  | none => return fv ≤ 1 && e.isArrow

#eval show MetaM Unit from do
  let env ← getEnv
  let txt ← IO.FS.readFile "/tmp/allnames.txt"
  let wanted := (txt.splitOn "\n").filter (· ≠ "")
  let mut tbl : Std.HashMap String (Array Name) := {}
  for (n, ci) in env.constants.toList do
    if !ci.isTheorem then continue
    let s := n.toString
    if s.startsWith "QEG." then
      let parts := s.splitOn "."
      for k in [1:parts.length] do
        let suf := ".".intercalate (parts.drop k)
        if wanted.contains suf then
          tbl := tbl.insert suf ((tbl.getD suf #[]).push n)
  -- constants used by some other QEG declaration (theorem proofs and definitions)
  let mut used : Std.HashSet Name := {}
  for (m, ci) in env.constants.toList do
    if !m.toString.startsWith "QEG." then continue
    if let some v := ci.value? then
      for c in v.getUsedConstants do
        if c != m then used := used.insert c
  let h ← IO.FS.Handle.mk "/tmp/hyps.txt" IO.FS.Mode.write
  let mut seen : Std.HashSet Name := {}
  let mut nthm := 0
  let mut nhyp := 0
  for w in wanted do
    for n in tbl.getD w #[] do
      if seen.contains n then continue
      seen := seen.insert n
      if used.contains n then continue
      nthm := nthm + 1
      let some ci := env.find? n | continue
      let hs ← forallTelescopeReducing ci.type fun xs _ => do
        let mut out : Array String := #[]
        for x in xs do
          let ld ← x.fvarId!.getDecl
          if ld.binderInfo.isInstImplicit then continue
          let ty ← instantiateMVars ld.type
          if !(← isProp ty) then continue
          if isCitedType ty then continue
          if ← isSideCondition ty then continue
          let s ← ppExpr ty
          out := out.push s!"{ld.userName} : {(toString s).replace "\n" " "}"
        return out
      if hs.size > 0 then
        nhyp := nhyp + hs.size
        h.putStrLn s!"## {n}"
        for s in hs do h.putStrLn s!"  {s.take 400}"
  IO.println s!"terminal theorems {nthm}, hypotheses listed: {nhyp}"
