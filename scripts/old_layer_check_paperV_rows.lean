import QEG
open Lean Meta
def usedOf (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value?.map (·.getUsedConstants)).getD #[])

partial def depClosure (env : Environment) (start : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack : List Name := start.toList
  let mut fuel := 10000000
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => fuel := 0
    | n :: rest =>
      stack := rest
      if !seen.contains n then
        seen := seen.insert n
        if let some ci := env.find? n then
          for m in usedOf ci do
            if !seen.contains m then stack := m :: stack
  return seen

def isOld (s : String) : Bool :=
  s.startsWith "QEG.Gravity" || (s.startsWith "QEG.Principle" &&
    !(s.startsWith "QEG.Principle.Compositions") && !(s.startsWith "QEG.Principle.SingleSubstrate"))

#eval show MetaM Unit from do
  let env ← getEnv
  let txt ← IO.FS.readFile "/tmp/names.txt"
  let wanted := (txt.splitOn "\n").filter (· ≠ "")
  -- map from dotted suffix to full names (QEG constants, theorems and defs)
  let mut tbl : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.toList do
    let s := n.toString
    if s.startsWith "QEG." then
      let parts := s.splitOn "."
      for k in [1:parts.length] do
        let suf := ".".intercalate (parts.drop k)
        if wanted.contains suf then
          tbl := tbl.insert suf ((tbl.getD suf #[]).push n)
  let mut unresolved := 0
  for w in wanted do
    let cands := tbl.getD w #[]
    if cands.isEmpty then unresolved := unresolved + 1
    let mut allBad := !cands.isEmpty
    let mut report : Array String := #[]
    for n in cands do
      let cl := depClosure env #[n]
      let bad := cl.toList.filterMap fun c =>
        match env.getModuleIdxFor? c with
        | some j => let m := env.header.moduleNames[j.toNat]!; if isOld m.toString then some m else none
        | none => none
      if bad.isEmpty then allBad := false
      else report := report.push s!"{n} -> {(bad.eraseDups).take 3}"
    if allBad then IO.println s!"OLD {w}: {report}"
  IO.println s!"checked {wanted.length} names, unresolved {unresolved}"
  for w in wanted do
    if (tbl.getD w #[]).isEmpty then IO.println s!"UNRESOLVED {w}"
