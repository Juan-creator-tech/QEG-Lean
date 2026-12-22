import QEG
import Lean
open Lean Meta Elab Command


run_cmd liftTermElabM do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut nS := 0
  for (n, ci) in env.constants.toList do
    unless (`QEG.PaperI).isPrefixOf n do continue
    unless isStructure env n do continue
    if n.isInternal then continue
    nS := nS + 1
    let own := getStructureFields env n
    let subs := (getStructureParentInfo env n).map (·.structName)
    for f in own do
      if (isSubobjectField? env n f).isSome then continue
      let some proj := env.find? (n ++ f) | continue
      let isP ← forallTelescope proj.type fun _ b => do
        try Meta.isProp b catch _ => pure false
      if isP then out := out.push s!"FIELD\t{n}\t{f}"
    out := out.push s!"STRUCT\t{n}\t{own.size}\t{subs}"
  IO.FS.writeFile "/tmp/inv.txt" (String.intercalate "\n" out.toList)
