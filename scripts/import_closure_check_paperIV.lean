import QEG.PaperIV.LogStrain
import QEG.PaperIV.Carrier
import QEG.PaperIV.MatrixFunctions
import QEG.PaperIV.ShearProvenance
import QEG.PaperIV.RecordBridge
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let bad := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "QEG.Gravity" || (s.startsWith "QEG.Principle" && !(s.startsWith "QEG.Principle.Compositions") && !(s.startsWith "QEG.Principle.SingleSubstrate"))
  IO.println s!"{env.header.moduleNames.size} modules; old-layer in import closure: {bad.toList}"
