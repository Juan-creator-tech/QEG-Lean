-- LiteralChain, LiteralVacuum, FiniteEnergy and ChargedPlaneChain are deliberately not listed: they import PaperIII.ReturnClockCell (old layer in the import closure only; their constants are checked by old_layer_check_paperIV.lean).
import QEG.PaperIV.LogStrain
import QEG.PaperIV.Carrier
import QEG.PaperIV.MatrixFunctions
import QEG.PaperIV.ShearProvenance
import QEG.PaperIV.RecordBridge
import QEG.PaperIV.LiteralPotential
import QEG.PaperIV.LineIdentification
import QEG.PaperIV.ChargePhase
import QEG.PaperIV.Shell
import QEG.PaperIV.AHMasses
import QEG.PaperIV.ChargedJetChain
import QEG.PaperIV.BogomolnyCompletion
import QEG.PaperIV.VortexSpectrum
import QEG.PaperIV.VortexValues
import QEG.PaperIV.ChargeConjugation
import QEG.PaperIV.Recovery
import QEG.PaperIV.RecoveryBridge
import QEG.PaperIV.CriticalBarePort
import QEG.PaperIV.FixedCharge
import QEG.PaperIV.VortexRadial
import QEG.PaperIV.TopologyChain
import QEG.PaperIV.SpinChain
import QEG.PaperIV.Spin
import QEG.PaperIV.RotationLoop
import QEG.PaperIV.TripletNeutral
import QEG.PaperIV.TubeNeutral
import QEG.PaperIV.Scalar
import QEG.PaperIV.ScalarPort
import QEG.PaperIV.ScalarNine
import QEG.PaperIII.Polarity
import QEG.PaperIV.MarkedReading
import QEG.PaperIV.StoragePort
import QEG.PaperIV.Isotropy
import QEG.PaperIV.Generations
import QEG.PaperIV.SectionTen
import QEG.PaperIII.CubeCochain
import QEG.PaperIV.ChargedFamily
import QEG.PaperIV.ReadingTen
import QEG.PaperIV.Supplement2
import QEG.PaperIV.LeptonTests
import QEG.PaperIV.ElectronSector
import QEG.PaperIV.ElectronTen
import QEG.PaperIV.YukawaSelf
import QEG.PaperIV.Yukawa3D
import QEG.PaperIV.Shear
import QEG.PaperIV.TripletClasses
import QEG.PaperIV.FrameAndWorldsheet
import QEG.PaperIV.Supplement
import QEG.PaperIV.DirectorPlane
import QEG.PaperIV.Topology
import QEG.PaperIV.LatticeAndVortex
import QEG.PaperIV.ShapeModeClass
import QEG.PaperIV.CriticalVortex
import QEG.PaperIV.VortexEnergy
import QEG.PaperIV.LimitingFlux
import QEG.PaperIV.ChargedJet
import QEG.PaperIV.MixedMetric
import QEG.PaperIV.ChargedVacuum
import QEG.PaperIV.RotorUniqueness
import QEG.PaperIV.LimitingFlux
import QEG.PaperIV.ChargedPlane
import QEG.PaperIV.YukawaGreen
import QEG.PaperIV.GeneralizedMasses
import QEG.PaperIV.OneEnergy
import QEG.PaperIV.SourceRecord
import QEG.PaperIV.ReducedBlocks
import QEG.PaperIV.Partials1
import QEG.PaperIV.EnergyReduction
import QEG.PaperIV.Volumetric
import QEG.PaperIV.RotationScalar
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let bad := env.header.moduleNames.filter fun m =>
    let s := m.toString
    s.startsWith "QEG.Gravity" || (s.startsWith "QEG.Principle" && !(s.startsWith "QEG.Principle.Compositions") && !(s.startsWith "QEG.Principle.SingleSubstrate"))
  IO.println s!"{env.header.moduleNames.size} modules; old-layer in import closure: {bad.toList}"
