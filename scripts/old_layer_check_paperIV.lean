import QEG.PaperIV.LogStrain
import QEG.PaperIV.Carrier
import QEG.PaperIV.MatrixFunctions
import QEG.PaperIV.ShearProvenance
import QEG.PaperIV.RecordBridge
import QEG.PaperIV.RotationScalar
import QEG.PaperIV.Volumetric
import QEG.PaperIV.EnergyReduction
import QEG.PaperIV.Partials1
import QEG.PaperIV.LiteralPotential
import QEG.PaperIV.LiteralChain
import QEG.PaperIV.LiteralVacuum
import QEG.PaperIV.YukawaGreen
import QEG.PaperIV.GeneralizedMasses
import QEG.PaperIV.OneEnergy
import QEG.PaperIV.SourceRecord
import QEG.PaperIV.FiniteEnergy
import QEG.PaperIV.ChargedPlaneChain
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
import QEG.PaperIV.ElectronTwo
import QEG.PaperIV.ChargedTen
import QEG.PaperIV.ValuesFourteen
import QEG.PaperIV.WienN
import QEG.PaperIV.ThermalMemory
import QEG.PaperIV.ThermalDissipation
import QEG.PaperIV.HorizonThermo
import QEG.PaperIV.CompactN
import QEG.PaperIV.Ringdown
import QEG.PaperIV.EWValuesN
import QEG.PaperIV.SuppOneN
import QEG.PaperIV.TraceShearN
import QEG.PaperIV.PackDepthN
import QEG.PaperIV.CavityN
import QEG.PaperIV.NeutralDescendantN
import QEG.PaperIV.ColourN
import QEG.PaperIV.HeavyQuarkN
import QEG.PaperIV.ScalarSector
import QEG.PaperIV.WallAndSectors
import QEG.PaperIV.Supplement
import QEG.PaperIV.Supplement2
import QEG.PaperIV.MassiveBranch
import QEG.PaperIV.Series
import QEG.PaperIV.Compact
import QEG.PaperIV.RegularCoreN
import QEG.PaperIV.ShadowRangeN
import QEG.PaperIV.PhotonSeriesN
import QEG.PaperIV.PhotonRootN
import QEG.PaperIV.ThermalChannel
import QEG.PaperIV.Thermo
import QEG.PaperIV.Isotropy
import QEG.PaperIV.ColourHessian
import QEG.PaperIV.ColourDescent
import QEG.PaperIV.ColourOnto
import QEG.PaperIV.ColourBundle
import QEG.PaperIV.CubeGaussN
import QEG.PaperIV.CubeL2N
import QEG.PaperIV.ColourReturn
import QEG.PaperIV.SpectralCalculus
import QEG.PaperIV.SectionEleven
import QEG.PaperIV.CubeCharacters
import QEG.PaperIV.DirectorShell
import QEG.PaperIV.AxialStabilizer
import QEG.PaperIV.MuonCubic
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
import QEG.PaperIV.LineIdentification
import QEG.PaperIV.ChargedPlane
import QEG.PaperIV.ReducedBlocks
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

#eval show MetaM Unit from do
  let env ← getEnv
  let mods := (env.header.moduleNames.filter fun m =>
    m.toString.startsWith "QEG.PaperIV" || m.toString == "QEG.Unification.Chain.QGGap")
  IO.println s!"checked {Array.size mods} modules"
  for mn in mods do
    let some idx := env.getModuleIdx? mn | IO.println s!"no module {mn}"
    let starts : Array Name := env.constants.fold (init := #[]) fun acc n ci =>
      if env.getModuleIdxFor? n == some idx && ci.isThm then acc.push n else acc
    let cl := depClosure env starts
    let bad : NameSet := cl.toList.foldl (init := {}) fun acc c =>
      match env.getModuleIdxFor? c with
      | some j =>
        let m := env.header.moduleNames[j.toNat]!
        let s := m.toString
        if s.startsWith "QEG.Gravity" || (s.startsWith "QEG.Principle" &&
            !(s.startsWith "QEG.Principle.Compositions") && !(s.startsWith "QEG.Principle.SingleSubstrate"))
        then acc.insert m else acc
      | none => acc
    if !bad.isEmpty || mn.toString == "QEG.Unification.Chain.QGGap" then IO.println s!"{mn}: {starts.size} theorems; old-layer modules used: {bad.toList}"
