# Quantum-Elastic Geometry — Lean 4 formalization

Lean 4 + Mathlib formalization of the derivations in the manuscripts
*Quantum-Elastic Geometry: from a single background-free carrier to Lorentzian geometry and
quantum kinematics* (Paper I) and *Quantum-Elastic Geometry: Maxwell and Einstein dynamics
from the minimal closure of a single carrier* (Paper II), and *Quantum-Elastic Geometry:
gravity and electromagnetism as the strain and the phase twist of one carrier*, by
J. Moreno Borrallo.

The postulate of Paper I is the only postulate of all three: the later manuscripts add no
physical hypothesis.

## The postulate

A physical object is **generated**: a rule that uses nothing but the recorded data produces
it, so that relabelling the presentation of the data relabels the output; the data are finite
records of yes/no distinctions (`QEG/Readings.lean`: `LabelFree`, `Generated`, `Record`).

Every proposition, theorem and corollary of Sections 3–8 of the manuscript is proved from
this principle together with the data of each statement (the state or source considered) and, for Paper I,
the definition `F_grade` and the fields listed in `CHAINS.md` (readings of the text on each realization).
No `axiom` is declared and there is no `sorry`: every theorem depends only on Lean's
foundational axioms `propext`, `Classical.choice` and `Quot.sound` (see `Certificate.lean`).

## Correction (22 December 2026)

In the commits from `cda3c45` (22 December 2026, 00:54) to `8995340` (the same day), the field `pullAff` of
`FlatRealization` asked the relabellings to act by pullback on *every* function of the chart. No tagged version (up to
v2.13.0) has this field. No carrier
satisfies this, so the theorems of Paper I that start from `FlatRealization` (the tensor pole, the signature, `D = 4`,
`paperI_master` and its variants) were vacuous in those commits. The text of the paper asks it only of regular sections;
the field now says that, the proofs were adapted and use only these fields, and an instance of the structure is constructed
(`QEG/PaperI/SectionWitness.lean`). An instance of the complete chain
`paperI_chain`, with a nonzero response, is `EH.chain_nonempty` (`QEG/PaperI/EHChain.lean`), given the cited theorems: see «Consistency» in `CHAINS.md`.

## Status (2 January 2027, v2.19.0)

Every numbered statement of Papers I–V, of the CJP paper and of the gravitation–electromagnetism
paper has a row in its audit (`AUDIT_*.md`) and is either proved in Lean from the single
postulate (F) or is a definition or text (T). `DEFINITIONS_AUDIT.md` compares the 52 definitions
of Papers I–V with the Lean objects. `HYPOTHESES.md` records the hypothesis audit of the terminal
theorems. `scripts/old_layer_check_paperIV.lean`, `scripts/old_layer_check_paperV.lean` and
`scripts/old_layer_check_paperV_rows.lean` check that the F rows of Papers IV and V do not depend
on the earlier layer of the library.

## Contents

- `QEG/` — the full development; `QEG/Substrate.lean` states the conclusions of Paper I
  with the generation principle and the determination by records as their only hypotheses
  on the substrate. `QEG/StaticReturn.lean` and `QEG/Frames.lean` add the static reflexive
  return, the local Lorentz and spatial frame groups and the conserved symplectic current
  of the long version of Paper I.
- `QEG/PaperII/` — Paper II, Sections 4–9: action line and metrological covariance;
  phase descent, Maxwell closure (`F²` and `E·B`), two radiative modes, Euler–Lagrange
  equations, conserved current and conserved phase stress; `Λ = 0`, the Einstein seed as
  Fierz–Pauli, linear Ricci curvature, one Hilbert source and geodesic free fall; the
  Heisenberg extension and one central action unit; the scalar channel (common cone,
  stability, Klein–Gordon, Schrödinger limit with error bound); the Riesz storage law and the
  exact quartic closure; the rank-one dimensional collapse; the regular locus.
- `QEG/Principle/` — the single-substrate principle of Paper I as a Lean structure, with its
  clauses (a)–(f), stages as stabilizers of complete records, and the notions `Forced`,
  `Selected` and `MinimallyForced`. Twelve physical identifications of Papers I–III are stated
  at the stages of single substrates (chart presentation at a point, prepared sector, phase
  cell, primitive cube, uniform increments, zeros, phase plane, transverse block, regions of a
  carrier) as the unique candidate the principle leaves: the Levi-Civita connection, the pair
  grade, the metric, one pole, the vacuum, `D = 4`,
  no cosmological term, one action unit, the Born rule, the Haar conditional expectation, the
  endpoint determination and the second-depth defect.
  `single_substrate_master` states all of them at the stages of one single substrate,
  `qegSubstrate`, whose sectors are those aspects (`Principle/Sectors`,
  `Principle/GlobalSubstrate`). Economy is read on its stages and selects the noncommutative
  product with `ħ ≠ 0` as the primitive realization; the homogeneity of the symbols comes from
  its scale sector (`Principle/EconomyForced`, `Principle/ScaleSector`).
- `QEG/PaperIV/` — Paper IV (six blocks): congruence invariants and finite-strain invariants,
  the `(9,6,1)` source quartic and its Hessian, Schur reduction and polarization, the weight-two
  charged plane (norm, rotation, `log det`), the prescribed-norm completed square, the
  Abelian–Higgs masses and critical coupling, the Bogomolny completion, charge conjugation,
  and the flat `ℤ₂` characters of the director orbit; second block: the Clifford square root,
  the Pauli square and `g = 2`, the half-angle spin lift and its `2π` sign, gauge covariance and
  the vector current, the shear reconstruction with little-group weights `0, 1, 2`, the triplet
  mass pencil and its multiplicities, Schur elimination, the virial identity, Yukawa exchange,
  zero-point pressure, the relative-volume Hessian, the trace channel and the two-scalar spectrum; third block: incidence traces and positive characters, Cayley transfers,
  the composite doublet, electroweak masses, hypercharges and the coupling bijection, the Planck
  integral and Stefan–Boltzmann law, telegrapher dispersion, Schwarzschild identities, the radial
  cavity minimum, the compliance law and the regular metric (horizons, thermodynamics, energy
  conditions, photon sphere); fourth block: an `O(α³)` expansion calculus with the muon, tau,
  node, core-character, mixing-angle and scalar-ratio series, and the Supplemental Material
  (Riesz frames, return rigidity, tube surrogate, affine compression, deviatoric rigidity,
  holonomy, minimal rational profile, exterior fraction); fifth block: two-mode elimination,
  the muon return gate and electron normalization (with uniqueness of expansion coefficients),
  first-order eigenvalue slopes, the Schur correction, the overlap algebra, the director shell,
  the common centre and the Euler relation; sixth block (shared infrastructure): isotropic
  averages on `S²` (moments, transverse retention `2/3`, director mean `2/5` and its extremes,
  flux factor `1/4`), `det e^A = e^{tr A}` with the isochoric exponential path and the strict
  affine compression, the second-order eigenvalue coefficient with spectral-gap denominators,
  and certified numerical values (Wien's constant `4.965114…`, and `s_W²`, `m_H/m_Z`, `g`, `g'`,
  `v/M`, `λ_Φ` from the substrate window of `α`), the complete isotropic invariants (Newton
  identities, factorization of symmetric scalars, reversal, `I₁ = log det R`), the projector
  slope formula, the affine scalar-port positivity, and the outer photon sphere with its
  certified extremal values; the Yukawa kernel in `ℝ³`: `e^{-m r}/(4π r)` is the fundamental
  solution of `-Δ + m²` (Paper I's regularization extended), the Yukawa potential solves the
  equation weakly, its symbol is `1/(k² + m²)`, the regulated point-source limit and the
  `ε⁻¹` growth of the self-energy; the photon-sphere and shadow series with explicit constants,
  the analytic photon branch, the strictly decreasing shadow and the range of `Δ`, the muon
  ratio (third-order coefficient `-794/375`, certified closed form) and the tau ratio; the
  charged-plane vacuum, the phase moment and the co-rotating condensate; the conservation of
  the fine-grained entropy under unitary evolution and the scale invariance of the compact
  return, both through the continuous functional calculus.
- `QEG/Cited/` — cited classical theorems stated as propositions (see `CITED.md`): they enter
  QEG theorems only as explicit hypotheses; Lean proves their applicability. First module:
  the critical Abelian–Higgs model (Jaffe–Taubes flux quantization, Taubes' existence and
  equivalence theorems, Weinberg's index), with the Bogomolny identity, bound, conjugation,
  second variation and flux constancy proved.
- `QEG/Cited/QuantumLattice.lean`, `QEG/Cited/SelfAdjoint.lean` — quantum lattice systems
  (Lieb–Robinson, thermodynamic limit) and unbounded self-adjoint operators (Friedrichs, bounded
  Kato–Rellich, Stone), cited; with `QEG/PaperV/Quasilocality.lean` and
  `QEG/PaperV/OperatorDynamics.lean`: uniform causal locality, thermodynamic real-time limit,
  self-adjoint fixed-connectivity dynamics, Lorentzian evolution and the block resolvent series.
- `QEG/PaperIV/CriticalVortex.lean` — the critical vortex of the charged plane: criticality from
  Paper I's static reflexive return, exact rescaling to the normalized model, Bogomolny bound,
  existence/uniqueness/minimality, critical points, conjugation, zero modes and second variation.
- `QEG/PaperIV/LimitingFlux.lean`, `QEG/PaperIV/ShapeModeClass.lean`,
  `QEG/PaperIV/RotorUniqueness.lean` — the limiting flux `∮a → 2πn`, the vortex deficit
  `4π|n|K/κ_Π` and the norm-restoring scale, the shape mode in the unit-flux class (amplitude,
  winding by a perturbed phase lift, flux), and the uniform charged rotor as the unique
  constant-norm solution (Picard–Lindelöf).
- `QEG/PaperIV/CubeGauss.lean`, `QEG/PaperIV/Volumetric.lean`, `QEG/PaperIV/GeneralizedMasses.lean`,
  `QEG/PaperIV/OneEnergy.lean` — the nonempty charged sectors of the cube (`N ∈ ℤ⁸`, `ΣN = 0`,
  `d₁d₀ = 0`), invariant quadratic terms vanishing on TT planes are volumetric, the generalized
  masses `det(H - μ²K) = 0` with stability and coordinate invariance, and one energy for all
  state classes.
- `QEG/PaperIV/LiteralCarrier.lean`, `QEG/PaperIV/MarkedReading.lean` — the bare on-site
  quadratic term of the literal carrier as a forced identification of the single-substrate
  principle (`onsite_forced`: `c₂I₁²` at every stage of the rotation substrate), the literal
  potential and its Hessian at the origin; the reading rules of a marked construction (orbit
  measures, primitive ladder, polarity) and the selected traversal factor `e^α` and node
  impedance `α/5`; `QEG/PaperIV/VortexEnergy.lean`: the energy shift of the critical vortex by
  the norm multiplier, the subunit norm (Jaffe–Taubes, cited) and, for the quartic reduced
  potential, `T_{V_Π} = -4πnKc_{2,Π}/κ_Π`. The on-site trace weight is itself selected
  (`onsite_weight_forced`): among the generated candidates `c_Q/3`, `0`, `c₂` only `c₂` survives.
- `QEG/PaperIV/ChargedFactors.lean` — the reading rules (P1) unit weights (a `Forced`
  identification at every stage of the rotation substrate), (P2) no transported factor, (P4)
  Legendre polarity, and the selected return factors (C1) `3/(2α)`, (C4) `1 + α²`, (C5) `8π e^{(4/3)α}`
  with their excluded alternatives; the muon and tau ratios assembled factor by factor.
- `QEG/PaperIV/StoragePort.lean`, `QEG/PaperIV/GenerationCensus.lean`, `QEG/PaperIV/MassiveBranch.lean`
  — the minimum-norm storage port and its rank-one Gram; the one-generation census
  `n_Q = n_L = 1` as a `MinimallyForced` identification, the spinorial lepton block `2κ` with no
  mixed vertex; the weight types of the massive transport branch selected by `m_W < m_Z`.
- `QEG/PaperIV/ElectronSector.lean`, `QEG/PaperIV/NeutralDescendant.lean` — the electron ground
  closure (boundary datum, two pair orbits, `D_e = 1 + α/(18π) + α²/(162π²)`, order-zero weight
  `18/5`, electron–action relation) and the neutral descendant (`m_ν = ¼m_eα³(1 + α)`).
- `QEG/PaperIV/NucleonCavity.lean`, `QEG/PaperIV/LightFlavour.lean` — the nucleonic cavity (orbit
  character `e^{2πα}`, `γ_N = -21`, order-zero scale `ħc/(2π²ℓ_ap)`, axial-core exchange and returned
  depth) and the light flavours (`g = e^{9α}`, `m_d = (2/3)αm_N e^{9α/2}`), the isostatic size
  hierarchy `(R_p/R_e)⁴ = 3/(10πα²F_L)` and the electroweak core values on the nucleon scale.
- `QEG/PaperIV/MixedMetric.lean` — the mixed metric–phase response of the Maxwell action
  (variation of `f♯`, no Christoffel term, zero response to conformal variations).
- `QEG/PaperIV/LogStrain.lean`, `QEG/PaperIV/EnergyReduction.lean`, `QEG/PaperIV/NormShell.lean` —
  the finite-strain comparison chart (stage-independent refinement is a semigroup, hence
  `exp(tA)`; the logarithmic strain by functional calculus, unique and exactly linear on the lines;
  the record `I₁² + tr S²` homogeneous of degree two), the reduction of the primitive energy (marked
  chart, Schur elimination, quartic feedback, pencil slope, constrained Hessian, moving Riesz port,
  effort matching and the one-elimination mixed response, the source record that fixes only the
  radius) and the prescribed-norm shell (multiplier, `8c₄⟨Y,h⟩²`, phase zero modes).
- `QEG/PaperIV/ChargedJet.lean`, `QEG/PaperIV/TripletClasses.lean`, `QEG/PaperIV/GaugeAlgebra.lean` —
  the charged jet (moving stored quartic `c₄/4`, Schur's lemma for the weight-one block, even
  reduced energy, sign of the feedback, common cone `κ⁽⁰⁾ = κ_∥ = κ_Π`), the characteristic classes
  of the triplet bundle (`w(E₃) = 1 + a + a²`, two `Pin⁻(3)` structures, no `Pin⁺(3)`, `w(Π) = 1 + a`)
  and the gauge algebra (vanishing axial phase `θ̄ = 0` with every CKM matrix, `𝔰𝔲(3) = 𝔰𝔬(3) ⊕
  i Sym₀`, the `U(2)` cocycle of the weak quotient).
- `QEG/PaperIV/ThermalChannel.lean`, `QEG/PaperIV/ScalarSector.lean` — the absorbing trace channel
  (Ohmic coefficient of a square-root threshold, energy decay `-γ|∂ₜΘ|²`, reservoir entropy production,
  `G_* = k_B c²α² R_{GΘ}`, single elimination of the returned cochain) and the scalar sector (Schur
  pencil determinant, disk-core bound `∫B² ≥ Φ²/|D|`, neutral volume modulus).
- `QEG/PaperIV/WallAndSectors.lean`, `QEG/PaperIV/DirectorPlane.lean` — the smooth-wall energy and
  the lowered stationary radius, the gradient cost `jump²/ε` of a sharp wall, unmixed equivariant
  sectors, the Dynkin index `T(R) = 2` and the induced coupling; the director-plane monodromy
  (`T_π = diag(1,−1)`, `T_πI = −IT_π`) and the flat characters on `γ_π²` and null loops.
- `QEG/PaperIV/LeptonTests.lean`, `QEG/PaperIV/FrameAndWorldsheet.lean` — the stationary tests of the
  lepton characters (envelope slope, electron coefficient `1/(18π)` exactly when `R₀ = 0`, the muon
  gate `L(0) = 0, L' = 4/5, L'' = 2`, the tau gate and `L_τ'' = −1/(108π²)`, relative slopes and
  normalizations `3/2`, `8π`), worldsheet zero modes and the parallel spatial projector.
- `QEG/PaperIV/IncidenceAndFrames.lean` — the electron incidence space (dimension `18`, uniform
  `S₁₈`-invariant mean, Haar normalization `dϑ/π`), frame changes of the projected connection, the
  cube coupling `e_ph² = 4πα`, the on-shell angle and the spectral moments of a memory direction.
- `QEG/PaperIV/LineIdentification.lean`, `QEG/PaperIV/LatticeAndVortex.lean` — the identification of
  the polarization and phase lines (gauge shift `g⁻¹dg`, trivializing gauge and holonomy condition,
  `w₁(Π) = w₁(P)` from the determinant character, the right action on links), the nonnegative and
  gauge-invariant plaquette term, and the radial Hessian of the critical vortex.
- `QEG/PaperV/BlockFlow.lean` — two blocking steps to `O(γ²)`, the resolution-independent trace pole,
  the separation density of a ball (`⟨1/u⟩ = 6/(5r)`, pair energy `(3/5)GM²/r`), the common resolvent
  and the metrological invariance of descendant ratios; the fixed-charge Gauss projection of Paper IV
  is in `LatticeAndVortex`.
- `QEG/PaperV/Admissibility.lean` — the two-cell quartic bound, the inner Hessian admissibility
  regions (`η < 1/2`, `η ≤ 1/3`, contraction `≤ 1/2`), the relative determinant `Π(1 + δ_a)`, the
  passive bound and the Feshbach reconstruction of the retained resolvent.
- `QEG/Principle/LaterChains.lean` — Papers IV and V on the one substrate: the forced identifications
  of Papers IV–V at the stages of `qegSubstrate`, rotation invariance discharged by its transverse
  sector, the pair grade of the record, the selector chart and the symmetric Hessian supplied by
  the principle, and `later_papers_master`. `CHAINS.md` maps every module of Papers IV and V to its
  link with the single principle.
- `QEG/Principle/HessianChains.lean`, `QEG/Principle/AlphaChains.lean` — the consumers of the
  symmetric carrier Hessian (energy reduction, feedback sign, Feshbach, sourced responses) and the
  α-dependent results of Papers IV and V, instantiated as Lean theorems at the Hessian and the α
  that the one substrate selects.
- `QEG/Principle/BridgeChains.lean` — further consumers of the principle's Hessian (spectral and
  stability results, blocks, spatial Hessian, Riesz frame, relative form, constraint invariance,
  unitary evolution) and of the derived constants (lepton ratios, core characters, kinetic floor,
  `λ` and `γ₄` read from α, window margin).
- `QEG/PaperIV/Partials1.lean` — completion of partially formalized Paper IV statements: second-order
  chain rule, affine-chart record and storage, restriction of a scalar-port function, Maxwell,
  Euler and Gibbs–Duhem relations, rational profile degrees, scalar isotypic space, Yukawa matrices,
  neutrality of the neutral descendant, gate weight, stationary curvature, action as area.
- `QEG/PaperIV/Partials2.lean` — second batch: scalar-port coefficient along the affine traceless
  family, telegrapher branches, rational memory kernel, principal part with the carrier null cone,
  flux in both Maxwell charts, Gauss variational principle, unscreened liminf, equivariant
  elimination (`1 + 2` form), tau/electron ratio, composite doublet gluing.
- `QEG/PaperIV/Partials3.lean` — third batch: convex trace–shear family, relative envelope curvature,
  holonomy functor, projected curvature, regular static metric (bounded curvature, stresses), overlap
  index integrality, gauge invariance of the positive ground state.
- `QEG/PaperIV/Partials4.lean` — fourth batch: bordered elimination, perturbed Schur complement
  (exact first-order term), null-homotopy of the rotation loop, even dimension of Clifford modules
  and the spinor module, invariant radial sector, tube energy bounds.
- `QEG/PaperV/Partials1.lean` — Paper V completions: frame operator of the six active characters,
  de Broglie relation, Landau levels and Zeeman splitting, ambient dimension and finiteness of the
  kinematical state space.
- `QEG/PaperV/Partials2.lean` — Paper V completions: exact local Hessian in six dimensions, fast-floor
  division, uniqueness of the shear core profile, Green-function spectral weight, primitive readout of
  the light characters.
- `QEG/PaperV/Partials3.lean` — Paper V completions: passive readout for a general spectral measure,
  static transfer and constant-source activation, oriented-area port of the cube block.
- `QEG/PaperV/Partials4.lean` — Paper V completions: unique phase-invariant line, no subtraction in
  the vacuum channel, readout coefficient of a determination, least-cardinality Haar block.
- `QEG/PaperV/Partials5.lean` — Paper V completions: selection of the low-strain reading, numerical
  margin at the carrier point, nonzero carrier degree.
- `QEG/PaperV/Partials6.lean` — Paper V completions: protected fast quanta, canonical preparation,
  shear coefficients at the unit weights, longitudinal reading.
- `QEG/PaperV/Partials7.lean` — Paper V completions: spatial–temporal factorization, unique
  massless TT representation.
- `QEG/PaperV/Partials8.lean` — Paper V completions: the block map preserves the Weyl central
  character.
- `QEG/PaperV/Partials9.lean` — Paper V completions: Schur-complement reconstruction of the
  eigenspaces, triangularity of the Gaussian one-step Jacobian derived from the Gaussian step.
- `QEG/PaperV/Partials10.lean` — Paper V completions: energy transfer to the two-TT continuum.
- `QEG/PaperV/KernelSeries.lean` — three-dimensional massless expansion of the Gaussian block kernel,
  with explicit remainder (sixth-order cosine bound, rational alias structure).
- `QEG/PaperV/Partials11.lean` — Gaussian expectations of the one-step trace–shear coupling map.
- `QEG/PaperV/Partials12.lean` — intrinsic quotient measure and the cubical blocking atlas.
- `QEG/PaperIV/Recovery.lean` — fixed-norm recovery of the critical vortex: asymptotic cost
  `L² ΔT → c M_def² Ψ₂/Ψ₁²` and the `O(L⁻²)` fixed-norm gap.
- `QEG/PaperIV/ReturnedDepth.lean` — returned depth of the localized support, by contradiction and
  minimality.
- `QEG/PaperIV/HypothesisClosure.lean` — derivations replacing assumed data: continuity of the
  inversion, quaternion equivariance of `G_m` and the rotation loop, the comparison energy of the
  tube, and the weight of the neutral descendant.
- `QEG/PaperIV/HypothesisClosure2.lean` — node impedance from the core characters and (P2); the
  muon bracket with its closed return.
- `QEG/PaperIII/GluingInstance.lean` — the gluing on the complex line, instantiated.
- `HYPOTHESES.md` — audit of the hypotheses that remain, with the discharged ones and the queue.
- `QEG/PaperIV/FixedNormGap.lean` — the fixed-norm gap with its infimum bounds and limit derived.
- `QEG/PaperIV/MixedMetricDerived.lean` — Jacobi's formula and the variation of the inverse metric.
- `QEG/PaperV/HypothesisClosure.lean` — the local quartic coupling from the carrier-ruler chart.
- `QEG/Principle/CarrierFlowCoupling.lean` — the carrier flow with its source derived from the coupling-map tadpole.
- `QEG/PaperV/CouplingMapDerivation.lean` — the one-step coupling map from the Gaussian blocking: blocked potential in closed form, masses as second derivatives, the trace flow derived.
- `QEG/PaperV/RGClosure.lean` — the RG closure with the trace flow and the quartic drift derived.
- `QEG/PaperIV/CubeL2.lean` — the cube Gauss sectors on `L²(𝕋¹²)`: neutral ground state, `Ĝψ₀ = 0`, charged gap.
- `QEG/PaperV/RGInputs.lean` — the quartic remainder at the carrier point (Feshbach series of `Gravity.FeshbachSeries`) and the trace cell value from the pole condition.
- `QEG/PaperV/ShellDerivation.lean` — the shell factor as the second-order zero-point shift of two coupled fast modes.
- `QEG/PaperV/BlockBeta.lean` — the second-order quartic block beta derived from the zero-point energy of the fast modes.
- `QEG/PaperV/QuarticStep.lean` — the step equation of the quartic coordinates from the zero-point shift.
- `QEG/PaperV/LadderRemainder.lean` — the higher-order quartic remainder from the pair-block Feshbach chain; RG closure with the block step derived.
- `QEG/PaperV/SchurExtraction.lean` — Schur corrections from the relative mixing and the prefactor of `B_N` from the shear cell; complete RG closure at the carrier point.
- `QEG/PaperV/RelativeMixing.lean` — the relative mixing from the vertex norm and the fast gap; RG closure at the carrier point with it.
- `QEG/PaperV/RunningVertex.lean` — envelope of the running vertex by `g_up` from the quadrilinear norm of the running chart; RG closure with the running vertex.
- `QEG/Unification/PhaseDescent.lean` — Lemma 4.1 of the unification paper: ray dependence and identification of the return circles; no physical phase origin; cocycle built from regional frames; trivial principal `U(1)` bundle.
- `QEG/Unification/PhaseAdmissible.lean` — Proposition 4.2: every connection admissible off shell; stationarity of constant-curvature connections.
- `QEG/Unification/RadiativeContent.lean` — Theorem 4.3: weights two and one derived, no equivariant map, `ℋ_rad = ℋ_TT ⊕ ℋ_ph` of dimension `2 + 2`.
- `QEG/Unification/DerivativeGrading.lean` — Section 5: grading by derivatives as a closure grading with the factor property; grades up to two.
- `QEG/Unification/StressCovariant.lean`, `SectorSource.lean`, `StaticReadings.lean` — Theorem 6.1 (i), (ii), (iv) and the static readings.
- `QEG/Principle/UnificationChains.lean` — Theorem 5.1 at the frame substrate (`einstein_maxwell_selected`).
- `QEG/PaperV/OperatorInputs.lean` — fast gap on the occupation basis, finite extraction norms, bounded shear orbit; RG closure with them derived.
- `QEG/PaperV/HigherOrder.lean` — higher-order parts of the coefficient maps from the second-order estimate and the fast moments; final RG closure.
- `QEG/PaperV/FastSector.lean` — the fast sector in `L²`: vertex norm (Bessel, weighted envelope bound), slow window moments, trace-flow domain; RG closure with them derived.
- `QEG/Principle/PartialChains.lean` — chain theorems of the completed statements at the stages of
  the one substrate (`qeg_neutral_hypercharge`).
- `QEG/Principle/CouplingChains.lean` — Paper V at the couplings read from α: quartic potential at
  `λ`, block flow at `γ₄`, mixing factor from the window margin, Einstein pole at `ν`.
- `QEG/PaperV/RecordAmplitude.lean`, `QEG/PaperV/ActionDescendants.lean`, `QEG/PaperV/Activation.lean`,
  `QEG/PaperV/Gluing.lean` — the unique covariant record readout (`8πα³`); the intrinsic action
  element and its descendants on the Paper IV ground closures (electron relation, cavity scale,
  scalar port); the activation readout window, growth coupling, memory pole and expansion rate; the
  rank of the glued carrier amplitude.
- `QEG/PaperV/PrincipalHamiltonian.lean`, `QEG/PaperV/FiniteSelfEnergy.lean`,
  `QEG/PaperV/ConstitutiveCovariance.lean`, `QEG/PaperV/Icosahedron.lean` — the fixed principal
  Hamiltonian with the forced on-site term of Paper IV, kernel composition and no-signalling; the
  spectral form of the finite-cell self-energy; the Maxwell syzygies and the diagonal metrological
  character; the three distances of the icosahedral shell.
- `QEG/PaperV/MoveStrength.lean` — the strength of the connectivity moves selected by the reading
  rules: `N_Δ^t (8πα³)^h κ_g^τ g^p`, unit strength of each quantum from the forced unit weight.
- `QEG/PaperV/UnitWeights.lean` — the unit comparison weights of the vacuum cell built on the
  forced on-site term: carrier `(1, 0)`, record `(1, 1)`, `κ_V = 1`, record ≠ volume term.
- `QEG/PaperV/RelativeForm.lean`, `QEG/PaperV/WindowMargin.lean`, `QEG/PaperV/CubeBlock.lean` —
  the first-block bound `η_{2,N} ≤ B_N` derived from the quartic decomposition and the retained
  confinement, its window margin `N ≤ 9·10⁸⁸`, the open Einstein basin, and the compact block of
  the cube (Gram matrix from the cube's incidence, even ground state under Perron–Frobenius,
  cited in `QEG/Cited/PerronFrobenius.lean`).
- `QEG/PaperV/TransitionCount.lean`, `QEG/PaperV/ConstraintInvariance.lean` — the transition count
  of connected generated terms and the insertion sum `(η/(1-η))^r`, and the invariance of the Gauss
  and tensor constraints under one and two Gaussian block steps.
- `QEG/PaperV/Certified.lean` — Paper V applications of that infrastructure: the Planck
  spectrum per unit frequency and `σ`, `S_pack = log(1 + √5)`, the localized actions
  `ħ_loc`, `ħ_ch`, the vacuum-density coordinate, `16πGc`, and the quadratic character gap.
- `QEG/PaperV/FiniteEvolution.lean` — the finite-resolution evolution in a finite-dimensional
  realization: self-adjoint sector sum and move operator, unitary group, orientation reversal,
  Duhamel formula.
- `QEG/PaperV/` — Paper V: the dimensional chart, the finite-resolution
  kinematics (refinement invariance, integral resolved action, fourth-jet projector, time charts,
  frame similarity, blocking pole), the vacuum and thermal laws (Casimir with `ζ(-3)`,
  Bose integral `π⁴/15`, Stefan–Boltzmann, Wien, Compton), the dark sector (low-strain
  threshold, protected fast quanta, lepton partition), the cosmological memory and Bianchi
  transfer, the gap–vacuum identity, the metrological syzygies, the carrier return subgroup,
  the localized shell (rank-two Hessian exactness as a 5-design, `N_min = 12` attained by the
  icosahedral lines, decagonal transverse shell, scale-Haar depth `log(1+√5)`), and a first
  two blocks of the Supplemental Material (Walsh gap, Gaussian blocking, csch shear core, Feshbach–Schur calculus, octahedral compact block, `χ₋(0) = 1/3`, strict convexity and coercivity of the trace–shear potential, pole conditions, contractive windows).
- `QEG/PaperIII/` — Paper III, *Linear modal architecture and the constitutive constants of a
  single elastic carrier*: the degree ledger and normalized residues; the cube cochain complex,
  its spectra and the exact master responses `F_μ, F_E, F_B`; the second-depth operators
  (endpoint Green Gram, Wilson rotor contraction, quarter defect) and the completed masters;
  the gluing map as the Haar conditional expectation; the Born rule from the stabilizer
  naturality of the prepared ray, without Gleason's theorem, and the completeness of the Weyl
  event algebra; the thermal trace and record entropy; the metric contact, von Laue's theorem
  for stresses decaying faster than `|x|⁻³`, the Newtonian static interaction and the
  calibration of the constants; the dissipative evolution with strict decay. All 149 numbered
  statements of the paper are formalized.
- `QEG/Unification/` — gravity and electromagnetism as two readings of one carrier:
  independence of the strain and phase readings (helicity weights two and one), the phase
  frame as a torsor and the global principal phase bundle (Mathlib `FiberBundle`), the
  vanishing mixed Hessian, one modulus for every block, pullback and Schur complement, the
  common symplectic form; field equations at field level for any first-order quadratic
  action, Maxwell's equations and the linearized Einstein equations from their actions, the
  phase stress as Hilbert source by differentiation under the integral; the fourth moment of
  the unit directions from isotropy and the static reciprocity `G·K_e = 3/5`. On a general
  Lorentzian metric: Maxwell's equations from the action with variable coefficients, the
  conservation of the current, Jacobi's formula, the Christoffel contraction and the
  covariant divergence of an antisymmetric tensor, the derivative of the inverse metric, the
  Bianchi identity and the covariant conservation of the phase stress. Also: one relative
  parameter between the two blocks, the absence of characters of the Lorentz frames (the
  phase bundle is trivial), and the exclusion of every curvature-squared term except
  Gauss–Bonnet by the one-pole symbol.
- `QEG/Unification/Chain/` — the same paper as one chain from the postulate of Paper I: every module starts from
  the conclusion of an earlier one, and `gravity_electromagnetism` (`Chain/Master`) states the results with
  `World.SingleSubstrate` as the only postulate, the nonlinear Einstein equations included.
- `QEG/UnificationMaster.lean` — `QEG.unification_master`, one statement collecting the
  main results, from the principle of generation to the Einstein–Maxwell closure, each clause
  with its hypotheses.
- `CORRESPONDENCE.md` — each statement of the manuscript and the Lean theorems that formalize it.
- `AUDIT_PAPER_I.md` — Paper I and its Supplement, statement by statement: formalized, partial, resting on a hypothesis, or absent.
- `AUDIT_PAPER_II.md`, `AUDIT_PAPER_III.md` — the same audit for Paper II (90 statements) and for Paper III and its Supplement (222 statements, all formalized).
- `scripts/old_layer_check.lean` — walks the constant dependencies of every Paper III theorem and checks that none uses the older `QEG.Gravity` or `QEG.Principle` layers.
- `Certificate.lean` — `#print axioms` for every theorem.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` — the headline
  statements of Paper I in the format of the [Palomar](https://palomar-registry.org/)
  registry: the pair grade as the minimal determined grade, the metric from the generation
  principle, the single pole, the persistent return existing exactly for `D = 4`, and the
  Newtonian static tail.
- `ChallengePaperII.lean`, `SolutionPaperII.lean`, `comparator_paperII.json` — fourteen
  headline statements of Paper II, checked in the same way
  (`./scripts/verify-comparator.sh comparator_paperII.json`).
- `ChallengePaperIII.lean`, `SolutionPaperIII.lean`, `comparator_paperIII.json` — eleven
  headline statements of Paper III (Weyl completeness, the Born rule from isotropy, prepared
  mixtures, the completed masters, the quarter defect, second-depth bookkeeping, universality
  under isometric intertwiners, stage-stability of elimination, von Laue with decay, strict
  decay), checked in the same way (`./scripts/verify-comparator.sh comparator_paperIII.json`).
- `ChallengeUnification.lean`, `SolutionUnification.lean`, `comparator_unification.json` —
  twelve headline statements of the gravity–electromagnetism manuscript
  (`./scripts/verify-comparator.sh comparator_unification.json`).
- `ChallengeUnification2.lean`, `SolutionUnification2.lean`, `comparator_unification2.json` —
  eight further statements of the same manuscript (one relative parameter, no Lorentz
  character, also for homomorphisms defined on the generated group, Gauss–Bonnet and the exclusion of curvature-squared terms, conservation of the
  current on a general metric).
- `ChallengeGravity.lean`, `SolutionGravity.lean`, `comparator_gravity.json` — two hundred and thirty-seven
  headline statements of the quantum-gravity manuscript: conservation of the graviton
  symplectic current, the invariant quantum-gravitational length, the classical equations of
  each tensor mode in every state, unitary finite-resolution evolution, preservation of the
  pole by blocking, determination of the higher-derivative coefficients by the contracting
  block map, the uniform iteration of the block map with the margins at the carrier point,
  causal locality on each finite complex, the trace channel and the cosmological term, the
  tensor speed, the one-step data of the block map (shell factors, quartic beta, canonical step,
  Schur sandwich, mixing bound, irrelevant contraction) and the master theorems
  (`./scripts/verify-comparator.sh comparator_gravity.json`).

- `ChallengeFoundations.lean`, `SolutionFoundations.lean`, `comparator_foundations.json` — nine
  statements of results the papers cited from the literature, now proved: the Hadamard
  expansion, the generation of the proper orthochronous Lorentz group by coordinate rotations
  and boosts, Lovelock's theorem at linear order, the conserved charge in integral form,
  the uniqueness of the static solution vanishing at infinity (Liouville), the Lieb–Robinson
  bound uniform in the size of the complex, and Kay's uniqueness of the positive-frequency
  structure on finite families of modes (`./scripts/verify-comparator.sh comparator_foundations.json`).

Cited: the completion to the full field space and the Fock functor (Kay 1979,
Bratteli–Robinson), the field-level Lee–Wald construction, the first variation of the
Einstein–Hilbert action beyond linear order (the linearized field equations are proved at
field level) and the Ward–Deser theorem, which Paper II uses as an independent check.
The real continuum of increments is the manuscript's modelling; the uniqueness of the real
extension is proved.

## Build and check

```
lake exe cache get
lake build
lake env lean Certificate.lean
./scripts/verify-comparator.sh
./scripts/verify-comparator.sh comparator_paperII.json
./scripts/verify-comparator.sh comparator_unification.json
./scripts/verify-comparator.sh comparator_unification2.json
./scripts/verify-comparator.sh comparator_gravity.json
./scripts/verify-comparator.sh comparator_foundations.json
```

## Licence and citation

Code under the Apache License 2.0 (`LICENSE`). Please cite the archived release
(`CITATION.cff`).
