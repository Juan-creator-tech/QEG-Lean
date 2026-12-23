# Chains to the single principle

The results of the formalization are chained to the one postulate of Paper I, *there is exactly one
substrate, prior to everything*. For Paper I the postulate is `World.SingleSubstrate` (section «Link 1»);
the definition `F_grade` and the readings of the clauses on particular realizations, listed at the end
of this file, enter as fields and are not consequences of `CarrierModel.single`. For the later papers the
chain starts from the structure `QEG.Principle.SingleSubstrate`, whose clauses (a)–(f) are the clauses of Paper I's proposition on the consequences of the single
substrate. There is one substrate, `QEG.Principle.qegSubstrate`. Its sectors are the aspects used
across the papers, and its stages are read in each sector through `Sector.stage_eq`.

The two roots are:

* `QEG.Principle.single_substrate_master` (Papers I–III), at every stage of `qegSubstrate`. It
  covers the Levi-Civita connection, the metric, the pair grade, one pole, the vacuum, `D = 4`, the
  absence of a cosmological term, one action unit, the Born rule, the Haar gluing, the endpoint
  `√(4π)` and the defect `15/16`.
* `QEG.Principle.later_papers_master` (Papers IV–V), at every stage of the same substrate. It
  covers the unit weights (P1), the primitive on-site potential, the one-generation census, the
  principal on-site term, the vanishing of physical tensorial occupancy, the invariant projectors
  and the pair grade of the record.

Two further files make the main bridge instantiations Lean theorems:

* `QEG.Principle.HessianChains` instantiates, at the symmetric Hessian of a physical response of
  the one substrate, the Schur elimination, the quartic feedback, the pencil slope, the single
  elimination of the returned cochain (`qeg_energy_reduction`), the feedback sign on the stable
  branch (`qeg_feedback_sign`), the determinant factorization and Feshbach reconstruction
  (`qeg_feshbach`), the sourced-energy minimum, the two-source interaction, `det exp = exp tr` and
  the symmetry of the Feshbach complement (`qeg_carrier_responses`).
* `QEG.Principle.AlphaChains` sets `alphaQEG := 1 / alphaInvRet` and instantiates at it the
  α-dependent results of Papers IV and V (charged factors, terminal return, electron, nucleon,
  light flavour, τ gate, core readings, electroweak matching, neutral descendant, move strength,
  action descendants, dark sector), discharging every side condition from the derived window.
* `QEG.Principle.BridgeChains` continues both: generalized masses, `log det exp = tr`, first-order
  eigenvalue shift, stationary Schur value, affine port, self-energy residues, completed square and
  pencil transpose on blocks, spatial (triplet and scalar) Hessian, Riesz frame, relative form and
  quartic decomposition, constraint invariance and even ground state, unitary evolution with
  conserved entropy; at the derived α the lepton ratio windows, core characters and kinetic floor;
  and the quartic coupling `λ` and carrier coupling `γ₄ = νλ` read from α, with the window margin.
* `QEG.Principle.CouplingChains` instantiates Paper V at those couplings: the quartic potential at
  `λ` (coercivity, shear identifiability, radial and directional Hessian floors), the block flow at
  `γ₄` (limit, pole tuning, compensated bounds, two-step map, vanishing shear scale), the mixing
  factor from the window margin, and the Einstein pole at the carrier's gravitational unit `ν`.

## Kinds of link

| Kind | Meaning |
|---|---|
| **F** | Forced or selected identification proved at the stages of `qegSubstrate`. |
| **C** | Consumes an F result in Lean (import and use). |
| **S** | Its principle hypothesis (invariance under rotations, directions, reversal, scale; physicality) is discharged by a sector of `qegSubstrate`. |
| **B** | Its input is supplied by a bridge theorem from the principle. The bridges are: the symmetric Hessian `qeg_hessian_matrix` (from `qeg_metric`); the pair-grade record `qeg_record_quadratic`; the selector chart `log_chart_of_selector`; the constants derived in Papers I–III (`α_prim`, `K_Z`, `N_Δ`, `σ_C` in `ResidueForced`; `ħ` in `qeg_action_unit`; `√(4π)` in `qeg_endpoint`; `15/16` in `quarter_defect_selected`). The lemmas are stated for every such input, and the chain is their instantiation at the input the principle selects. |
| **K** | Applicability of a cited classical theorem (`CITED.md`) to an object already reached by one of the other kinds. The chain enters through that object. |

## Papers IV and V, module by module

| Module | Kind | Anchor in the chain |
|---|---|---|
| PaperIV.ChargedFactors | F | `qeg_unit_incidence` |
| PaperIV.LiteralCarrier | F | `qeg_onsite_weight` |
| PaperIV.Volumetric | C | used by `onsite_forced` (rotation invariance at `sRet 3`) |
| PaperIV.GenerationCensus | F | `qeg_census` |
| PaperIV.NeutralDescendant | F, S | `qeg_invariant_projector` |
| PaperIV.EnergyReduction | S, B | `qeg_tensor_scalar`, `qeg_no_tensorial_occupancy`; Schur, feedback and pencil on `qeg_hessian_matrix`; Lean: `qeg_energy_reduction` |
| PaperIV.LogStrain | B | `log_chart_of_selector`, `qeg_record_quadratic` |
| PaperIV.ThermalChannel | B | `qeg_energy_decay`; Lean: `qeg_energy_reduction` (single elimination) |
| PaperIV.LatticeAndVortex | B, K | `qeg_gauss_projection`; plaquette term (Kogut–Susskind cited) |
| PaperIV.IncidenceAndFrames | C | `ChargedFactors.invariant_weight_const`; frame changes on the rotation stage |
| PaperIV.Isotropy | S | `qeg_isotropic_directions` (sector `sDir`) |
| PaperIV.DirectorPlane | S | rotations of the transverse plane (`qeg_rotation_stage`) |
| PaperIV.TripletClasses | S, K | director orbit of the rotation stage; Whitney and Pin criteria cited |
| PaperIV.LineIdentification | B, K | unit-character line of Paper II; line classification cited |
| PaperIV.ChargedJet | B | `qeg_hessian_matrix` (reduced Hessian, `H_yy`), weight-one `U(1)` of Paper II; Lean: `qeg_feedback_sign` |
| PaperIV.NormShell | B | constrained Hessian on `qeg_hessian_matrix` |
| PaperIV.ScalarSector | B | Schur pencil of the symmetric carrier block; Lean: `qeg_feshbach` (determinant factorization) |
| PaperIV.WallAndSectors | B, K | sectors of the symmetric Hessian; heat-kernel `a₄` cited |
| PaperIV.GeneralizedMasses, MatrixFunctions, SpectralCalculus, Carrier, Scalar, Supplement, Supplement2 | B | symmetric carrier Hessian `qeg_hessian_matrix`; Lean: `qeg_hessian_spectral`, `qeg_carrier_responses`, `qeg_hessian_block_square`, `qeg_riesz_frame`, `qeg_hessian_evolution` |
| PaperIV.MarkedReading, Generations, Series, Numerics, PhotonSeries, ShadowRange | B | `α_prim` (`ResidueForced.alphaPrim_eq`, `alpha_window_structural`); Lean: `AlphaChains` (`qeg_core_readings`, `qeg_ew_matching`), `qeg_lepton_ratio_values`, `qeg_core_characters` |
| PaperIV.ElectronSector, NucleonCavity, LightFlavour, LeptonTests | B, C | unit weights (`qeg_unit_incidence`), `α_prim`, `15/16`, `√(4π)`; Lean: `qeg_electron`, `qeg_nucleon_electron`, `qeg_light_flavour`, `qeg_tau_gate` |
| PaperIV.ChargedPlane, Shear, Spin, MassiveBranch, StoragePort, CubeGauss | B, S | quadratic action of the carrier (`qeg_metric`), rotations (`sRet`), cube endpoint (`qeg_endpoint`); Lean: `qeg_spatial_hessian` (Shear) |
| PaperIV.MixedMetric | B | Maxwell action of the regional phase (Paper II) |
| PaperIV.GaugeAlgebra | B | rigidity: an automorphism of the recorded data has equal chiral phases (Paper I Prop. 3.2(b), selector) |
| PaperIV.Topology, Compact, Thermo, OneEnergy | B, S | one action (`qeg_metric`) and isotropy of space (`qeg_storage_domain`) |
| PaperIV.CriticalVortex, LimitingFlux, VortexEnergy, RotorUniqueness, ChargedVacuum, ShapeModeClass, FrameAndWorldsheet | K | Abelian–Higgs vortex and ODE uniqueness, applied to the charged plane of the one action |
| PaperIV.Yukawa3D, YukawaGreen, YukawaSelf | S, K | isotropic kernels of space (`qeg_storage_domain`); Green function cited |
| PaperIV.Partials1 | B, C, F | `second_variation` on the one action; affine chart and `trace_restriction` on the weight-two plane (`ChargedPlane`, rotations `sRet`); `scalar_isotypic` (rotation stage); `neutral_descendant_hypercharge` via `qeg_neutral_hypercharge` (`qeg_invariant_projector`); `gate_weight` on the unit return (`qeg_unit_quantum`); `stationary_second` on the principle's Hessian |
| PaperIV.Partials2 | B, C, K | `scalar_port_coefficient` on the literal carrier (`qeg_onsite_weight`); `telegrapher_branches` (ThermalChannel, `qeg_energy_decay`); `memory_spectral_form` and `schur_equivariant`/`triplet_commutant` on the principle's Hessian (`HessianChains`); `null_cone_proportional` with the carrier metric of Paper I (`single_substrate_master`); `vortex_flux_charts`, `unscreened_liminf` on the critical charged plane (Jaffe–Taubes cited); `gauss_variational` (`qeg_gauss_projection`); `tau_ratio_assembled` (`qeg_unit_incidence`, `qeg_terminal_return`, `qeg_electron`); `doublet_gluing` (TripletClasses) |
| PaperIV.Partials3 | B, C | `trace_shear_family` (Paper V `fullV`, quartic at `λ`: `qeg_quartic_coupling`); `relative_curvature` (envelope and `stationary_second` on the principle's Hessian); `holonomy_unique` and `projected_curvature` (frame action of the rotation stage); `regular_curvature_bounded`, `regular_stresses` (compliance profile of the one core); `overlap_index_integer`; `positive_ground_invariant` (cube Gauss sectors, Perron–Frobenius cited) |
| PaperIV.Partials4 | B, C, S | `bordered_elimination` and `schur_perturbation` on the principle's Hessian (`HessianChains`, `pencil_slope`); `rotation_loop_null` (rotation action of the transverse sector `sRet`); `clifford_even_dim`, `pauli_clifford` with `Spin.spinU_two_pi` (minimality of the spinor module, order of changes of Paper I); `sector_invariant` (rotations commuting with the vortex Hessian); `tube_bounds` (critical vortex, `critical_vortex`) |
| PaperV.Partials1 | B, C, S | `six_frame_operator` (Metrology `5`-design of the isotropic directions, `qeg_isotropic_directions`); `de_broglie`, `landau_zeeman` (action unit `qeg_action_unit`); `ambient_dimension`, `finite_sectors` (cell complex of the one substrate) |
| PaperV.Partials2 | B, C | `tangential_eigenvalue`, `radial_block`, `radial_line` on Paper V's `fullV` (quartic at `λ`, `qeg_quartic_coupling`); `eta_hess_bound` (two-cell quartic, `Admissibility`); `profile_unique` and `source_law_injective` (shear core of the one carrier); `green_im_limit` with `N_Δ = 1/(4π)` (static Green function of Paper III); `light_basis_unique`, `character_relations`, `primitive_readout` (cube characters, `qeg_unit_quantum`) |
| PaperV.Partials3 | B, C | `passive_*` and `activation_from_readout` (passive readout of the memory mode: nonnegative generator with spectral measure, `qeg_hessian_spectral`; on-site trace weight `H_M = aρ_vac`, `qeg_onsite_weight`); `static_transfer`, `constant_source_response`, `constant_source_average` (memory pole `k*² = 4Λ` from `memory_pole`); `diag_blind_dark`, `charge_two_port`, `dark_coupling_size` (cube characters, `qeg_unit_quantum` and `diagLap_walsh`; `γ₄ = νλ` from `gamma_range`, `qeg_quartic_coupling`) |
| PaperV.Partials4 | B, C | `phase_invariant_rank_one` (compact phase of the single extension, `qeg_unit_quantum`); `no_subtraction_selected` (clause (c) of the principle through `Selected`, as in `reading_weight_selected`); `ray_readout`, `exterior_energy`, `diagonal_bound`, `exterior_flux` (static Green function with unit-flux residue, `qeg_gauss_projection`); `least_cardinality`, `block_constraint_commute`, `blocked_symbol` (Haar blocking of the one carrier, `qeg_hessian_matrix`) |
| PaperV.Partials5 | B, C | `onset_selected`, `onset_value` (clause (c) through `Selected`; `aLow` from the unit-flux tail of the one carrier); `carrier_scale_range` (`γ₄ = νλ`, `qeg_quartic_coupling`, via `gamma_range`); `nonzero_degree_cell` (with `edge_energy_bound`, carrier degree of Paper IV) |
| PaperV.Partials6 | B, C | `edgeLap_walsh` (edge term of the one carrier on the cube, `qeg_unit_quantum`); `factor_commute`, `planeRotation_invariant`, `planeRotation_charge` (relational Hilbert space of Paper V); `threshold_ladder` (`E_*` from the cell gap); `covariance_transport`, `source_spectrum_nonneg` (quadratic Hamiltonian of the block, `qeg_hessian_evolution`); `shear_core_unit` (unit weights, `UnitWeights`); `longitudinal_reading` (as `gravithermal`, Paper IV) |
| PaperV.Partials7 | B, C | `kronecker_sum_eigen`, `temporal_gap` (edge and kinetic weights of the one carrier, with `edgeLap_walsh`); `tt_two_dim`, `tt_helicity_two`, `no_invariant_tt` (TT block of the single Hessian, `qeg_hessian_matrix`); `retained_trace_gap` (`ν` of the carrier inputs) |
| PaperV.Partials8 | B | `haar_symplectic`, `haar2_orthogonal` (Haar blocking of the one carrier preserves the central character `ħ_QEG` of the action unit, `qeg_action_unit`) |
| PaperV.Partials9 | B, C | `feshbach_lift`, `feshbach_restrict` (Feshbach reduction of the substrate Hessian, `qeg_feshbach`); `wickStep`, `gaussJacobian_triangular`, `gaussJacobian_charpoly` (Gaussian block step of the one carrier, derived triangularity replacing the former hypothesis of `triangular_jacobian`) |
| PaperV.Partials10 | B, C | `energy_transfer_pos`, `continuum_share`, `pair_threshold` (two-TT density of the single Hessian's TT block, with `passive_le_linear` for the share bound) |
| PaperV.KernelSeries | B, C | `kernel3_expansion` with `kernelReg_bound`, `kernelReg_eq`, `kernel3_eq` (exact Gaussian block kernel of the one carrier: Haar blocking, `haarRetained`, of the nearest-neighbour edge term, `qeg_hessian_matrix`); `cos_bound6` (classical Taylor bound) |
| PaperV.Partials11 | B, C | `quartic_decomposition`, `tadpoles` (quartic potential of the one carrier at `λ`, `qeg_quartic_coupling`, with weights `C = diag(3, κ_V I₅)` of the trace–shear record); `gaussian_invariants`, `retained_quadratic` (Wick, cited); `weight_counts`, `fast_variance` (cube characters, `qeg_unit_quantum`) |
| PaperV.Partials12 | B | `block_decomposition`, `block_unique`, `block_neighbour` (Haar blocking chart of the one carrier, with `least_cardinality`); `metric_isometry_det`, `quotient_measure_invariant` (physical kinetic metric of the substrate Hessian, `qeg_hessian_matrix`) |
| PaperIV.Recovery | B, C | `recovery_cost`, `infimum_gap` (critical abelian Higgs functional of the charged plane, `ChargedPlane`/`CriticalVortex`, deficit `M_def` of `total_deficit`); `compensator_root` (as `norm_scale_unique`); `covD_real_mul`, `integral_scale`, `cost_remainder` (analysis of the compensated field) |
| PaperIV.ReturnedDepth | B, C | `returned_depth_selected` (clause (c) through `Selected`), `unweighted_contradiction`, `returned_character` (second-order character of `q3_single_mode`, single exchanged mode of `stabilizer_multiplicities`) |
| PaperIV.HypothesisClosure | B, C | `rotation_loop_null_Gm` (fixed reference from `Gm_equivariant`/`Gm_fixed`, path from path-component membership, into `rotation_loop_null`); `schur_remainder_continuous` (`schur_perturbation` with `resolvent_continuousAt`); `tube_bounds_derived` (`comparison_energy` into `tube_bounds`); `neutral_descendant_hypercharge_derived` (`closure_axial_fixed`, `weight_zero_of_trivial`, `hypercharges`) |
| PaperIV.HypothesisClosure2 | B, C | `node_impedance_P2` (first-order term `-1/5` from `FZinv_hasDerivAt`, core characters of `Series`); `muon_ratio_closed` (`muon_ratio_series` with the closed return of `muon_from_factors`) |
| PaperIII.GluingInstance | B | `gluingMap_complex_line` (`gluing_complex_line` with `gluingMap_quarter`) |
| PaperIV.FixedNormGap | B, C | `fixed_norm_gap` (`recovery_cost`, `norm_condition`, `compensator_root`, `compField_trace`; Bogomolny lower bound cited) |
| PaperV.HypothesisClosure | B, C | `lambda_from_chart` (`lambda_identity` with the localized action and the packing relation derived from the chart and `returned_depth_value`) |
| PaperIV.MixedMetricDerived | B | `raise_deriv_metric`, `volume_variation` (Jacobi's formula and the variation of the inverse, proved) |
| Principle.CarrierFlowCoupling | B, C | `qeg_carrier_flow_coupling` (`qeg_carrier_flow` with the source = trace tadpole `3Θ + 18v_τ` of the coupling map and its bound from `vfast_bounds`) |
| PaperV.CouplingMapDerivation | B, C | `qeg_carrier_flow_blocked` (Gaussian blocking: `block_expectation` through `quartic_decomposition`, Wick moments cited; `blockedPotential_eq`, `massCoeff_blocked`, `engineering_mass`; into `qeg_carrier_flow_coupling`) |
| PaperV.RGClosure | B, C | `master_flow_carrier_point` (window over `143` steps from `carrier_window`, small-cell conditions from `window_margin`, contraction from `engineering_factor`), `master_flow_full` (`master_flow_v3` with `hflow`, `ht` from `massCoeff_blocked` and `vfast_bounds`, and `hustep` from `quartic_step_derived`: `beta_signs`, `beta_relative`, `shell_le_majorant`) |
| PaperIV.CubeL2 | B, C | `qeg_cube_neutral_ground` at the cube coupling `e² = 4πα` of the derived α (`alphaInvRet_window`); `ham_gauge_comm` from `d₁d₀ = 0` (`gauss_faceVec`, `boundary_boundary`); `ground_gauss_zero` by the generator `gauge_generator`; torus model from Mathlib's `mFourierBasis` (`translate_eq_gauge`, `positive_coeff`); positive simple ground state cited (Perron–Frobenius) |
| PaperV.RGInputs | B, C | `master_flow_carrier_derived` (`master_flow_carrier_point` with `η` from `Gravity.Feshbach.feshbach_higher_order`, `eta_carrier` at `U₀ = 9γ₄` read from the derived α, and `μ₀` from the pole condition, `trace_cell_mass` with `tadTrace_bound`, `nu_range`, `trace_cell_unique`) |
| PaperV.ShellDerivation | B | `shell_term_second_order` (the shell term of `Gravity.Shell`, used by `quartic_step_derived`, is the second-order zero-point shift of two fast modes of the block; normal-mode zero-point energy standard) |
| PaperV.BlockBeta | B | `block_beta_second_order`, `zero_point_block_beta`: the quartic block beta `dLam` of `Gravity.QuarticBeta` (used by `quartic_step_derived`) as the second-order zero-point shift of the fast modes, with the chart `Lam` and the shell factors `shellJ` of `Gravity.Shell`; Walsh orthogonality from Paper III (`walsh_orthogonal`) |
| PaperV.QuarticStep | B | `step_from_zero_point` (the step equation `hqstep` from the zero-point shift `block_beta_second_order` by extraction on the trace–shear plane), `master_flow_carrier_zero_point` |
| PaperV.LadderRemainder | B, C | `master_flow_carrier_ladder`: the RG closure at the carrier point with the block step derived (zero-point shift and pair-block chain terms of `Gravity.Ladder`, `ladder_remainder`, shell majorant `7/512`), the initial mass from the pole condition and `η` at `γ₄ = gammaQEG` read from the derived α |
| PaperV.SchurExtraction | B, C | `master_flow_carrier_complete`: `master_flow_carrier_ladder` with the Schur corrections from `schur_extraction` (`Gravity.Sandwich.inv_quadratic_antitone`) and the prefactor of `B_N` from the bounded shear orbit (`shear_compensation`, `CarrierInputs.prefactor_range`, `vfast_bounds`) |
| PaperV.RelativeMixing | B, C | `master_flow_carrier_vertex`: `master_flow_carrier_complete` with the relative mixing from the fast gap and the vertex norm (`rel_from_vertex`) and `relative_form_running` (the running form of `relative_form_bound`), prefactor `C_*²/s⁶` from the shear cell (`kpShear_eq`) |
| PaperV.FastSector | B, C | `master_flow_carrier_L2`: `master_flow_carrier_vertex` with the vertex norm derived on `L²(P_r ⊗ P_f)` (`vertex_operator`: `bessel`, `vertex_L2`, `Fnr_vertex_bound`), the slow window moments (`window_moments`, from `retained_lower`) and the trace domain (`trace_domain`) |
| PaperV.OperatorInputs | B, C | `master_flow_carrier_operator`: `master_flow_carrier_L2` with the fast gap (`fast_block_gap`, `eliminated_gap`), the extraction norms (`extraction_norm_sym`) and the shear domain derived |
| PaperV.HigherOrder | B, C | `master_flow_carrier_final`: `master_flow_carrier_operator` with `\|r_n\| ≤ 1` derived (`quartic_expansion`, `H1_bound`, `H2_bound`, `V0_bound`, `remainder_bound`, `remainder_numeric`) |
| PaperV.RunningVertex | B, C | `master_flow_carrier_running`: `master_flow_carrier_final` with the running vertex, envelope from `T4_Lam_le`, `Frun_eq`, `Frun_envelope` |
| Unification.PhaseDescent | A, F | `no_physical_origin` (from `Physical`), `RegionalFrames.cocycle`, `phase_bundle_trivial_natural`, `phase_bundle_trivial`, `phase_bundle_U1`, `circle_identification_indep`; clauses 11–12 of `unification_master` |
| Unification.PhaseAdmissible | A, F | `every_connection_admissible_physical` (from `Physical`), `every_connection_admissible`, `constant_curvature_stationary`; clause 13 of `unification_master` |
| Unification.RadiativeContent | F | `strain_weight_two`, `phase_weight_one`, `no_equivariant_TT_ph`, `radiative_content_dim`; clause 14 of `unification_master` |
| Unification.DerivativeGrading | A, F | `derivClosure`, `factor_property`; at the frame substrate the closed grade is intrinsic (`Principle.FirstAdmissible`, `firstAdmissible_two`) and a primitive admissible response is `R` plus `f f` (`Principle.primitive_einstein_maxwell`, `einstein_maxwell_selected`); clauses 15, 16, 21 of `unification_master` |
| Unification.RayCircle | F | `circle_identified_indep`, `one_circle_rays`, `circleOp_weight`; clause 22 of `unification_master` |
| Unification.JointRadiative | F | `radiative_joint`; clause 23 of `unification_master` |
| Unification.SectorSource | F | `one_source`, `radiative_symplectic_split`, `sector_hbar`; clause 19 of `unification_master` |
| Unification.StressCovariant | F | `stress_covariant_divergence`; clause 18 of `unification_master` |
| Unification.StaticReadings | F | `static_readings`; clause 20 of `unification_master` |
| PaperV.PrincipalHamiltonian | F | `qeg_onsite_term` |
| PaperV.MoveStrength | F | `qeg_unit_quantum` |
| PaperV.UnitWeights | C | `LiteralCarrier.onsite_forced` |
| PaperV.ActionDescendants | C | `ElectronSector.action_relation`, `NucleonCavity.cavity_scale` |
| PaperV.RecordAmplitude, Gluing | B | Haar gluing `qeg_gluing`, record `8πα³` from `α_prim`; Lean: `record_unit_interval`, `qeg_move_strength` |
| PaperV.Admissibility, BlockFlow, FiniteEvolution, FiniteSelfEnergy, ConstraintInvariance, CubeBlock, RelativeForm, UV, FastGap, WindowMargin, SupplementI–V | B | symmetric carrier Hessian `qeg_hessian_matrix`; first-block constants from `ResidueForced`; Lean: `qeg_feshbach`, `qeg_hessian_evolution`, `qeg_hessian_spectral` (self-energy residues), `qeg_block_symmetries`, `qeg_relative_form`, `qeg_spatial_hessian` (UV), `qeg_kinetic_floor`, `qeg_window_margin` (at `γ₄ = νλ` read from the derived α), `qeg_quartic_coupling` (Supp. I, IV), `qeg_carrier_flow`, `qeg_mixing_from_window` (Supp. III), `qeg_block_step` (BlockFlow), `qeg_einstein_pole` (FastGap, Supp. IV) |
| PaperV.OperatorDynamics, Quasilocality, TransitionCount | K | self-adjointness and Lieb–Robinson bounds cited, applied to the Hamiltonian of the one action |
| PaperV.Metrology, Certified, Resolution, DarkSector, Phenomenology, Cosmology, Activation, ConstitutiveCovariance, Icosahedron | B, K | `ħ` (`qeg_action_unit`), `α_prim`, the gravity chain (`QEG.Gravity`); Cohn–Kumar cited; Lean: `localized_actions_substrate`, `qeg_dark_sector` |

The F, C and S links, and the B links listed after "Lean:" (instantiated in `LaterChains`,
`HessianChains`, `AlphaChains`, `BridgeChains` and `CouplingChains`), are theorems in Lean. Every
constant the principle selects that a B module consumes (the Hessian, α, `λ`, `γ₄`, `ν`, the record
`8πα³`, the endpoint and the defect) is now plugged in by a Lean theorem. The other statements of
the B modules need no separate step, for one of three reasons. Some are about a concrete object and
take no input (the icosahedral design and the tightness bound in Metrology, the Walsh identities,
the TT mode count, the numerical certificates). Some are quantified over the action unit, the speed
of light or the gravitational coupling (Phenomenology, Cosmology, Activation, parts of Metrology and
Resolution) and so hold for the one unit that `qeg_action_unit` forces. The rest are stated for
every profile, flow or source (wall and csch profiles, refinement jets, sector eigenvalues), which
are variables of the physics, not constants that the principle fixes.
The K links rest on the classical theorems listed in `CITED.md`.

## Gravity–electromagnetism and quantum-gravity papers (v2.03.0)

* `QEG.unification_master` (gravity and electromagnetism): the principle enters in clauses 1, 11,
  12, 13, 15–16 and 21; the joint radiative content (clause 23) now follows from the second
  variation of the selected action, with its mixed blocks derived.
* `QEG.Principle.carrier_iteration` (quantum gravity): the uniform iteration of the block map at
  the carrier point, with the quartic scale `gammaQEG` read from the fine-structure invariant
  derived from the principle (`BridgeChains`), and the small-cell condition and the window derived
  at that value. The one-step relations of the block map are the hypotheses of the paper's theorem.

## From the selected shape to the Maxwell density (v2.04.0)

The selection by minimal closure keeps, among the phase monomials, two undifferentiated field
strengths: a quadratic form `q` in the components of `f`, invariant under the Lorentz automorphisms
of the stage (`Principle.primitive_einstein_maxwell`, `Principle.lorentz_phase_quadratic`). The
module `Unification.SelectedDensity` turns it into the concrete density: the form is
`-(Z/4) f_{μν}f^{μν} + 2 q₀₃ E·B` with `Z = -2 q₃₃` (`selected_phase_density`), and on a plane wave
it is `maxL Z k 0 a` (`selected_plane_wave`). Theorem 4.3 is then `radiative_joint_selected`, with the
homogeneity and the Maxwell form of the phase action derived (clause 23 of the master theorem).
The module `Unification.TopologicalTerm` writes the selected density in coordinates on the flat
carrier (`selected_flat_density`) and shows that a constant term antisymmetric in the derivative
slots, such as the Levi-Civita term of `E·B`, leaves the Euler–Lagrange expression unchanged on any
metric (`vEL_add_top`, `curved_selected_iff`), so that the field equations of the selected density
are Maxwell's (`selected_flat_field_iff`, clause 25). The transport of the frame density to
coordinates on a curved metric (the factors `√-G G^{μα} G^{νβ}`) is tensor calculus and is not
formalized; the modulus `Z` is the restriction of `κ` (clause 5).

## Quantum-gravity paper: the hypotheses of the block map derived (v2.05.0)

`Gravity.ParityDerived` derives the commutation of the inversion with the Hamiltonian and the slow
projector from the isometry of the block configurations and the invariance of the cell potential.
`Gravity.EtaDerived` derives `E₀ < 36.4`, `G < 38` and `η_b < 10⁻¹⁹`. `Gravity.CoeffDerived`
assembles a generated coefficient (`GenCoeff`) from the Leibniz weights, the structured index set
of orders three to six, the ends of the chains (pointwise factor bounds and moments) and the
interior factors (form bound (e)), and bounds it by `385 β²` (`GenCoeff.bound`).
`Principle.GravityChainsDerived` runs the uniform iteration at the carrier point with the quartic
couplings, the Schur correction and the irrelevant source given as generated coefficients
(`carrier_iteration_generated`). `Principle.TraceCellDerived` derives the trace cell value and the
initial quartics. Cited classical results: Feynman–Kac, Prékopa, Brascamp–Lieb, Hargé (moments of
the dressed vacuum below those of the Gaussian vacuum), the Gaussian moments `Y_k`, the Gaussian
ground energy `½ tr W`, Perron–Frobenius (uniqueness of the ground state). The identification of the
coefficients of the generated operator with the chain expansion of the Feshbach–Schur operator is
the structure `GenCoeff`.

## v2.07.0

- Principle → relabelling invariance of the quadratic action → Fierz–Pauli coefficients
  (`fp_unique_null`) → `L_a = a₄ L_FP` on symmetric tensors (`lgen_eq_LFP`) → metric block
  `κ a₄ pol_FP` (`fp_block_from_gauge`) → kernel `KerFP` (`fp_block_kernel`) → joint kernel and
  radiative content (`radiative_joint_gauge`, master clause 23).
- Charged return ruler → `alphaQEG` → Lorentz force density of the phase stress
  (`action_lorentz_force_qeg`, master clause 18).
- Hooke readings of the static blocks → force-type monopole reads `1/K_E`, prescribed charge flux
  reads `K_e` (`force_coefficient`, `flux_coefficient`) → `𝒢 = 9/κ`, `K_e = κ/15`, `𝒢 K_e = 3/5`
  (`static_readings_derived`, master clause 20).

## v2.08.0

- Einstein–Hilbert density (clause 15) → quadratic action `½(-1,2,-2,1)` (`einstein_quadratic_eq_fp`)
  → relabelling invariant (`fp_invariant_general`) → Fierz–Pauli kernel of the metric block
  (`radiative_joint_einstein`, master clause 23).
- Occupation basis of the retained window → window bounds (`ladK_bound`, `sqK_bound`, `mixK_bound`)
  → eigenvalue bounds (`coord_eig`, `pair_eig`) → vertex form bound (`vertex_form_bound`) →
  `η_b < 10⁻¹⁹` at the carrier point (`eta_carrier_window`).

## v2.09.0

- Scale window → quartic couplings `≥ (κ⁻/γ₄)` × ray → `H₄ ≥ κ⁻F₀` (`quartic_lower_window`);
  frequencies `≥ 1` → `V ≥ |y|²/2` (`harmonic_lower`) → fast form bounds (`fast_forms_derived`) →
  with the window bounds, the ground energy and the gap: `η_b < 10⁻¹⁹` (`eta_carrier_fast`).

## v2.10.0

- Metric action `c₀ + κ·einsteinQuad` → second variation `κ·(b(u,u') + b(u',u))`
  (`quad_action_secondVar`) → Fierz–Pauli kernel (`radiative_joint_action`, master clause 23).
- Log-concave `ψ₀` (Lemma (a), cited Prékopa/Feynman–Kac) → Hessian `≥ W ≥ 1` → Brascamp–Lieb (cited)
  → Poincaré (`poincare_from_bl`) → gap `Δ_f = 1` (`fast_gap`) → `η_b < 10⁻¹⁹` (`eta_carrier_BL`).

## v2.11.0

- Scale window → `λ₂² ≤ 24λ₁λ₃` → Hessian form of each cell quartic nonnegative (`hess_nonneg`) →
  `H₄` convex (`H4_convex_window`) → [Feynman–Kac, Prékopa, cited] → `ψ₀/Ω_f` log-concave → `∇²v ≥ 0`
  → gap (`fast_gap`).

## v2.12.0

- Paper V running cell quartic `(1/24)Q(Λ(u))` (`PaperV.QuarticStep`) → `H4V = ¼Σ_c(λ₁τ⁴ + λ₂τ²s² + λ₃s⁴)`
  (`H4V_eq`), `= γF₀` on the ray (`H4V_ray`), `≥ κ⁻F₀` (`H4V_lower`), convex (`H4V_convex`) →
  vertices as its Taylor coefficients in `u` (`vertex1_taylor`, `vertex2_taylor`) → pointwise
  bounds (`grad1_bound`, `vertex1_bound`, `vertex2_bound`) → form bound (e) (`FuAbs_split`,
  `form_bound_running`) → fast form bounds (`fast_forms_derived`) → `η_b < 10⁻¹⁹`
  (`eta_carrier_fast`, `eta_carrier_BL`).
- Gaussian fast vacuum, Wick moments in the character basis (`PaperV.Blocking.WickMoments`,
  `expect_D2`) with `ω_j ≥ 1` → `⟨|y|⁴⟩ ≤ 462 ≤ Y₂²` → with `H4V ≤ (9γ₄/4)|y|⁴` (`H4V_upper`),
  storage `< 10⁻⁹⁰` (`storage_from_vacuum`) → `E₀ < 36.4` → `η_b < 10⁻¹⁹` (`eta_carrier_vacuum`).
- Paper III Lemma 10.28: force minimum `-(1/2K_E)⟨J, L⁻¹J⟩` (`PaperIII.force_energy`), flux minimum
  under Gauss `BᵀD = J` (`PaperIII.flux_energy`) → cross terms `-γ/K_E`, `K_eγ`
  (`PaperIII.interaction_energies`) → `𝒢 = 1/K_E`, `K_c = K_e` → `𝒢 = 9/κ`, `K_c = κ/15`,
  `𝒢K_c = 3/5` (`static_readings_closure`, master clause 20).

## v2.13.0

- Second variation of Paper V's running quartic → coefficients of the 21 unordered pairs
  (`vertex2_taylor_pairs`) → on the ray, `γ·F_{u_i}`, `γ·F_{u_i²}`, `γ·F_{u_iu_j}` of eq. (Sfactors)
  (`vertex1_ray`, `vertex2_ray_diag`, `vertex2_ray_off`).
- Step-`n` couplings in the envelope (`env_window`, `window_params`) → storage of the step-`n`
  quartic below `10⁻⁹⁰` (`storage_from_vacuum`) → `eta_carrier_vacuum`.
- Paper III minima attained (`force_energy`, `flux_energy`) → master clause 20 with the minima and
  their attainment.

## v2.14.0: Paper I in order

*Historical: the fields of `CarrierModel` named here are those of that version. The present ones are in «Link 1».*

- The principle is read once: `Carrier` (one bearer, relabellings, recorded distinctions; clauses
  (a), (b), (c), (e), (f) are theorems of `PaperI/Principle`) extended by `CarrierModel`, whose
  fields are the readings of the clauses on the data the paper acts on (increments, the unit-free
  value line, the primitive comparison at the first reversible grade (d), configurations with the
  pullback action, the recorded response).
- Master theorems from the model: `quadratic_comparison` → bilinear comparison, Sylvester labels
  (`comparison_rigid`); `reciprocal_response` → zero circulation, history action, symmetric
  derivative; `relabelling_naturality_model`; `model_relabelling_congruent` (Config (ii)).
- Spectral chain: pole content on every real symbol (`PoleContent.genGrading`, factor property from
  the history count) → `minimal_spectral_closure_general` (one simple real zero) →
  `ostrogradsky_from_closure` (second order) → `retained_return` → `lorentzian_signature`.
- Tensor chain: Hessian annihilates relabellings → `gauge_of_symbol` → `tensor_pole_from_hessian`
  (FP seed) → `fp_vanishes_two` (`D ≥ 3`) → `symbol_dilation` → `scale_free_hessian` (`p = D − 2`)
  → `mass_term_excluded` → `tensor_pole_provenance` (TT quotient) → `rank_eight_form`.
- Normalization: `static_return_from_bareness` → `self_calibration_from_bareness`;
  `symmetric_commutant_scalar` → `bare_source_scalar_irreducible`; `fp_on_complement` →
  `dewitt_from_calibration` (transversality excludes `b = −1`) → `dewitt_trace_line_matrix`.
- Quantum chain: `internal_return_nontrivial` → helicity planes → canonical orbit action →
  `faithful_iff` (`J = ħ`) → `ladder_ccr` → `energy_frame` → `field_J` → `J_unique` →
  `covariance_commutes`, `vacuum_least_energy`.
- Tensor chain from the model (second round): `CarrierModel.resp_natural` (clause (a)) →
  `hessian_natural` (fixed carrier) → `FlatRealization.D_iso_invariant` → `cplx_pull_invariant` →
  `O_natural_from_invariance` (Fourier change of variables `formOf_pull` + `symbol_linear`,
  `symbolQ_transform`) → `tensor_pole_natural` (no `hO`). Relabelling flow + stationarity +
  reciprocity → `D_relab_annihilates` → `cplx_relab_annihilates` → `tensor_pole_model`.
  Reciprocity → `symbol_hermitian` → `tensor_pole_model'` (no `hKs`). Density form →
  `density_hasSymbol` (Plancherel, Mathlib) → `tensor_pole_density`. Refinement dilation
  (`ScaledRealization`) → `mult_pos_power` → `D_scale` → `symbol_homogeneous`; `R_resp`
  (`AnalyticRealization`) → `homog_analytic_poly` → `K_poly`; `−1 ∈ O(G)` → `K_even`;
  `symbol_conj` → `K_real`; `tensor_pole_analytic` (FP, or even degree `≠ 2`).

## Paper I, master theorem 4 (v2.14.0 in preparation)

`PrimitiveRealization.tensor_pole_master`: for an arbitrary nondegenerate symmetric carrier
comparison `G`, the Hessian at the flat unmarked stationary state is a local density whose quadratic
symbol is `U(0)` times the Fierz–Pauli symbol of `G⁻¹`, with `U(0) ≠ 0`, and the refinement exponent
is `p = D − 2`. Chain: clause (a) → `hessian_natural` → `D_iso_invariant`, `D_trans_invariant`,
`D_relab_annihilates` → `symbol_hermitian`, `K_symbol`, `K_even`, `K_real` → `K_poly` (R_resp +
dilation, `D_scale`) → `tensor_pole_analytic` (`fp_unique_general`) → `block_power` (sign frame,
plane isometries) → `block_zero_of_const` (𝕂₀ = 0 by gauge) and `block_degree_le_one` (history count, clause (f) «no unrecorded response coordinate») → `degree_two` →
`fp_coefficient_ne`, `exponent_eq`.

## Paper I, master theorem 5 (v2.14.0 in preparation)

`HistoryRealization.lorentzian`: on a primitive realization with a non-characteristic history
covector `ds` and the history clause read on every mode block `ξ ⊥ ds`, `c(ξ) ≠ 0` (`ModeData`:
adapted sign frame and helicity plane, return natural under the unmarked automorphisms, recorded
inertia preserved, one returned datum whose orbit is a history), the carrier metric has signature
`(1, D−1)` up to sign with `ds` timelike and the characteristic roots are real. Chain:
`tensor_pole_master` → `tt_block_form` (Fierz–Pauli on the helicity plane, `fp_on_TT`) →
`blockB_eq` → `ModeData.history` (history equation `a ü − c u = 0` derived from the symbol) →
`ModeData.B_ne` → `ModeData.retained` → `lorentzian_signature` (`RetainedBlock.sign`,
`retained_return`, `Cited.SchurFrobenius`).

## Paper I, master theorem 6

`JointRealization.dimension_four`: with the history clause on the full transverse traceless block
of one mode `ξ₀ ⊥ ds` (`TTModeData`: return with generator `A` preserving the block, natural under
`SO(n)` with a continuous sign character, one returned datum whose orbit is a history of the block),
`n = 2`, `D = 4`.
Chain: `tensor_pole_master` → `tt_block_form_gen` → `ttB_eq` → `TTModeData.gen_sq`
(`a A² = c(ξ₀)` on the returned datum, derived from the symbol) → master theorem 5 (`c/a < 0`, so
`A² = −ω²` there, `ω ≠ 0`) → `commutes_with_rotations` (`Cited.SOConnected`) → `tt_all_of_one` (`tt_irr`),
`A² = −ω²` on the block → `tt_return_dimension`.


## Paper I, master theorem

`PaperI.paperI_master` (`QEG/PaperI/PaperIMaster.lean`) composes, on one `CarrierModel` and one
`JointRealization`, master theorems 1 (quadratic comparison), 2 (reciprocal response on the
regular locus), 4 (Fierz–Pauli tensor pole with nonzero coefficient), 5 (Lorentzian signature,
timelike history direction) and 6 (`D = 4`). Cited inputs: `ConstantCoefficientDimension`,
`SchurFrobenius`, `SOConnected`, `FFTOrthogonalSymbols`, `SymbolUnique`.

The field block is chained to the joint realization: `JointRealization.field_block_vacuum`
(`QEG/PaperI/HelicityBlock.lean`) reads the return generator of the TT block, which commutes with
`SO(2)` and squares to `−ω²` with `ω² = −c/a` from the symbol (`tt_gen_sq`, `tt_gen_comm`), as the
helicity rotation `!![0, −β; β, 0]`, `β² = ω²` (`helicity_generator`), and concludes with
`FieldFock.FieldState.is_vacuum` that its represented state is the Fock vacuum.

`PaperI.paperI_master_full` adds the exchange of the sheets and the Fock vacuum of the field block
(cited inputs also `QuasiFreeCriterion`).

## Link 1 of Paper I: from the postulate to the base model

The postulate is `World.SingleSubstrate` (`QEG/PaperI/FirstCause.lean`): exactly one thing is prior to every
other, where the things are the substrate and the differences between presentations, and a change
produces a difference exactly when it makes two descriptions distinct. `CarrierModel.single` is this
postulate for the quantities of the carrier (`carrierWorld`) and is its physical condition, together with the definition `F_grade`.

Descriptions follow one schema (`Kind.OneDescription`), with the relations `same` and `scaled` stated for each
kind of presentation: a description omits
the way of presenting the same recorded distinctions and a common scale, and what is read of a quantity
are the ratios of its values.

| From | Follows | Paper |
|---|---|---|
| postulate | `World.bearer_unique`, `World.uncaused_eq`, `World.no_uncaused_difference` | Prop. l. 430 (a) |
| these and the rule | `val_same`, `val_scaled` | Prop. l. 430 (b), (f) |
| `val_same`, `val_scaled` | `comparison_even`, `comparison_dilation`, `comparison_character` (the last with `R_reg`) | Lemma l. 1044 |
| definition of the primitive comparison (`CarrierModel.F_grade`, a field) | `primitive_comparison_grade_two` | Prop. l. 430 (d): **not derived from the postulate** |
| `F_grade`, `comparison_even`, `R_reg` | `CarrierModel.quadratic_comparison` | Theorem l. 1212 |
| `val_same` | `response_natural`, `CarrierModel.resp_natural` | Lemma l. 1640 (ii) |
| `val_same` | `circulation_zero`, `CarrierModel.circ_zero` | Theorem l. 1742 |
| `val_scaled` | `response_dilation`, `CarrierModel.dil` | Lemma l. 2224 |
| `UnmarkedSection.single_frames`, a further condition | `unmarked_frames`, `unmarked_points` (with Sylvester, cited) | markedness, Corollary l. 2254 |
| `UnmarkedSection.single_scale`, the postulate for the choice of one of the states `σ_λ Ḡ` («a dimensional ruler») | `UnmarkedSection.selected`, `UnmarkedSection.riemann_zero` (with the naturality of curvature, cited) | Corollary l. 2254 |
| `response_natural`, stationarity | `FlatRealization.no_cosmological_term_flat` | Corollary l. 2254, last step |

What this rests on besides the postulate are definitions: the kinds of presentations, and which of them
record the same distinctions. With them the postulate is equivalent to «one bearer, and no difference
without a change of description» (`singleSubstrate_iff`). A response with circulation violates it
(`rot_not_single`); a model with nonzero comparison and response (`plane_single`, `Witness.model`) and the
flat state (`flat_frames_single`, for `single_frames` only) satisfy the corresponding conditions. `single_frames` and `single_scale` are the postulate assumed
also for the frames and the scale of the state; they are not consequences of `CarrierModel.single`. The propositional fields of the structures of Paper I are
listed by `scripts/list-data-fields.lean`.

## Paper I on one chain

`paperI_chain` (`QEG/PaperI/PaperIChain.lean`) composes the derived pieces on one carrier `K` whose relabellings are the
diffeomorphisms of its chart acting by pullback (`ChartCarrier`), with the postulate `ChartCarrier.single`. `ChainData`
starts from the unmarked section `S`; the flat realization is the one derived from `S`
(`UnmarkedSection.toFlatRealization`), the symbol (`AnalyticData`) is that of its Hessian, the primitive block
(`PoleData`) is that of this symbol, and there is one history return, that of the field block (`FieldReturn`). The return
of each mode block `W_ξ` is its restriction (`FieldReturn.mode_ret`, `retBlock`, l. 2658-2674); what the text says
of that return is stated once for the field block (`FieldClause`), and what is read on each block (`PlaneData`: the adapted frame, the plane, the
inertia form and the history on it) is derived from it (`FieldClause.exists_plane`, `ChainData.ret`). The return of the whole TT block at `ξ₀` is the same restriction (`ChainData.exists_tt`), with
the transverse signs from the signature (`transverse_signs`) and the history clause from that of the plane
(`history_planeTT`). No hypothesis links two realizations. Conclusions: flat carrier, quadratic comparison, response
without circulation, Lorentzian signature with timelike history direction, `D = 4`, and at `ξ₀` the return generator
`β` times the quarter turn, `β² = −c(ξ₀)/a`, with the Fock vacuum as represented state. It rests on the fields of these
structures, the main ones listed below, and on the cited theorems that are its arguments. Not in the table:
`PoleData.block_ne` (the block propagates), `hAB : A ≠ B` (two transverse directions, which is the premise «nonzero primitive tensor
block» of Theorem l. 3033: `block_ne_iff`), and the regularity
fields of the section (`resp_diff`, `Gbar_reg`).

**Consistency.** The conditions of the whole chain hold together, with a nonzero response: `EH.chain_nonempty` gives a
carrier and a `ChainData` on it (`PaperI/EHChain`). It takes the cited theorems of its arguments (`InertiaOpen`, `CurvatureNatural`,
`GlobalFlatCoordinates`, `CompactFlow`, `ConstantCoefficientDimension`, `FFTOrthogonalSymbols`, `SymbolUnique`) and nothing else. The example:

* configurations: the sections `constant + compactly supported variation` of `ℝ⁴`, normed by `sup |h|` and `sup (1 + |x|)⁴ |∂h|` (`EHSpace`);
  the space is not complete, and completeness is not asked;
* relabellings: the diffeomorphisms of the chart that preserve these sections and act continuously on them, by pullback;
* response: the derivative of `∫ 𝓛(G, ∂G)`, with `√|G| R = 𝓛 + ∂_μ V^μ` (`EHDensity.scalar_density`), on the configurations
  nondegenerate at every point, and `0` elsewhere. The action is invariant (`EHAction.act_natural`, from `CurvatureNatural`) and of degree one under a common dilation
  (`act_dil`), so the postulate holds (`Superposition.single_of_potential`);
* section: `diag(1, −1, −1, −1)`, stationary (`act_stationary`); its Hessian is a density in the first derivatives (`act_hess`), whose
  transverse traceless block is a nonzero multiple of `a² − b²` (`EHChain.block_value`);
* primitive comparison: the quadratic form of the section (`EHCarrier.cmpF`). In `ChainData` the field `comparison` says that at every point the section is the comparison `F`
  in a linear frame of the chart (l. 1477-1481), that is, it has the inertia of `F`, and `section_polarization` that it is its polarization;
* return: the finite sums of modes with `R(s) = cos(ω_ξ s) + sin(ω_ξ s) J_ξ`, `J_ξ` the vector product by `ξ/|ξ|` and
  `ω_ξ = |ξ|/|ds|` (`RetWitness.fieldReturn`, `RetWitness.Fr.clause`, `chain_of_pole`).

`ChainExample` applies `paperI_chain` to it (`EH.applied`), shows that its relabellings contain the compactly supported diffeomorphisms and the
invertible affine maps (`relab_compact`, `relab_affine`), and that the represented states that conclusion 6 quantifies over, which are
not a field of `ChainData`, exist (`fock_state`, with the cited `QuasiFreeCriterion`). In every chain the response is not identically zero (`resp_ne`). With the sign taken, the
time-derivative term of the transverse traceless density at `diag(1, −1, −1, −1)` is negative (`Ld_ep`); the chain does not ask for a sign.

It is an example for consistency only: no theorem of the chain uses it. A response linear in `G − Ḡ` would not do: `ChartCarrier.single`
with `ChartSection.cont` asks for naturality under all relabellings of the chart, not only to first order. The example with response zero
(`Witness.section_nonempty`, `Witness.flat_nonempty`) is kept.

The additive coordinate of the history and its normalization `κ` are read on each block; the text has one history
parameter for the whole field block, so this assumes less.

`AnalyticData`: `K_analytic` is `R_resp` (l. 1004-1008); `K_symbol_of_trans` and `K_cont` are regularity premises that
the text uses without stating them for all `k`; `K_bound` is a technical premise for the uniqueness of the symbol.

## Clauses of the principle that enter as fields of the realization

**One statement of the postulate (22/12/2026).** `QEG/PaperI/OnePostulate.lean` states `SingleSubstrate` once, for one world `W`, and reads every quantity of the chain as a part of `W`.
`OneChain.toChain` then derives, for the table below: `law` (its postulate), `BlockReturn.junction`, `BlockReturn.single`, `nat_T`, `nat_rot`, `FieldClause.form`, `FieldState.inv`,
`FieldState.single`, and in `FieldClause.hist` the existence of the additive coordinate. Being a part is equivalent to the postulate for that reading (`World.part_iff`), so what remains
as premise is the description of each reading, and the fields listed at the head of that file. `OnePostulateWitness.lean` shows that each `ChainData` is a chain over one world and that one with nonzero response exists.

`SingleSubstrate` derives clauses (a), (c), (e) and the dilation part of (f) from the `Carrier`. The
applications of clauses (a), (b), (d) and (f) to a particular realization are not derived from it:
they enter as fields of the realization structures, listed here. A theorem that uses one of these
structures is conditional on them.

| Field | Clause read | What it amounts to | What follows |
|---|---|---|---|
| `ModeData.unmarked`, `ReturnData.unmarked` (`UnmarkedBlock`), for `n = 2` | premise of Theorem «Minimal spectral closure»: «an unmarked primitive propagating block» | The block has no datum besides those of the generated class (`Graded.PrimitiveUnmarked`) | `block_minimal_closure`, `ModeData.σ_AB` |
| `ModeData.pair`, `ReturnData.pair`, for `n ≥ 3` | none | Choice of a plane with equal signs, which exists (`exists_equal_sign_pair`) | `ModeData.σ_AB` |
| `FlatRealization.law`, `SectionRealization.law` (`ResponseLaw`) | (b), selector clause, l. 1640 (iii) | The response equals minus a source covector not determined by `G`, and no source mark is recorded (`sourceWorld`): the text applies the clause in one sentence, and the field is that sentence | `ResponseLaw.unforced`, `FlatRealization.stat` |
| `FieldState.inv` | (e): the returns return the state | Invariance of the generating functional | `FieldState.T_inv`, `FieldState.ℓ_inv` |
| `FieldState.single` | (a): the postulate for the contents of the state (`stateWorld`) | No truncated correlations and no occupation, l. 4534-4539: the text applies the principle in one sentence, and the field is that sentence | `FieldState.quasiFree`, `FieldState.is_vacuum`, `FieldState.is_fock` |
| `BlockReturn.start`, `BlockReturn.junction` | (e): «the datum is the recorded datum of the same bearer, not a replacement» (l. 622-627) | The history continued from a junction is the same history | `BlockReturn.H` with the composite law and `R_{[a,a]} = 1` (`HistoryReturn.ofHistories`) |
| `BlockReturn.single` | (b), (f): the postulate for the positions of the history (`positionWorld`), «no clock, source or boundary mark» (l. 629-634) | One sentence of the text | `positions_transitive`; with `HistoryReturn.preserving`, `one_parameter_group`, `exists_generator` |
| `BlockReturn.cont`, `BlockReturn.lin` | `R_resp` (l. 638-642); `R_{[a,b]} ∈ GL(W)` (l. 620) | Regularity and linearity of the return | the same |
| `ReturnData.nat_R`, `TTReturnData.nat_R` | (b), (e): naturality up to the unmarked orientation (l. 683-686) | One sentence of the text | exact commutation: `generator_sign`, `character_continuous`, `character_connected` |
| `ReturnData.single_form` | (e): the postulate for the recorded inertia form (`recordedFormWorld`, l. 686-688, 2592-2593) | One sentence of the text | `recorded_form_preserved` |
| `ReturnData.hhist` | one returned datum is a history (l. 2584-2585) | The history equation holds for its orbit in one normalization `κ > 0` of the coordinate | `ModeData.ofReturn`, `paperI_master_return` |
| `TTReturnData.hhist` | one returned datum of the TT block is a history (l. 2584-2585) | The history equation holds for its orbit in one normalization `κ > 0` | with `tt_irr` (the block is irreducible under `SO(n)`, a theorem; the text takes it from `ν(W) = 1`), `JointRealization.tt_gen_sq` on every datum (l. 2613-2618) |
| `PrimitiveRealization.block_prim` | premise of Theorem «Minimal spectral closure» | The scalar symbol is primitive unmarked: no datum besides those of the generated class | `degree_two` |
| `FieldReturn.BR`, `linC` | history clause for a field block (l. 571-574, 620) | The return is a strongly continuous group of linear homeomorphisms of the configuration chart, here complex (modes `e^{iξ}`) | `FieldReturn.retBlock` |
| `FieldReturn.nat_T`, `nat_rot` | (b), (e): naturality up to the unmarked orientation (l. 683-686, 2587-2592, 2667-2669) | One sentence of the text | `commT`, `mode_ret`, `retBlock_nat`; from them `ReturnData.nat_R`, `TTReturnData.nat_R` |
| `FieldReturn.mode`, `tt` | none | Definition of the retained block: at each transverse covector it has exactly the TT amplitudes (Theorem l. 2916, not linked in Lean) | `mode_ret` |
| `FieldReturn.real` | (a), l. 2990-3023 | The return acts on the real polarization block: complex amplitudes would contain `W_ξ` twice | with it `B² = −ω²` excludes `n ≥ 3` |
| `ChainData.clause` (`FieldClause.form`) | (e): the postulate for the recorded inertia form (`recordedFormWorld`, l. 2592-2593), on the whole of `W_ξ` | One sentence of the text | `FieldClause.plane_form` |
| `ChainData.clause` (`FieldClause.hist`) | history clause (l. 2659-2664): in one coordinate of the history the return depends only on the difference of positions, and `s ↦ R(s)u` is a history of the block for every `u` | One sentence of the text; the coordinate is read on each block | the generator is derived (`group_exp`, `FieldClause.generator`); `gen_scale`, `FieldClause.plane_hist` |
| `ChainData.unmarked`, for `n = 2` | premise of Theorem «Minimal spectral closure» | The transverse plane is an unmarked block, at every transverse `ξ`; this excludes the inertia `(2, 2)`, and the return then decides between Lorentzian and definite (also in `joint_selection_iff`) | `sign_eq` |
| `ChainData.comparison` | definition of `Ḡ` (l. 1477-1481) | At every point the section is the comparison `F` in a linear frame of the chart | `ChainData.section_polarization` |
| `PrimitiveOperation.single`, `ComparisonOperation.single` | (f): the postulate for the candidates of the level of the realization (`candidateWorld`), l. 850-885 | Only a discrete label is left to a candidate: that descriptions are discrete is the reading of (f), for the whole level | `PrimitiveOperation.no_coupling`, `rigid_level_selected`, `ComparisonOperation.degree_two` |
| `internal_return_nontrivial`, argument `single` | (a), (c): the postulate for the forms with which the represented relations hold (`formWorld`), l. 4250-4270 | The represented data are the operators and their product; the comparison with the realization that adds a second operation, clause (c), is in the definition of the world | `form_recorded`, `ħ ≠ 0` |
| `ChartSection.cont` | `R_resp` | Continuity of the pullback on the configuration space | `ChartSection.pullDiff` |

That relabellings act on configurations by pullback is a field of `SectionRealization` (`pullDiff`); on the carrier whose
relabellings are the diffeomorphisms of the chart it is a theorem (`ChartSection.pullDiff`), from the continuity of the
pullback on the configuration space (`ChartSection.cont`, `R_resp`) for the relabellings that the text uses
(`Admissible`). The calculus of the configuration space is a field (`SectionRealization.smooth`, `R_resp`); the first-order action of a flow is
then a theorem (`Hann.lie_deriv`, `Hann.flow_deriv`, `SectionRealization.toFlat`, l. 1694-1698), with the existence of
the flow of a compactly supported field cited (`Hann.Cited.CompactFlow`).

The propagating block (23/12/2026). `OneChain.blocks` reads every complete reduction of a transverse block in `W`: quantities its free Cauchy data, description the generated terms. `unmarkedBlock_of_postulate` derives that the block is primitive unmarked, which was a field before.

The order of changes (23/12/2026). `OneChain.orders` reads each entry of the Hessian symbol in `W`: presentations its amplitudes, description its Taylor data at the primitive zero, quantity its value. With the postulate (`poly_of_order`) the homogeneous symbol is a polynomial; `K_analytic` is no longer a field.

The propagating block (23/12/2026). `OneChain.poleRead` and `OneChain.histRead` read the block's Cauchy data and histories in `W`; the postulate gives degree ≤ 1 (`free_le_generated`) and a nonzero block (`no_free_history`). `block_prim` and `block_ne` are no longer fields.

## Gravity–electromagnetism paper (23/12/2026)

`Unification/Chain/Master` joins the paper to `World.SingleSubstrate`:

* `OnePostulate` (Paper I) → `JointDensity` → `GradeTwo`, `Invariants` → `JointForm` → `JointAction`, `CarrierHessian`, `Curvature` → `Selection` →
  `Signature` → `EinsteinMaxwell` → `FieldEquations` → `Palatini`, `HilbertVariation` → `Einstein` → `Constants`;
* `OnePostulate` → `ReturnCircle`, `PhaseOrigin`;
* `Signature` → `NullFrame` → `Radiative` → `CarrierFlux` (the symplectic form of the carrier, from its symbol) → `SourceQuantum`;
* `Selection` (with `Order`) → `SymbolLine` → `Modulus` → `Calibration`: the common sign of `G_N` and `α`, and `z ≠ 0`;
* `OnePostulate` → `PhaseSeed` → `PhaseHistory` → `PhaseFast` → `StaticConstants`: the value of `α` and `𝒢 K_e = 3/5` (Paper III). This branch does not use the joint
  action; `FieldEquations` → `StaticField` gives the static field of the action, and the two meet in `em_identification`: the static fields of the action are read as the response of the phase line, and the postulate gives them one continuation after a return;
* `StaticConstants` → `MetricHandoff`: the metric contact `𝒟_G` and the static constants in the units of the joint action;
* `Example`: the hypotheses can be fulfilled together, over one world.

The premises that are not the postulate are listed in `CORRESPONDENCE.md`, section «Gravity–electromagnetism paper: one chain from
the postulate of Paper I». The older modules of `QEG/Unification` that start from the data of their own statements remain in the
library, with `unification_master`.
