# Paper IV and its Supplement, statement by statement

Text: `IV_v20261218_redondeo/QEG_Paper_IV_v85_MAIN.tex` (main, v85) and `QEG_Paper_IV_v84_SUPPLEMENTAL.tex` (Supplement, v84, unchanged in v85); line numbers of those files. Statement numbers are computed from the shared theorem counter of each section (Introduction = 1).

Status codes as in `AUDIT_PAPER_III.md`:
* **F**: the Lean statement is the one of the text, it is proved, and each hypothesis is an earlier F theorem, standard theory cited in `CITED.md`, a definition or supposition of the statement, or a declared exclusion; everything hangs from `World.SingleSubstrate`.
* **S**: a Lean statement exists (`CORRESPONDENCE.md`, Paper IV blocks) but neither its match with the text nor its starting point has been checked. It must not be read as complete.
* **P**: partial, with the missing sentence named; **H**: something the text derives enters as a field, a hypothesis or a separate postulate; **N**: absent; **T**: definition or convention.

Results from a previous manuscript (environment `previous`) are rows: they are F once the row they cite is F and the wording matches.

**Structural finding (inventory, 27/12/2026).** The existing Paper IV modules (69 under `QEG/PaperIV`) were written before the chain from `World.SingleSubstrate`. Most are neutral mathematics whose physical inputs enter as hypotheses; the α-dependent readings go through `QEG.Principle.later_papers_master` and the closed-form `alphaQEG` of the earlier principle (`QEG.Principle`), and four modules use the earlier layer directly (`ChargedFactors`, `LiteralCarrier`, `Numerics`, `CubeL2`). Every S row has therefore to be re-rooted: physical inputs derived from the chain (Papers I–III, G&E, CJP, all audited F), α from the derived return (`PhaseCarrier.returned`, Paper III row 5172), and no constant of `QEG.Gravity` or of `QEG.Principle` outside Compositions/SingleSubstrate (`scripts/old_layer_check.lean`).

Total: F 10, S 190, P 0, H 0, N 83, T 0 (283 statements). Main paper: F 10, S 121, N 64. Supplement: F 0, S 69, N 19.

## Main paper

| Line | Statement | Lean | Status | Notes |
|---|---|---|---|---|
| 1638 | Previous | Paper I rows 430 (Prop 3.2), 708 (Prop 3.4), 729 (Cor 3.5), 743 (Cor 3.6), 3414 (Lemma 5.24), S 745 (Cor S5.5) (F) | F | (a) primitive congruence and (b) generated projectors are Paper I rows 430, 708, 729, 743; (c) one modulus `𝕂 = κ𝕂̂`, homogeneity of pullback, inverse and Schur complement and the unit residue `ĥ_V = g_V` are Paper I row 3414 (`pullback_modulus`, `inverse_modulus`, `schur_modulus`, `self_calibration_from_bareness`, `dewitt_on_realization`); the DeWitt form on the symmetric-tensor block is row 3414 (`dewitt_trace_line_matrix`) with row S 745; wording matches
| 1702 | Lemma 3.1: Congruence invariants of a single positive form are constant | `posDef_factor`, `congruence_invariant_const` | F | Pure linear algebra on the supposition of the statement (congruence invariance): `L = G₁^{-1/2}G₂^{1/2}` maps `G₁` to `G₂` (`posDef_factor`, `congruence_invariant_const`, via `Bᵀ B` factorizations)
| 1730 | Theorem 3.2: The finite-strain comparison chart | `refinement_semigroup`, `semigroup_exp`, `homline_conj`, `strain`, `strain_line`, `strain_exp`, `strain_of_exp`, `strain_symm`, `chart_unique`, `strain_conj`, `strain_reversal` (`PaperIV/LogStrain`) | F | Cocycle and refinement give `R_{s+t} = R_sR_t`, `R₀ = 1` (`refinement_semigroup`); differentiability gives `R_t = exp(tḠ⁻¹X)` (`semigroup_exp`) and conjugation by `Ḡ^{1/2}` the homogeneous line (`homline_conj`); `log` is a bijection from positive to symmetric matrices (`strain_exp`, `strain_of_exp`, `strain_symm`), exactly homogeneous on every line, `E(exp tX) = tX` (`strain_line`), so its derivative along every line is the whitened increment, which is the Fréchet differential since the logarithm is analytic on positive matrices (CITED, Higham Ch. 11); uniqueness among charts with that differential and exact homogeneity (`chart_unique`); a common change of presentation acts by orthogonal conjugation (`strain_conj`); reversal `E(Ḡ|G) = −O E(G|Ḡ) Oᵀ` from the polar decomposition (`strain_reversal`)
| 1774 | Proposition 3.3: Complete isotropic scalar invariants | `inv1`, `inv2`, `inv3`, `tracefree`, `invariants_scaling`; `tf_invariants`, `power_sums_of_invariants`, `newton_three`, `eigen_multiset`, `symmetric_factor`, `factor_through_invariants`, `reversal_invariants`, `volume_invariant` | F | Whitening by `Ḡ^{-1/2}`, orthogonal diagonalization (spectral theorem) with `strain_conj`, and invariance under eigenvalue permutations reduce a congruence-invariant scalar to a symmetric function of the three logarithmic eigenvalues (`strain_conj`); Newton's identities and the invertible change between power sums and `(I₁, I₂, I₃)` (`power_sums_of_invariants`, `newton_three`, `eigen_multiset`, `symmetric_factor`, `factor_through_invariants`, `tf_invariants`); reversal `(I₁, I₂, I₃) ↦ (−I₁, I₂, −I₃)` (`reversal_invariants`, `strain_record_homogeneous`); `tr log A = log det A` and the volume ratio (`volume_invariant`, `det_exp_symm`)
| 1814 | Previous | long II 13.2, 13.3, 13.4, 13.5 = AFLB rows 2498, 2540, 2588, 2636 (F; 2588 and 2636 with the declared exclusion `unproduced` of the Paper II audit); Paper II `SameDatumPort.storage`, `PrimitiveExtension.no_bare_tail`, `PrimitiveExtension.exact_quartic` | F | Orthogonal decomposition `u = Bq + w`, storage `q²/(2DD*)`, minimizer `Bq`, `c₄ = 1/(2DD*)`, `W_prim = c₄Q²` with quartic homogeneity: the audited Paper II rows (Thm 9.3, Lemma 9.4, Thm 9.5 of the AFLB text); the exclusion `unproduced` is inherited as declared there; `c_Q` is the coefficient `c₂` of the long text
| 1856 | Previous: {generated trace--shear record, \cite[Theorem~7.5 and Proposition~7.7 | Paper III rows 4080 (Thm 7.5), 4312 (Prop 7.7), 3895 (Lemma 7.2) (F) | F | Trace–shear split, trace determination `I₁ = √3τ`, record `Q_src = 3τ² + ‖S‖²`, storage `c₄Q_src²` with ray `(9,6,1)` and invariance under `(D, q) ↦ (aD, aq)`: Paper III rows 4080 and 4312 (`trace_source`, `recordQ_eq`, `comp_shear`, `stored_quartic`), frame record row 3895
| 1891 | Proposition 3.4: Refinement chart and the finite-strain record | `refinement_semigroup`, `strain_line`, `chart_unique`, `Qsrc`, `Qsrc_smul`, `record_line` (`PaperIV/LogStrain`); Paper I row 430 (F); rows 1730, 1814, 1856; `Qsrc_eq_recordQ` (`PaperIV/RecordBridge`); Paper I rows 708, 729 | F | Refinement orbits through `Ḡ` are the homogeneous lines: the step from `G_s` to `G_{s+t}` and from `Ḡ` to `G_t` are not distinguished by any selector (reading of Paper I row 430, Prop 3.2 (a), (b), with rows 708, 729 turning indistinguishability into equal values: `hstage` of `refinement_semigroup`; the homogeneous lines of row 1730 satisfy it); by row 1730 the chart linear on these lines is `E(G|Ḡ)` (`chart_unique`); the record on the whitened space is the chain record (row 1856), and `Qsrc` is that record on symmetric strains (`Qsrc_eq_recordQ`, from `recordQ_eq`), so `q(G) = Q_src(E(G|Ḡ))` and `q(G_t) = t²q(G₁)` (`record_line`, `Qsrc_smul`)
| 1931 | Theorem 3.5: Stored quartic of the generated record at finite strain | `strain_record_homogeneous`, `inv1`, `inv2` (`PaperIV/Carrier`); `Qsrc`, `quartic_line`, `Qsrc_conj_invariant`, `strain_conj` (`PaperIV/LogStrain`); rows 1814, 1856, 1891; `Qsrc_eq_recordQ`, `Qsrc_trace_shear` (`PaperIV/RecordBridge`) | F | `Q_src = I₁² + I₂` holds by definition of `Qsrc` (`inv1`, `inv2`); `Qsrc` is the chain record `recordQ 1` on symmetric strains (`Qsrc_eq_recordQ`), and with `E = τb_Θ + S` it is `3τ² + |S|²` (`Qsrc_trace_shear`, from `cell_record`), i.e. `I₁ = √3τ`, `I₂ = tr S²` (row 1856); storage `c₄q²` (row 1814); a common congruence conjugates `E` orthogonally (`strain_conj`) and leaves `Q_src` unchanged (`Qsrc_conj_invariant`); degree four on comparison lines (`quartic_line`, `strain_record_homogeneous`)
| 1959 | Previous | `shear_massless`, `trace_sq_pos`, `tt_element` (`PaperIV/ShearProvenance`); Paper I rows 3414 (`pullback_modulus`, `inverse_modulus`, `schur_modulus`), S 759 (`projector_provenance`) (F); CITED (O(d)-invariant tensors, Weyl; Schur) | F | (a) long II 15.2: an `O(3)`-invariant quadratic on the irreducible traceless block is `½m_S² tr S²` (Schur, CITED); vanishing on a nonzero TT element (`tt_element` for `e₃`; rotations give every direction) forces `m_S² = 0` because `tr S² > 0` (`trace_sq_pos`, `shear_massless`); (b) long II 15.3: the four inheritance operations and `𝕂 = κ𝕂̂` are Paper I rows 3414 and S 759, as mapped in the Paper III audit
| 1987 | Previous: {primitive TT block, compact return and orbit action, \cite[Theorems~5.10, 5.20, 5.21 and~6.6 and Proposition~5.19 | Paper I rows 2431 (Thm 5.10), 2990 (Prop 5.19), 3047 (Thm 5.20), 3193 (Thm 5.21), 4102 (Thm 6.6) (F) | F | One massless pole with two TT polarizations and cone `q_G = 0` (rows 2431, 3193), return on the TT datum with `I² = −1` and `d = 3` (rows 2990, 3047), winding group `ℤ` and action scaling `λ²J` under amplitude scaling (row 4102); wording matches
| 2037 | Proposition 3.6: Primitive potential of the literal spatial carrier | `LiteralCarrier.OnSite`, `physical_invariant`, `onsite_forced`, `TraceData`, `TraceCandidate`, `trace_weight_selected`, `onsite_weight_forced`, `Vlit`, `pure_trace`, `ray`, `hessian_origin`, `hessian_traceless` (module `LiteralCarrier`) | S |  |
| 2120 | Corollary 3.7: Algebraic quadratic terms on the literal carrier | `Volumetric.invariant_quadratic_volumetric`, `so3_invariant_volumetric`, `orthogonal_of_special`, `fd_expand`, `conj01`, `conj12` (module `Volumetric`); `LiteralCarrier.onsite_forced` | S |  |
| 2142 | Proposition 3.8: The $(9,6,1)$ source quartic and its Hessian | `source_ray`, `source_quartic_hessian`, `source_quartic_posdef`; `EnergyReduction.trace_powers`, `det_cocycle`, `marked_chart`, `port_derivative_sign`, `complete_square`, `quartic_feedback`, `pencil_slope`, `constrained_hessian`, `port_first`, `port_second`, `fixed_port`, `effort_matching`, `mixed_response`, `port_density_pos`, `density_contracts`, `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude` (module `EnergyReduction`) | S |  |
| 2197 | Proposition 3.9: Chain rule, Schur complement and mixed vertices | `schur_completed_square`, `polarization_vertex`; `QEG.PaperIV.Partials.second_variation` | S |  |
| 2245 | Proposition 3.10 | — | N |  |
| 2310 | Theorem 3.11: Exact stationary and dynamical reduction of a single energy | — | N |  |
| 2413 | Proposition 3.12: One constrained carrier Hessian and its moving Riesz port | `EnergyReduction.trace_powers`, `det_cocycle`, `marked_chart`, `port_derivative_sign`, `complete_square`, `quartic_feedback`, `pencil_slope`, `constrained_hessian`, `port_first`, `port_second`, `fixed_port`, `effort_matching`, `mixed_response`, `port_density_pos`, `density_contracts`, `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude` (module `EnergyReduction`) | S |  |
| 2499 | Previous: {regional gluing, \cite[Supplementary Material, Sect.~S5, Proposition~S5.2 | — | N |  |
| 2510 | Theorem 3.13: Exact marked gluing, boundary effort and stationary elimination | — | N |  |
| 2629 | Previous: {common-cone scalar channel and principal form, \cite[Definition~11.2 and Lemma~11.3 | — | N |  |
| 2645 | Theorem 3.14: Generalized masses of a reducing block | `GeneralizedMasses.generalized_det`, `generalized_eigen_iff`, `mass_psd_iff`, `coordinate_invariance` (module `GeneralizedMasses`), `green_lap_Ym`; `null_cone_proportional`, `affine_pencil` | S |  |
| 2731 | Previous: {carrier sector lattice, \cite[Supplementary Material, Sect.~S2, Proposition~S2.1 | — | N |  |
| 2759 | Corollary 3.15 | — | N |  |
| 2826 | Theorem 3.16: Source record, tensorial occupancy and TT amplitude | `EnergyReduction.trace_powers`, `det_cocycle`, `marked_chart`, `port_derivative_sign`, `complete_square`, `quartic_feedback`, `pencil_slope`, `constrained_hessian`, `port_first`, `port_second`, `fixed_port`, `effort_matching`, `mixed_response`, `port_density_pos`, `density_contracts`, `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude` (module `EnergyReduction`) | S |  |
| 2895 | Proposition 3.17: One energy for all state classes | `OneEnergy.stationary_rescale`, `ratio_rescale` (module `OneEnergy`) | S |  |
| 2945 | Previous | — | N |  |
| 2993 | Previous | — | N |  |
| 3080 | Lemma 4.1: The weight-two plane and its exact norm | `wS`, `rotZ`, `weight_two_plane` | S |  |
| 3104 | Lemma 4.2: Exact quartic storage on the source plane | `plane_storage`; `ChargedJet.moving_quartic`, `weight_intertwiner`, `even_reduced`, `feedback_sign`, `common_cone`, `plane_storage` (module `ChargedJet`); Y | S |  |
| 3143 | Lemma : Primitive neutral-completion minimum on the charged plane | — | N |  |
| 3173 | Proposition 4.3: Trace coordinate in the affine marked chart | `plane_logdet`, `plane_affine_posdef`; Y | S |  |
| 3199 | Theorem 4.4: Identification of the polarization and regional phase lines | `LineIdentification.gauge_shift`, `trivializing_gauge`, `holonomy_condition`, `tensor_det_character`, `link_right_action` (module `LineIdentification`) | S |  |
| 3243 | Lemma 4.5: Criterion for a parallel line identification | `LineIdentification.gauge_shift`, `trivializing_gauge`, `holonomy_condition`, `tensor_det_character`, `link_right_action` (module `LineIdentification`) | S |  |
| 3290 | Previous: {central character and exact orbit--character matching, \cite[Theorem~6.7, Lemma~6.8, Corollary~6.9 and Proposition~6.14 | — | N |  |
| 3317 | Theorem 4.6 | `vortex_flux_charts` | S |  |
| 3424 | Theorem 4.7 | — | N |  |
| 3497 | Proposition 4.8: Gauss variational principle across an interface | `gauss_radial`; `gauss_variational` | S |  |
| 3571 | Proposition 4.9: Mixed metric--phase response of the Maxwell action | `MixedMetric.raise`, `triple`, `raise_deriv`, `christoffel_free`, `conformal_bracket`, `raise_zero` (module `MixedMetric`) | S |  |
| 3602 | Corollary 4.10: Thomson shell on a prescribed ball | — | N |  |
| 3656 | Theorem 4.11: Prescribed-norm multiplier and completed square | `prescribed_norm`, `prescribed_norm_curvature` | S |  |
| 3688 | Lemma 4.12: Phase charge and amplitude norm on the charged plane | `phase_moment_conserved`, `norm_second_derivative`, `constant_norm_rotor`; `autonomous_unique`, `rotorField`, `rotorField_contDiff`, `rotor_of_initial` (module `RotorUniqueness`) | S |  |
| 3738 | Proposition 4.13: The prescribed norm is the charge of a co-rotating condensate | `corotating`, `charge_strictMono` | S |  |
| 3785 | Corollary 4.14 | — | N |  |
| 3808 | Proposition 4.15 | — | N |  |
| 3870 | Proposition 4.16: Logarithmic cost of an unscreened winding | `unscreened_log`; `unscreened_liminf` | S |  |
| 3904 | Proposition 4.17: Charge-one connection and limiting flux | `LimitingFlux.flux_finite`, `covariant_bound`, `defect_of_covariant`, `flux_limit` (module `LimitingFlux`) | S |  |
| 3955 | Proposition 4.18: Abelian--Higgs form of the populated charged plane | `ChargedJet.moving_quartic`, `weight_intertwiner`, `even_reduced`, `feedback_sign`, `common_cone`, `plane_storage` (module `ChargedJet`) | S |  |
| 4018 | Proposition 4.19: Radial and vector masses | `critical_coupling` | S |  |
| 4040 | Lemma 4.20: Critical-coupling criterion | `critical_coupling` | S |  |
| 4085 | Proposition 4.21: Critical charged defect | `Vortex.CriticalData.critical_from_static_return`, `rieszMag_min`, `portRead_min`, `ofStaticReturn` (module `CriticalVortex`) | S |  |
| 4151 | Lemma 4.22 | — | N |  |
| 4191 | Theorem 4.23: Charged jet of the stationary reduced energy | `ChargedJet.moving_quartic`, `weight_intertwiner`, `even_reduced`, `feedback_sign`, `common_cone`, `plane_storage` (module `ChargedJet`); `resolvent_continuousAt`, `schur_remainder_continuous` | S |  |
| 4286 | Theorem 4.24: Vacuum masses and the global Bogomolny completion | `bogomolny_potential`, `bogomolny_gradient`, `bps_condition`; `LimitingFlux.deficit_normalized`, `total_deficit`; `VortexEnergy.augmented_split`, `multiplier_shift`, `quartic_relative`, `quartic_multiplier`, `quartic_vortex_energy`, `norm_below` (module `VortexEnergy`), `QEG.Cited.JaffeTaubesSubunit` | S |  |
| 4425 | Lemma 4.25: Common cone of the charged plane | `ChargedJet.moving_quartic`, `weight_intertwiner`, `even_reduced`, `feedback_sign`, `common_cone`, `plane_storage` (module `ChargedJet`) | S |  |
| 4454 | Theorem 4.26 | — | N |  |
| 4555 | Theorem 4.28: Existence and stability of the critical vortex | `Vortex.CriticalData.critical_vortex`, `critical_points_bogomolny`, `zero_modes_dim`, `zeroModes_scale` | S |  |
| 4608 | Corollary 4.29: Charge conjugation | — | N |  |
| 4636 | Corollary 4.31: The shape mode lies in the unit-flux class | `Vortex.CriticalData.flux_constant_path`, `QEG.Cited.AHField.flux_constant`; `ShapeMode.amplitude_limit`, `perturbed_lift`, `winding_stable`, `circulation_limit` (module `ShapeModeClass`) | S |  |
| 4655 | Theorem 4.32: Norm deficit of a critical vortex | `norm_deficit_scaling`; `LimitingFlux.deficit_normalized`, `deficit_normalized_minus`, `total_deficit`, `norm_scale_unique`; `LimitingFlux.deficit_normalized`, `total_deficit`; `VortexEnergy.augmented_split`, `multiplier_shift`, `quartic_relative`, `quartic_multiplier`, `quartic_vortex_energy`, `norm_below` (module `VortexEnergy`), `QEG.Cited.JaffeTaubesSubunit` | S |  |
| 4692 | Lemma 4.33: Relative energy on the prescribed-norm shell | `shell_relative_energy`; `NormShell.shell_multiplier`, `potential_second`, `phase_zero_mode` (module `NormShell`) | S |  |
| 4717 | Theorem 4.34: Fixed-norm recovery of the critical vortex | `norm_deficit_scaling`; `LimitingFlux.deficit_normalized`, `deficit_normalized_minus`, `total_deficit`, `norm_scale_unique`; `LimitingFlux.deficit_normalized`, `total_deficit`; `VortexEnergy.augmented_split`, `multiplier_shift`, `quartic_relative`, `quartic_multiplier`, `quartic_vortex_energy`, `norm_below` (module `VortexEnergy`), `QEG.Cited.JaffeTaubesSubunit`; `norm_condition`, `compensator_root`, `compField_zeros`, `compField_trace` | S |  |
| 4877 | Previous: {primitive action unit, common central action and oscillator levels, \cite[Theorem~4.10 | — | N |  |
| 4918 | Proposition 5.1: Scalar Sturm--Liouville fluctuation theorem | — | N |  |
| 4974 | Proposition 5.2: The orbit of an unoriented axis | `director_charged_coordinate` | S |  |
| 4999 | Theorem 5.3: Director loops, hedgehog degree, and monodromy | — | N |  |
| 5033 | Proposition 5.4: Real-plane monodromy and local phase | `DirectorPlane.halfturn_action`, `quarterturn_action`, `monodromy_anticommutes`, `character_square`, `multiplier_null`, `antipodal_degree_three` (module `DirectorPlane`) | S |  |
| 5063 | Theorem 5.5: Global complex structure on the director charged plane | `LineIdentification.gauge_shift`, `trivializing_gauge`, `holonomy_condition`, `tensor_det_character`, `link_right_action` (module `LineIdentification`) | S |  |
| 5112 | Lemma 5.6: Flat unitary characters of a $\mathbb Z_2$ fundamental group | `z2_characters` | S |  |
| 5137 | Theorem 5.7: Normal-disk contraction of the geometric director | — | N |  |
| 5157 | Proposition 5.8: Flat characters of the director orbit and its disk bundles | `DirectorPlane.halfturn_action`, `quarterturn_action`, `monodromy_anticommutes`, `character_square`, `multiplier_null`, `antipodal_degree_three` (module `DirectorPlane`) | S |  |
| 5189 | Proposition 5.9: The three-dimensional carrier integer | `DirectorPlane.halfturn_action`, `quarterturn_action`, `monodromy_anticommutes`, `character_square`, `multiplier_null`, `antipodal_degree_three` (module `DirectorPlane`) | S |  |
| 5207 | Proposition 5.10: Loop groups of the regular carrier sectors | — | N |  |
| 5263 | Lemma 5.11: Rotation-equivariant representatives of every carrier degree | — | N |  |
| 5300 | Proposition 5.12: Independence of the three topological labels | — | N |  |
| 5378 | Previous: {spin connection, complex scalars and the primitive character, \cite[Theorem~3.11 and Corollary~6.4; Supplementary Material, Sect.~S5, Corollary~S5.1 | — | N |  |
| 5445 | Proposition 6.1: Contractibility of the physical rotation loop | `tensor_two_pi`; `rotation_loop_null`; `qloop_unit`, `rotation_loop_null_Gm` | S |  |
| 5469 | Theorem 6.2: Rotation multiplier of the flat characters | `DirectorPlane.halfturn_action`, `quarterturn_action`, `monodromy_anticommutes`, `character_square`, `multiplier_null`, `antipodal_degree_three` (module `DirectorPlane`) | S |  |
| 5491 | Proposition 6.3: Spinorial matter | `clifford_even_dim`, `pauli_clifford` | S |  |
| 5539 | Proposition 6.4: Primitive nontrivial topological classes | — | N |  |
| 5564 | Proposition 6.5: Clifford square root of the Lorentzian scalar symbol | `pauli_anticomm`, `clifford`, `symbol_square_general`, `symbol_square`, `dirac_factor` | S |  |
| 5643 | Corollary 6.6: Minimal Pauli magnetic moment | `pauli_square`, `gyromagnetic` | S |  |
| 5686 | Proposition 6.7: Vector Ward identity of the comparison Dirac action | — | N |  |
| 5718 | Corollary 6.8: Dirac--Maxwell form of an isolated charged spinorial defect | — | N |  |
| 5765 | Theorem : Radiative gyromagnetic series | — | N |  |
| 5904 | Theorem 6.9: Index of the two-component comparison vortex | — | N |  |
| 6007 | Previous: {carrier decomposition, trace--shear split and little group, \cite[Eqs.~(15.1)--(15.2) | — | N |  |
| 6062 | Lemma 7.1: Exact reconstruction, norm, and little-group weights | `recon`, `shear_reconstruction`, `shear_coordinates`, `shear_weights`, `shear_axis_flip` | S |  |
| 6129 | Theorem 7.2: Neutral completion at fixed source record | `neutral_completion` | S |  |
| 6169 | Proposition 7.3: Shell-locked Hessian at the neutral exterior | `shell_locked_hessian`, `shell_locked_kernel` | S |  |
| 6212 | Theorem 7.4: Characteristic classes and Pin structures of the triplet bundle | `TripletClasses.triplet_sw`, `pin_minus`, `a_sq_ne_zero`, `pin_count`, `plane_inverse`, `plane_classes` (module `TripletClasses`) | S |  |
| 6250 | Corollary 7.5: Consistency with the charged-plane monodromy | `TripletClasses.triplet_sw`, `pin_minus`, `a_sq_ne_zero`, `pin_count`, `plane_inverse`, `plane_classes` (module `TripletClasses`) | S |  |
| 6265 | Lemma 7.6: Generated source quartic in the marked splitting | `trace_shear_norm`, `triplet_quartic_split`; `EnergyReduction.trace_powers`, `det_cocycle`, `marked_chart`, `port_derivative_sign`, `complete_square`, `quartic_feedback`, `pencil_slope`, `constrained_hessian`, `port_first`, `port_second`, `fixed_port`, `effort_matching`, `mixed_response`, `port_density_pos`, `density_contracts`, `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude` (module `EnergyReduction`) | S |  |
| 6299 | Theorem 7.7: Exact little-group multiplicities and the mass pencil | `triplet_equivariant`, `triplet_invariant`, `triplet_pencil_det`, `triplet_spectrum`, `triplet_stability`, `triplet_degeneracy` | S |  |
| 6342 | Lemma 7.8: Equivariant elimination retains the $1+2$ decomposition | `schur_elimination`; `schur_equivariant`, `triplet_commutant` | S |  |
| 6403 | Proposition 7.9: Projected carrier-frame connection and curvature | `IncidenceAndFrames.incidence_dim`, `uniform_mean`, `orbit_haar`, `frame_change`, `cube_coupling`, `onshell_angle`, `spectral_moments` (module `IncidenceAndFrames`), `QEG.PaperIV.ChargedFactors.invariant_weight_const`; `projected_curvature` | S |  |
| 6446 | Theorem 7.10: Spin lifts of the oriented triplet bundle | `spinU_adjoint_core`, `spinU_adjoint`, `spinU_two_pi` | S |  |
| 6503 | Proposition 8.1: Virial identity for the stated three-term functional | `virial`, `virial_two`, `virial_three` | S |  |
| 6558 | Theorem 8.2: Exact tension at critical coupling | — | N |  |
| 6592 | Proposition 8.3: Conserved flux on a source-free tube | `winding_flux` | S |  |
| 6654 | Theorem 8.4: Linear tube-energy laws in a fixed-flux class | `tube_energy_bound`; `tube_bounds`; `comparison_energy`, `tube_bounds_derived` | S |  |
| 6754 | Proposition 8.5: Yukawa cross-energy and the regulated point-source limit | `selfE_scaling`, `tendsto_selfE`, `coulomb_self_pos`, `yukawa_fundamental_solution`, `yukawa_potential_weak`, `yukawa_helmholtz`, `point_source_limit`, `yukawa_point_source`, `yukawa_tail` | S |  |
| 6820 | Proposition 8.6: Spherical zero-point pressure | `zero_point_pressure`, `dirichlet_first_zero` | S |  |
| 6872 | Previous: {scalar multiplicity plane and Klein--Gordon reduction, \cite[Supplementary Material, Sect.~S5, Proposition~S5.3 | — | N |  |
| 6923 | Lemma 9.1: First and second differentials of relative volume | `det_one_add_smul_three`, `relative_volume_factor`, `logdet_differentials`, `logdet_local`, `second_deriv_comp`, `scalar_port_hessian` | S |  |
| 6947 | Proposition 9.2: The spatial trace channel | `trace_channel`, `invariant_trace_line` | S |  |
| 6992 | Lemma 9.3: Trace eigenline criterion on the scalar plane | `trace_eigenline` | S |  |
| 7042 | Theorem 9.4: Triplet, scalar-port and gauge squared inverse ranges | `triplet_gauge_masses`; `det_one_add_traceless`, `trace_affine_series`, `scalar_port_coefficient` | S |  |
| 7112 | Theorem 9.5: Generalized spectrum of the scalar plane | `two_scalar_spectrum` | S |  |
| 7150 | Proposition 9.6: Inclusion and Schur reduction of the scalar pencil | `scalar_schur_static`, `scalar_quadratic_pencil`, `pencil_transpose`; `EnergyReduction.trace_powers`, `det_cocycle`, `marked_chart`, `port_derivative_sign`, `complete_square`, `quartic_feedback`, `pencil_slope`, `constrained_hessian`, `port_first`, `port_second`, `fixed_port`, `effort_matching`, `mixed_response`, `port_density_pos`, `density_contracts`, `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude` (module `EnergyReduction`) | S |  |
| 7230 | Previous: {phase connections and their gauge law, \cite[Theorem~6.7, Proposition~6.10 and Theorem~6.24 | — | N |  |
| 7254 | Proposition 9.7: Gauge-invariant vector mass terms | `no_proca`, `higgs_vector_mass` | S |  |
| 7287 | Proposition 9.8: Stationary defect--trace coupling and scalar exchange | `trace_coupling`, `channel_decomposition`; `yukawa_fundamental_solution_at`, `yukawa_potential_weak`, `yukawa_symbol` | S |  |
| 7344 | Previous: {torsional and impedance master functions, \cite[Theorem~8.21 | — | N |  |
| 7414 | Previous: {fine-structure return, \cite[Theorems~7.20 and~7.22 | — | N |  |
| 7455 | Proposition 10.1: Isotropic incidence trace | `incidence_trace`, `transverse_trace` | S |  |
| 7483 | Theorem 10.2: Scalar storage port and marked incidence Gram | `StoragePort.D`, `B`, `DB`, `B_perp_ker`, `min_norm`, `stored_energy`, `gram`, `gram_rank_le_one`, `frame_rank` (module `StoragePort`), `transverse_trace` | S |  |
| 7534 | Lemma 10.3: Continuous positive character on a lifted path | `positive_character` | S |  |
| 7565 | Previous: {primitive Cayley transfer, \cite[Proposition~6.26, Theorem~6.27 and Remark~6.28 | — | N |  |
| 7588 | Lemma 10.4: Rank-one boundary Cayley transfer | `cayley_transfer` | S |  |
| 7613 | Lemma 10.5: Isotropic transverse retention | `transverse_retention`, `retention_trace` | S |  |
| 7642 | Lemma 10.6: Constitutive polarity | — | N |  |
| 7658 | Lemma 10.7: Sequential and averaged orbit measures | `MarkedReading.sequential_composition`, `normalized_mean_invariant`, `single_insertion_weight`, `primitive_ladder`, `polarity`, `traversal_selected`, `cayley`, `hasDerivAt_sqrt_cayley`, `node_impedance` (module `MarkedReading`); `ChargedFactors.invariant_weight_const`, `unit_weight_forced`, `unit_incidence_forced`, `self_return_weight`, `no_transported_factor`, `legendre_quadratic`, `localization_weight`, `closed_return`, `terminal_return`, `muon_from_factors`, `tau_from_factors` (module `ChargedFactors`) | S |  |
| 7683 | Proposition 10.8: Forced reading of a marked construction | `MarkedReading.sequential_composition`, `normalized_mean_invariant`, `single_insertion_weight`, `primitive_ladder`, `polarity`, `traversal_selected`, `cayley`, `hasDerivAt_sqrt_cayley`, `node_impedance` (module `MarkedReading`); `ChargedFactors.invariant_weight_const`, `unit_weight_forced`, `unit_incidence_forced`, `self_return_weight`, `no_transported_factor`, `legendre_quadratic`, `localization_weight`, `closed_return`, `terminal_return`, `muon_from_factors`, `tau_from_factors` (module `ChargedFactors`) | S |  |
| 7750 | Proposition 10.9: Protected labels of the primitive charged sector | — | N |  |
| 7788 | Proposition 10.11: Return factors of the charged constructions | `MarkedReading.sequential_composition`, `normalized_mean_invariant`, `single_insertion_weight`, `primitive_ladder`, `polarity`, `traversal_selected`, `cayley`, `hasDerivAt_sqrt_cayley`, `node_impedance` (module `MarkedReading`); `ChargedFactors.invariant_weight_const`, `unit_weight_forced`, `unit_incidence_forced`, `self_return_weight`, `no_transported_factor`, `legendre_quadratic`, `localization_weight`, `closed_return`, `terminal_return`, `muon_from_factors`, `tau_from_factors` (module `ChargedFactors`) | S |  |
| 7922 | Physical identification 10.13: Charged family | — | N |  |
| 7940 | Proposition 10.14: Localization weight of the isotropic closure | `localization_weight` | S |  |
| 7956 | Lemma 10.15: Cayley node transfer | `node_transfer`; `node_series` | S |  |
| 7983 | Proposition 10.16: Core and Cayley interface characters | `FZ_series`, `FZinv_series`, `interface_characters` | S |  |
| 8013 | Previous: {completed impedance character, \cite[Theorems~8.11 and~8.28 | — | N |  |
| 8040 | Theorem 10.18: Muon/electron return ratio | `muon_ratio_series`; `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) | S |  |
| 8087 | Proposition 10.19: Tau/electron return ratio | `muon_ratio_series`; `tau_ratio_assembled` | S |  |
| 8115 | Corollary 10.20: Logarithmic form of the charged-family ratios | `muon_log_series`, `tau_log_series` | S |  |
| 8264 | Previous: {fine-structure value of the phase coupling, \cite[Propositions~6.20 and~6.23 | — | N |  |
| 8291 | Lemma 11.1: Cube Hamiltonian of the phase-normalized Maxwell action | `faceVec`, `elec`, `gaussOp`, `gaussOp_eq`, `ham` | S |  |
| 8333 | Theorem 11.2: Nonempty conserved charged sectors on the cube | `CubeGauss.incidence`, `gauss`, `boundary_boundary`, `gauss_sum_zero`, `gauss_treeFlow`, `sector_nonempty_iff`, `path_norm`, `path_energy`, `real_flux_zero`, `electric_shift`, `charged_bound`, `sector_gap` (module `CubeGauss`), `QEG.Cited.PerronFrobeniusGround`; `positive_ground_invariant`; `gaugeU`, `gauge_generator`, `ham_gauge_comm`; `ground_gauge_fixed`, `ground_gauss_zero`, `charged_no_ground`, `qeg_cube_neutral_ground` | S |  |
| 8424 | Theorem 11.3: Compact dual of the rank-three comparison algebra | `GaugeAlgebra.frame_change_trace`, `rest_energy_trace`, `hypercharge_axial`, `axial_phase_zero`, `ckm_compatible`, `su_decomposition`, `u2_cocycle`, `u2_kernel` (module `GaugeAlgebra`) | S |  |
| 8455 | Lemma 11.4: The compact return is invariant under volume scaling | `matLog_smul`, `compactReturn_scale`, `logdet_scale` | S |  |
| 8479 | Theorem 11.5: Colour links and their regular cotangent descent | — | N |  |
| 8518 | Lemma 11.6: Frame change of interface comparisons | `face_frame` | S |  |
| 8542 | Proposition 11.7: Local colour-frame invariance | — | N |  |
| 8585 | Theorem 11.8: Determinant-one comparison links, frame action and Gauss moment map | `LineIdentification.gauge_shift`, `trivializing_gauge`, `holonomy_condition`, `tensor_det_character`, `link_right_action` (module `LineIdentification`) | S |  |
| 8671 | Theorem : Comparison-Hessian isometry and the bare colour coupling | — | N |  |
| 8807 | Lemma : Finite matching as a displacement of the matching scale | — | N |  |
| 8826 | Physical identification 11.9: Resolution of the colour determinant | — | N |  |
| 8865 | Proposition : Coupling read by the continuum colour field | — | N |  |
| 8952 | Proposition : Strong coupling at the $Z$ mass | — | N |  |
| 8976 | Theorem 11.11: Central cocycle criterion for the weak quotient | `GaugeAlgebra.frame_change_trace`, `rest_energy_trace`, `hypercharge_axial`, `axial_phase_zero`, `ckm_compatible`, `su_decomposition`, `u2_cocycle`, `u2_kernel` (module `GaugeAlgebra`) | S |  |
| 9031 | Proposition 11.12: Composite doublet of a nowhere-vanishing triplet | `hopf_section`, `doublet_norm`; Φ | S |  |
| 9072 | Theorem 11.13: Vector mass matrix of the stationary doublet | `ew_mass_form`, `ew_neutral` | S |  |
| 9112 | Physical identification 11.14: Chiral matter module | — | N |  |
| 9163 | Proposition 11.15: Primitive one-generation census | `GenerationCensus.pairing_square`, `Census`, `Admissible`, `rank`, `census_minimal`, `lepton_block`, `odd_physical_zero`, `rotation_on_vertex`, `no_mixed_vertex` (module `GenerationCensus`) | S |  |
| 9194 | Theorem 11.16: Hypercharges fixed by Dirac pairings and anomaly freedom | `hypercharges`; `closure_axial_fixed`, `neutral_descendant_hypercharge`, `QEG.Principle.qeg_neutral_hypercharge`; `weight_zero_of_trivial`, `neutral_descendant_hypercharge_derived` | S |  |
| 9286 | Proposition 11.17: Defect masses and Yukawa matrices | `mixing_unitary`; `chiral_block_zero`, `yukawa_mass`, `yukawa_mass_basis` | S |  |
| 9319 | Proposition : Pure-gauge angle of the colour links | — | N |  |
| 9348 | Theorem 11.18: Vacuum angle of the carrier | `GaugeAlgebra.frame_change_trace`, `rest_energy_trace`, `hypercharge_axial`, `axial_phase_zero`, `ckm_compatible`, `su_decomposition`, `u2_cocycle`, `u2_kernel` (module `GaugeAlgebra`) | S |  |
| 9425 | Theorem : Joint gauge--gravitational--chiral branch | — | N |  |
| 9487 | Lemma 11.19: Spinorial block of the lepton charge | `GenerationCensus.pairing_square`, `Census`, `Admissible`, `rank`, `census_minimal`, `lepton_block`, `odd_physical_zero`, `rotation_on_vertex`, `no_mixed_vertex` (module `GenerationCensus`) | S |  |
| 9549 | Previous: {thermal trace coordinate and record entropy, \cite[Lemma~9.1 and Theorems~9.2, 9.4, 9.6 and~9.8 | — | N |  |
| 9592 | Previous: {carrier cone and Maxwell modes, \cite[Theorems~5.13 and~5.20 | — | N |  |
| 9618 | Proposition 12.1: Natural-volume trace and temperature source | `natural_volume_covector`; `scalar_isotypic`, `volume_covector_line` | S |  |
| 9657 | Theorem 12.2: Oscillatory memory of a finite eliminated block | `memory_selfadjoint`; `memory_spectral_form` | S |  |
| 9690 | Proposition 12.3: Retarded Rayleigh coefficient and its infrared criterion | `ThermalChannel.ohmic_coefficient`, `gap_no_friction`, `eigenchannel_range`, `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`, `entropy_production`, `gravithermal`, `first_order_check`, `single_elimination` (module `ThermalChannel`) | S |  |
| 9748 | Proposition 12.4: Absorbing scalar eigenchannel of the trace | `ThermalChannel.ohmic_coefficient`, `gap_no_friction`, `eigenchannel_range`, `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`, `entropy_production`, `gravithermal`, `first_order_check`, `single_elimination` (module `ThermalChannel`) | S |  |
| 9777 | Theorem 12.5: Telegrapher equation of the absorbing trace channel | `telegrapher_roots`, `telegrapher_decay`, `telegrapher_phase_speed`; `telegrapher_branches` | S |  |
| 9832 | Theorem 12.6: Energy dissipation and reservoir entropy production | `ThermalChannel.ohmic_coefficient`, `gap_no_friction`, `eigenchannel_range`, `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`, `entropy_production`, `gravithermal`, `first_order_check`, `single_elimination` (module `ThermalChannel`) | S |  |
| 9894 | Proposition 12.7: Conservation of fine-grained entropy in a closed finite realization | `vnEntropy_eq`, `vnEntropy_unitary_conj`, `entropy_conserved` (module `SpectralCalculus`) | S |  |
| 9916 | Theorem 12.8: Planck, Stefan--Boltzmann and Wien laws of the thermal mode state | `moment_three`, `bose_series`, `bose_integral`, `stefan_boltzmann`, `wien_condition`; `hemisphere_flux`, `mode_count`, `wien_root_unique`, `wien_constant` | S |  |
| 9972 | Theorem 12.9: Unruh temperature of free Lorentzian modes | — | N |  |
| 10020 | Previous: {Einstein--Hilbert action and the metric coupling, \cite[Theorems~8.3 and~8.20 | — | N |  |
| 10046 | Proposition 12.10: Horizon entropy of the Einstein branch and the Clausius relation | — | N |  |
| 10077 | Corollary 12.11: Thermal and gravitational couplings of the common carrier | `ThermalChannel.ohmic_coefficient`, `gap_no_friction`, `eigenchannel_range`, `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`, `entropy_production`, `gravithermal`, `first_order_check`, `single_elimination` (module `ThermalChannel`) | S |  |
| 10102 | Theorem 12.12: Schwarzschild boundary identities | `schwarzschild_identities` | S |  |
| 10172 | Theorem 13.1: Unique minimum of the fixed-charge radial energy | `cavE`, `cavity_derivs`, `cavity_convex`, `cavity_stationary_exists`, `cavity_minimum` | S |  |
| 10201 | Proposition 13.2: Yield radius and stationary charge scaling | `yield_radius`, `yield_stationary`, `yield_unique_root`, `yield_bounds`, `yield_density_scaling` | S |  |
| 10252 | Theorem 13.3: Two-reservoir compliance law | — | N |  |
| 10303 | Theorem 13.4: Regular static metric, stresses, horizons and surface gravity | `regular_core`, `regular_curvature_profile`, `horizon_cubic_shift`, `horizons_none`, `horizons_extremal`, `horizons_two`, `regular_surface_gravity`, `regular_horizon_thermo`; `regular_stresses`, `regular_curvature_bounded` | S |  |
| 10436 | Corollary 13.6: First-law residue at fixed shape | `regular_horizon_thermo` | S |  |
| 10459 | Proposition 13.7: Energy conditions | — | N |  |
| 10480 | Theorem 13.8: Photon sphere and shadow of the regular metric | `photon_outer_root`, `photon_endpoint`; `photon_series`, `shadow_series`, `photon_root_anti`; `photon_branch_analytic`, `shadow_anti`, `shadow_b_eq`, `shadow_range` (module `ShadowRange`); `eta_ext_value`, `shadow_range`, `shadow_anti` | S |  |
| 10535 | Corollary 13.9: One shape coordinate | — | N |  |
| 10564 | Proposition : Test-field ringdown of the regular core | — | N |  |
| 10650 | Proposition 14.1: Single elimination of the returned cochain | `ThermalChannel.ohmic_coefficient`, `gap_no_friction`, `eigenchannel_range`, `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`, `entropy_production`, `gravithermal`, `first_order_check`, `single_elimination` (module `ThermalChannel`) | S |  |
| 10677 | Proposition 14.2: Core constitutive characters | `core_character`; `coreR`, `core_characters_exact` | S |  |
| 10718 | Proposition 14.3: Trace and amplitude weights of the eight-sector representation | `partition_weights` | S |  |
| 10747 | Proposition 14.4: Weights and characters of the massive transport branch | `MassiveBranch.parity`, `PiW`, `parity_trace`, `PiW_idem`, `etaW`, `neutral_amplitude`, `mass_ratio_sq`, `ratio_values`, `weight_types_selected`, `interchanged`, `scalar_weight` (module `MassiveBranch`) | S |  |
| 10867 | Physical identification 14.6: Massive transport branch | `MassiveBranch.parity`, `PiW`, `parity_trace`, `PiW_idem`, `etaW`, `neutral_amplitude`, `mass_ratio_sq`, `ratio_values`, `weight_types_selected`, `interchanged`, `scalar_weight` (module `MassiveBranch`) | S |  |
| 10884 | Proposition 14.7: Core characters of the massive branch | `MassiveBranch.parity`, `PiW`, `parity_trace`, `PiW_idem`, `etaW`, `neutral_amplitude`, `mass_ratio_sq`, `ratio_values`, `weight_types_selected`, `interchanged`, `scalar_weight` (module `MassiveBranch`) | S |  |
| 10936 | Theorem 14.9: Core weak-boson characters and mixing angle | `zw_dressing`, `core_mixing_angle`, `sw2_series`; `sw2_value`, `electroweak_from_substrate` | S |  |
| 10996 | Theorem 14.10: Scalar-to-$Z$ character ratio | `higgs_character`, `higgs_ratio`; `higgs_value`, `electroweak_from_substrate` | S |  |
| 11035 | Theorem 14.11: Electroweak couplings from the core masses | `ewFwd`, `ewInv`, `ew_matching_left`, `ew_matching_right`; `electroweak_values`, `couplings_from_substrate` | S |  |
| 11089 | Proposition 14.12: Values of the muon ratio | `muon_ratio_value`, `exp_cubic`, `rho_half_cubic`, `muon_bracket_cubic`, `muon_closed_value` | S |  |
| 11205 | Proposition 14.13: Value of the tau ratio | — | N |  |
| 11238 | Proposition 14.14: Horizon and shadow ranges of the regular metric | `photon_outer_root`, `photon_endpoint`; `eta_ext_value`, `shadow_range`, `shadow_anti` | S |  |
| 11288 | Proposition : Electron--action relation and nucleonic cavity scale | — | N |  |

## Supplement

| Line | Statement | Lean | Status | Notes |
|---|---|---|---|---|
| S 1248 | Theorem S1.1: Stationary-energy curvature after physical elimination | `stationary_schur`; `second_variation`, `stationary_second` | S |  |
| S 1293 | Theorem S1.2: One-mode symplectic frequency and fixed-action energy | `action_as_area` (cites `QEG.Cited.EllipseArea`) | S |  |
| S 1401 | Proposition S1.4: Stored Riesz energy of an orthonormal source frame | `riesz_frame` | S |  |
| S 1437 | Lemma S1.5: Electron incidence resolution and orbit measures | `IncidenceAndFrames.incidence_dim`, `uniform_mean`, `orbit_haar`, `frame_change`, `cube_coupling`, `onshell_angle`, `spectral_moments` (module `IncidenceAndFrames`), `QEG.PaperIV.ChargedFactors.invariant_weight_const` | S |  |
| S 1502 | Lemma S1.6: Projective self-return average on the electron incidence block | `electron_mean` | S |  |
| S 1543 | Proposition S1.8: The electron return coefficient on a complete stationary state | `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) | S |  |
| S 1590 | Corollary S1.9: Reducing modes and two-mode dynamical elimination | `two_mode_elimination`, `frequency_quotient` | S |  |
| S 1643 | Proposition S1.10: First-order frequency derivative and spectral-gap denominators | `eigen_first_order`, `log_frequency_slope` | S |  |
| S 1688 | Corollary S1.11: Second-order return condition for a canonical muon mode | `inv_expansion`, `sqrt_expansion'`, `muon_second_gate`, `muon_gate_fixed_action` | S |  |
| S 1729 | Proposition S1.12: Radial Hessian of the critical vortex | `LatticeAndVortex.plaquette_nonneg`, `plaquette_gauge`, `radial_second_order`, `coupling_negative`, `gauss_projection`, `gauss_unique` (module `LatticeAndVortex`); Thm., unique fixed-charge Gauss projection (finite realization) | S |  |
| S 1832 | Theorem S1.13: Longitudinal projector identity for the frequency slope | `interface_K_derivative`; `projector_slope` | S |  |
| S 1897 | Corollary S1.14: Aligned bound mode | `aligned_mode`, `interface_characters` | S |  |
| S 1941 | Lemma S1.15: Rigidity of a positive Hessian-isometric return | `return_rigidity` | S |  |
| S 1969 | Theorem S1.16: Second-order weight of a rank-one unit return | `unit_return_weights`; `gate_weight` | S |  |
| S 2081 | Lemma S2.1: Analyticity of the reduced energy of the charged plane | `ChargedJet.moving_quartic`, `weight_intertwiner`, `even_reduced`, `feedback_sign`, `common_cone`, `plane_storage` (module `ChargedJet`) | S |  |
| S 2107 | Lemma S2.2: Stationary comparison family | — | N |  |
| S 2161 | Theorem S2.3: Logarithmic stationary-energy tests for the muon and tau characters | `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) | S |  |
| S 2239 | Theorem S2.4: Relative stationary envelope including the electron normalization | `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`); `relative_curvature` | S |  |
| S 2311 | Corollary S2.5: Electron normalization in the relative coefficients | `coeff_unique`, `electron_normalization` | S |  |
| S 2356 | Lemma S3.1: Matrix mass gap at infinity | `vortex_symbol` | S |  |
| S 2403 | Corollary S3.2: Worldsheet support of a transverse vortex zero mode | `FrameAndWorldsheet.worldsheet_mode`, `projector_parallel` (module `FrameAndWorldsheet`) | S |  |
| S 2439 | Proposition S3.3: Overlap algebra and spectral-index stability | `overlap_gw`; `overlap_index_integer` | S |  |
| S 2487 | Lemma S3.4: Spatial deviatoric parallelism of the projected connection | `FrameAndWorldsheet.worldsheet_mode`, `projector_parallel` (module `FrameAndWorldsheet`) | S |  |
| S 2531 | Proposition S3.5 | — | N |  |
| S 2559 | Proposition S3.6: Adjoint mass pattern of a triplet expectation | `triplet_gauge_masses`, `shear_plane_no_triplet` | S |  |
| S 2598 | Lemma S4.1: A trace jump forces infinite gradient energy | `WallAndSectors.wall_energy`, `wall_radius`, `jump_energy`, `sector_eigenvalues`, `Tgen`, `dynkin_vector`, `induced_coupling` (module `WallAndSectors`) | S |  |
| S 2626 | Proposition S4.2: Two-zone magnetic--core surrogate | — | N |  |
| S 2665 | Lemma S4.3: Disk-core lower bound | `ScalarSector.schur_pencil`, `flux_lower`, `core_energy`, `neutral_covariant` (module `ScalarSector`) | S |  |
| S 2690 | Corollary S4.4: Radius--tension identity of the surrogate | `tube_surrogate` | S |  |
| S 2706 | Proposition S4.5: Smooth-wall energy and the stationary radius | `WallAndSectors.wall_energy`, `wall_radius`, `jump_energy`, `sector_eigenvalues`, `Tgen`, `dynkin_vector`, `induced_coupling` (module `WallAndSectors`) | S |  |
| S 2737 | Lemma S4.6: Multipole content of a neutral source | — | N |  |
| S 2770 | Proposition S5.1: Affine compression and the isochoric exponential path | `det_exp_symm`, `exp_path_isochoric`, `affine_strict_compression`, `exp_affine_paths` | S |  |
| S 2808 | Corollary S5.2 | — | N |  |
| S 2842 | Theorem S5.3: Dynamical Schur pencil and its static limit | `ScalarSector.schur_pencil`, `flux_lower`, `core_energy`, `neutral_covariant` (module `ScalarSector`); `schur_perturbation`, `resolvent_shift`; `resolvent_continuousAt`, `schur_remainder_continuous` | S |  |
| S 2881 | Lemma S5.4: Gauge neutrality of the volume modulus | `ScalarSector.schur_pencil`, `flux_lower`, `core_energy`, `neutral_covariant` (module `ScalarSector`) | S |  |
| S 2901 | Proposition S5.5: Source projections for a mixed two-scalar exchange | `channel_decomposition`; `yukawa_potential_weak`, `yukawa_symbol` | S |  |
| S 2932 | Proposition S5.6: A convex trace--shear family | `second_deriv_quartic`, `convex_trace_shear`; `trace_shear_family` | S |  |
| S 3013 | Corollary S6.1: Primitive action and the action of a marked mode | `marked_action` | S |  |
| S 3033 | Proposition S6.2: Stationary value and Hessian as separate data | `stationary_value_shift` | S |  |
| S 3048 | Proposition S6.3: Stationary-state counts as global data | `stationary_counts` | S |  |
| S 3071 | Previous: {cube spectra, \cite[Proposition~8.18 | — | N |  |
| S 3084 | Proposition S6.4: Upper electric-shell trace | `upper_shell_trace`; `director_weight`, `director_resolvent` | S |  |
| S 3117 | Proposition S6.5: Primitive director and the electric upper shell | `upper_shell_trace`; `director_weight`, `director_resolvent` | S |  |
| S 3170 | Proposition S7.1: Curvature coefficient of a gapped triplet block | `WallAndSectors.wall_energy`, `wall_radius`, `jump_energy`, `sector_eigenvalues`, `Tgen`, `dynkin_vector`, `induced_coupling` (module `WallAndSectors`) | S |  |
| S 3207 | Theorem S7.2: Self-adjoint compact-link Hamiltonian | `LatticeAndVortex.plaquette_nonneg`, `plaquette_gauge`, `radial_second_order`, `coupling_negative`, `gauss_projection`, `gauss_unique` (module `LatticeAndVortex`); Thm., unique fixed-charge Gauss projection (finite realization) | S |  |
| S 3269 | Lemma S7.3: Groupoid holonomy of returned edges | `hol`, `hol_frame`; `holonomy_unique` | S |  |
| S 3297 | Proposition S7.4: Cotangent descent through the full compact fibres | — | N |  |
| S 3325 | Theorem S7.5: Verticality and Lorentz internality of the colour bundle | — | N |  |
| S 3460 | Proposition S7.6: Common centre of the matter representations | `common_centre` | S |  |
| S 3634 | Proposition S8.1: Spectral measure of a retained memory direction | `IncidenceAndFrames.incidence_dim`, `uniform_mean`, `orbit_haar`, `frame_change`, `cube_coupling`, `onshell_angle`, `spectral_moments` (module `IncidenceAndFrames`), `QEG.PaperIV.ChargedFactors.invariant_weight_const` | S |  |
| S 3676 | Corollary S8.2 | `record_maxwell`, `record_euler`, `record_gibbs_duhem` | S |  |
| S 3717 | Previous: {return clock and cell length, \cite[Corollary~6.21 and Lemma~10.41 | — | N |  |
| S 3735 | Proposition S8.3: Haar zero mode of the primitive cell energy | `haar_cell` | S |  |
| S 3807 | Proposition S9.1: Unique lowest-bidegree rational profile | `minimal_rational_profile`; `profile_degree` | S |  |
| S 3835 | Proposition S10.1: Equivariant sectors without mixing | `WallAndSectors.wall_energy`, `wall_radius`, `jump_energy`, `sector_eigenvalues`, `Tgen`, `dynkin_vector`, `induced_coupling` (module `WallAndSectors`) | S |  |
| S 3854 | Corollary S10.2: On-shell and effective mixing angles | — | N |  |
| S 3871 | Proposition S10.3: Decomposition of the residual of a truncated character | `truncation_residual` | S |  |
| S 3917 | Proposition S11.1: The first-order electron coefficient is a boundary datum | `ElectronSector.envelope`, `pair_invariant`, `pair_counts`, `second_coefficient`, `electron_envelope`, `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings`, `action_relation` (module `ElectronSector`), `Supplement.electron_mean`, `return_rigidity` | S |  |
| S 3953 | Proposition S11.2: Boundary returns of the ground closure | `ElectronSector.envelope`, `pair_invariant`, `pair_counts`, `second_coefficient`, `electron_envelope`, `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings`, `action_relation` (module `ElectronSector`), `Supplement.electron_mean`, `return_rigidity`; `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) | S |  |
| S 4000 | Lemma : Symmetry and pair-return data of the electron ground closure | `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) | S |  |
| S 4042 | Theorem S11.4: Second-order electron boundary moment | `ElectronSector.envelope`, `pair_invariant`, `pair_counts`, `second_coefficient`, `electron_envelope`, `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings`, `action_relation` (module `ElectronSector`), `Supplement.electron_mean`, `return_rigidity` | S |  |
| S 4126 | Proposition S11.5: Order-zero energy of the ground closure | `ElectronSector.envelope`, `pair_invariant`, `pair_counts`, `second_coefficient`, `electron_envelope`, `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings`, `action_relation` (module `ElectronSector`), `Supplement.electron_mean`, `return_rigidity`; `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) | S |  |
| S 4217 | Corollary S11.7: Electron--action relation | `ElectronSector.envelope`, `pair_invariant`, `pair_counts`, `second_coefficient`, `electron_envelope`, `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings`, `action_relation` (module `ElectronSector`), `Supplement.electron_mean`, `return_rigidity` | S |  |
| S 4291 | Previous: {{Carrier-to-phase quarter response, \cite[Theorem~6.6 | — | N |  |
| S 4314 | Proposition S11.8: Mass data of the primitive neutral descendant | `NeutralDescendant.invariant_projector`, `neutrino_mass`, `neutral_alternatives` (module `NeutralDescendant`) | S |  |
| S 4373 | Physical identification S11.10: Primitive neutral descendant | `NeutralDescendant.invariant_projector`, `neutrino_mass`, `neutral_alternatives` (module `NeutralDescendant`) | S |  |
| S 4389 | Proposition S11.11: Unit-character correction on the primitive neutral branch | `NeutralDescendant.invariant_projector`, `neutrino_mass`, `neutral_alternatives` (module `NeutralDescendant`) | S |  |
| S 4419 | Proposition S11.12: Orbit, Hamiltonian and exchange data of the nucleonic cavity | `NucleonCavity.orbit_character`, `mixed_terms`, `cubic_characters`, `shell_pullback`, `q3_expansion`, `gamma_reduction`, `gamma_canonical`, `cavity_dressing`, `cavity_scale`, `haar_mean`, `scale_alternatives`, `nucleon_electron_ratio` (module `NucleonCavity`), `positive_character`, `upper_shell_trace` | S |  |
| S 4530 | Physical identification S11.13: Nucleonic cavity | — | N |  |
| S 4547 | Lemma : Canonical branch of the cavity | — | N |  |
| S 4584 | Theorem S11.14: Upper-shell evaluation of the nucleonic cavity coefficient | `NucleonCavity.orbit_character`, `mixed_terms`, `cubic_characters`, `shell_pullback`, `q3_expansion`, `gamma_reduction`, `gamma_canonical`, `cavity_dressing`, `cavity_scale`, `haar_mean`, `scale_alternatives`, `nucleon_electron_ratio` (module `NucleonCavity`), `positive_character`, `upper_shell_trace` | S |  |
| S 4683 | Proposition S11.15: Order-zero cavity scale | `NucleonCavity.orbit_character`, `mixed_terms`, `cubic_characters`, `shell_pullback`, `q3_expansion`, `gamma_reduction`, `gamma_canonical`, `cavity_dressing`, `cavity_scale`, `haar_mean`, `scale_alternatives`, `nucleon_electron_ratio` (module `NucleonCavity`), `positive_character`, `upper_shell_trace` | S |  |
| S 4727 | Corollary S11.16: Cavity scale and neutron evaluation | `NucleonCavity.orbit_character`, `mixed_terms`, `cubic_characters`, `shell_pullback`, `q3_expansion`, `gamma_reduction`, `gamma_canonical`, `cavity_dressing`, `cavity_scale`, `haar_mean`, `scale_alternatives`, `nucleon_electron_ratio` (module `NucleonCavity`), `positive_character`, `upper_shell_trace` | S |  |
| S 4799 | Physical identification S11.17: Common scale of the massive branch | — | N |  |
| S 4822 | Corollary S11.19: Electroweak core values on the nucleon scale | `electroweak_values`, `couplings_from_substrate`; `LightFlavour.cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`, `weight_alternatives`, `leading_ratio`, `impedance_inverse`, `ratio_coefficients`, `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`, `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio`, `nucleon_scale` (module `LightFlavour`), `det_exp_symm`, `exterior_fraction` | S |  |
| S 4860 | Previous: {{Impedance, Maxwell pullbacks and longitudinal reading, \cite[Theorems~8.11, 8.28 and~10.15, Corollary~10.16 | — | N |  |
| S 4903 | Lemma S11.20: Rigidity of the deviatoric projector | `deviatoric_rigidity` | S |  |
| S 4926 | Lemma S11.21: Exterior fraction of a spherical storage | `exterior_fraction` | S |  |
| S 4950 | Proposition S11.22: Residual projections of the nucleonic cavity | `LightFlavour.cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`, `weight_alternatives`, `leading_ratio`, `impedance_inverse`, `ratio_coefficients`, `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`, `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio`, `nucleon_scale` (module `LightFlavour`), `det_exp_symm`, `exterior_fraction` | S |  |
| S 5082 | Physical identification S11.24: Light-flavour projections | `LightFlavour.cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`, `weight_alternatives`, `leading_ratio`, `impedance_inverse`, `ratio_coefficients`, `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`, `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio`, `nucleon_scale` (module `LightFlavour`), `det_exp_symm`, `exterior_fraction` | S |  |
| S 5098 | Proposition S11.25: Light-flavour expansions | `LightFlavour.cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`, `weight_alternatives`, `leading_ratio`, `impedance_inverse`, `ratio_coefficients`, `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`, `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio`, `nucleon_scale` (module `LightFlavour`), `det_exp_symm`, `exterior_fraction` | S |  |
| S 5144 | Lemma : Equal effective pressure of exchanging cores | — | N |  |
| S 5159 | Proposition S11.26: Static isostasy | — | N |  |
| S 5208 | Proposition S11.27: Isostatic size hierarchy | `LightFlavour.cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`, `weight_alternatives`, `leading_ratio`, `impedance_inverse`, `ratio_coefficients`, `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`, `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio`, `nucleon_scale` (module `LightFlavour`), `det_exp_symm`, `exterior_fraction` | S |  |
| S 5278 | Proposition S11.28: Single-mode upper-shell exchange of an axial core | `NucleonCavity.stabilizer_multiplicities`, `q3_single_mode`, `axial_half`, `cubic_invariant`, `cubic_mean_zero`, `cubic_axis_value`, `depth_cancels` | S |  |
| S 5348 | Proposition S11.29: Returned depth of the localized support | `NucleonCavity.stabilizer_multiplicities`, `q3_single_mode`, `axial_half`, `cubic_invariant`, `cubic_mean_zero`, `cubic_axis_value`, `depth_cancels`; `unweighted_contradiction`, `returned_depth_selected`, `returned_depth_value`, `returned_character`, `depth_cancels` | S |  |
| S 5430 | Physical identification S11.31: Localized action coordinate | — | N |  |
| S 5450 | Corollary S11.32: Electron and cavity relations in the localized coordinate | — | N |  |

## Log

* 27/12/2026: inventory (283 statements: 195 main, 88 Supplement); existing Lean matched from `CORRESPONDENCE.md` as S; old-layer census of the Paper IV modules.
* 27/12/2026: batch 1 (Section 3, rows 1638–1987): ten rows N/S→F; new lemmas `strain_reversal`, `strain_conj`, `Qsrc_conj_invariant` (`PaperIV/LogStrain`), `PaperIV/ShearProvenance` (long II 15.2); reviewer: 8 rows F, 1891 and 1931 P (record not tied to the chain), fixed with `Qsrc_eq_recordQ`, `Qsrc_trace_shear` (`PaperIV/RecordBridge`); nits applied (Higham cited, diagonalization in 1774, rows 708, 729 in 1891); reviewer: RecordBridge must not import QGStorage (old layer in the import closure); it now imports only PhaseFast and repeats the `cell_record` computation; `scripts/import_closure_check_paperIV.lean` shows no old-layer module in the import closure of the batch-1 modules; 1891 and 1931 approved: batch 1 closed (F 10).

## Declared exclusions used by the F rows

* `unproduced` (inherited from the Paper II audit, row 2588 of the AFLB text): used by row 1814.
