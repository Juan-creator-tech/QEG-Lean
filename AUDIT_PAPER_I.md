# Paper I and its Supplement, statement by statement

This is the only count of Paper I. A row changes only together with the Lean change that justifies it, and the change is recorded in the log below.

Verdicts, from an independent reading of the Lean statements against the text:

* **F**: the Lean statement is the one of the text, it is proved, **and its starting point has been checked**: each hypothesis is an earlier theorem that is cited, standard theory
  cited in `CITED.md`, or a supposition of the statement itself;
* **S**: the statement is the one of the text and is proved, but its starting point has *not* been checked with that criterion. It must not be read as complete;
* **P**: partial, with the missing sentence named; **H**: something the text derives enters as a field, a hypothesis or a separate postulate; **N**: absent; **T**: definition or
  convention, nothing to prove.

**Nonvacuity**: a theorem in Lean is only as strong as its hypotheses are satisfiable. The last column records a nontrivial example of the hypotheses, or that there are none to satisfy.
It is filled when a row is worked on. An empty cell means that this has *not been checked separately*, and a verdict F in that row is to be read with that proviso.

Total: F 70, S 0, P 21, H 0, N 1, T 9 (101 statements). Main paper: F 58, S 0, P 15, H 0, N 0, T 6. Supplement: F 12, S 0, P 6, H 0, N 1, T 3.

## Main paper

| l. | Statement | Lean | Verdict | Missing, or field | Nonvacuity |
|---|---|---|---|---|---|
| 419 | Single substrate | `World.SingleSubstrate` | T | Postulate. |  |
| 430 | Consequences of the single substrate | `World.no_uncaused_difference`, `bearer_unique`, `World.part_iff`, `aut_zero`, `uniform_presentations`, `selector`, `descriptions_card`, `stages_wellOrdered`, `refinement_records_nothing`, `reversal_fixes`, `dilation_fixes`, `junction_of` | F | The chain uses the postulate once, on `W`: the candidate readings enter as parts of `W` (`ClosureFromPostulate`); the older standalone instances are not steps of the chain. Clause (f) is the description of each part (accepted design). The lowest order in (c) is `orderWorld`, `progressiveWorld` and the minimality of `PrimitiveUnmarked`. |  |
| 539 | Reflexive clause | `BarePort.static_return`, `static_return_from_bareness`, `junction_of`, `symmetry_all`, `positions_transitive`, `one_parameter_group`, `exists_additive`, `additive_unique`, `exists_generator`, `stage_stable` | F | `lin` (`relationWorld`), `cont` (`contRead`), `real` (`returnedImWorld`) derived; `RawClause.hist` is the existence-free orbit clause (l. 2649-2650); «no third kind» is `static_or_history`. |  |
| 708 | Primitive internality | `internality_of_postulate`, `componentwise_of_postulate`, `internality_permutation`, `operation_natural`, `internality`, `internality_tuple`, `operation_physical_iff` | F |  |  |
| 729 | Weights descend | `weight_of_postulate`, `weight_descends` | F |  |  |
| 743 | Extension is recorded data | `extension_of_postulate`, `extension_recorded`, `extension_excluded_or_redundant` | F |  |  |
| 758 | Closure, moduli, grading | `CarriesCoupling`, `Rigid`, `Graded`, `PrimitiveUnmarked`, `candidateWorld` | T |  |  |
| 824 | Rigid first closed level | `no_coupling_of_postulate`, `rigid_level_of_postulate`, `coordinates_generated`, `primitive_of_postulate`, `first_closed_of_postulate`, `simultaneous_of_term` | F | The discrete label is the reading of clause (f). |  |
| 906 | Two canonical gradings | `comparison_grade_invariant`, `comparison_grade_disjoint`, `spectral_grade_unit`, `spectral_grade_reparam`, `dressed_grade_complex`, `SpectralFactor.unique_grade`, `factor_property`, `contains_every_grade` | F |  | any finite family of zeros and any unit |
| 950 | Stage-wise naturality | `naturality_of_postulate`, `naturality` | F |  |  |
| 962 | Faithful character of a derived circle | `phase_descends`, `character_integer`, `phase_faithful`, `character_of_postulate`, `faithful_character`, `faithful_character_oriented`, `faithful_character_orbit` | F | Cites RealCharacters. |  |
| 987 | Regular analytic response | `AnalyticRealization`, `AnalyticData` | T |  |  |
| 1044 | Parity and refinement character | `RawCarrier.refinement_of_postulate` | F |  |  |
| 1101 | Finite comparison data polynomial | `finite_comparison_germ`, `tensorLagrange` | F | Cites OneParameterGroup. |  |
| 1157 | Moduli rigidity of grade two | `symmetric_rigid`, `symmetric_no_coupling`, `orbit_labels`, `inertia_open`, `orbit_dimension`, `no_open_orbit`, `uncountably_many_orbits`, `invariants_exist`, `nowhere_locally_constant`, `level_carries_coupling`, `quartic_coupling` | F | Cites Rosenlicht, as the text does. |  |
| 1212 | Quadratic comparison | `RawCarrier.quadratic_of_postulate` | F | `F_grade` is the definition of the primitive comparison (l. 1234). | `EH.chain_nonempty` |
| 1287 | Remark: one-dimensional charts | `RawCarrier.quadratic_of_postulate` | F | No lower bound on the dimension is used. |  |
| 1392 | Stage-stability | `return_isometry`, `return_tangent`, `relative_unit_of_postulate` | F |  |  |
| 1448 | Physical quotient is a manifold | `radical_involutive`, `LeafSpace.physical_quotient`, `radical_integrable` | F | Frobenius cited, as in the text. Invariance is required of the smooth local sections of the radical. |  |
| 1472 | Bilinear reconstruction | `bilinear_reconstruction`, `metric_half_hessian`, `radical_invariant`, `quotient_nondegenerate`, `LeafSpace.radical_subbundle`, `signature_constant_rank`, `nondegenerate_stratum`, `physical_quotient`, `descended_signature`, `descended_signature_stratum` | F | Cites the constant-rank theorem, as the text does. | `EH.chain_nonempty` |
| 1509 | Complete comparison | `complete_comparison_iff`, `readout_of_postulate`, `readout_isometry` | F | Cites Witt, as the text does. |  |
| 1559 | Constructions are local | `Reached.local`, `distant_reading_not_reached` | F | Clause (c) is read as construction in steps, each from a point or its immediate neighbours. |  |
| 1590 | Natural density and connection | `density_exists`, `density_of_natural`, `no_order_zero_connection`, `levi_civita_unique`, `levi_civita_iff` | F |  |  |
| 1640 | Configuration space, action, response type | `configuration_is_section`, `no_other_configuration_variable`, `tangent_same_signature`, `pull_comparison`, `relabelled_same`, `flow_deriv`, `lie_derivative_metric`, `ResponseLaw.unforced`, `dewitt_ratio_free`, `exists_additive`, `additive_unique` | F | (i) from the postulate and polarization; `SmoothFamilies`, `cont`, `stable` are the differentiable structure of the configuration space, as the text defines it. |  |
| 1742 | Reciprocal response | `reciprocal_response`, `circulation_zero`, `poly_circulation_zero` | P | Closed histories are polygonal only; the text says every closed regular history. |  |
| 1875 | Sequential neutrality, lifted action | `history_action`, `global_action`, `single_valued_action`, `pdq_even` | P | Universal cover, lifted action, and deck increments = period homomorphism missing. |  |
| 1943 | Positive variational representative | `persistence_MK`, `persistence_multiplier_of_bounded`, `persistence_variational_MK` | F | Stated for `M ü + K u = 0`, as in the text. |  |
| 1966 | Relabelling naturality | `resp_natural`, `relabelling_naturality_model`, `action_natural_const` | P | Region form S[phi*G; phi^-1 Omega] = S[G; Omega] missing. |  |
| 2008 | Regional mediation | `RegionalMediation` | T |  |  |
| 2017 | Locality criterion | `mediation_germ_local`, `mediation_finite_order` | F | Cites PeetreSlovak. |  |
| 2031 | Finite-jet representative | `finite_jet_representative`, `finite_jet_representative_of_returns`, `representative_unique` | P | That the difference of two densities is a horizontal divergence plus locally variationally constant pieces. Existence cites LocalInverseProblem. |  |
| 2054 | Cotangent source pairing | `source_pairing`, `ResponseLaw` | F | J typed where 𝓔 takes values. |  |
| 2100 | Pole content | `blockGrading`, `BlockCand`, `CompletelyReduced` | T | The general determinant (Smith-form) definition is not formalized. |  |
| 2141 | Zeros count history data | `oscillatory_pair`, `exponential_pair`, `history_dim`, `history_data_count`, `block_history_dim`, `kernel_comp_injective` | F | The count is derived (`history_dim`, `history_data_count`); a matrix block with distinct symbols reduces to the scalar case after complete reduction (`block_history_dim`). |  |
| 2176 | Minimal spectral closure | `minimal_spectral_closure_general`, `block_minimal_closure`, `dressed_minimal_closure`, `unmarkedBlock_of_postulate`, `free_le_generated` | F | The symbol is derived to be a homogeneous polynomial (`K_poly`, from `orders`, clause (c)), so polynomial × unit covers the realized case. |  |
| 2224 | Refinement dilation | `metric_dilation`, `resp_scale`, `action_dilation`, `stationary_dilation_iff`, `scalar_smul` | F | `metric_dilation`: hF is the earlier theorem «P superposition» (`comparison_character`); the rest on the realization, discharged by the chain. | EH |
| 2254 | Stationary carrier is flat | `UnmarkedSection.riemann_zero`, `globalFlatChart`, `no_cosmological_term_flat`, `paperI_one_postulate` | F | Clause 1 of the one-postulate chain; inertia_open proved; cites CurvatureNatural, GlobalFlatCoordinates. |  |
| 2288 | Analytic tensor symbol | `taylor_term_invariant`, `taylor_terms`, `K_even`, `tensor_pole_analytic`, `symbol_zero_order`, `symbol_odd_zero` | F | On the realization the symbol is a polynomial (dilation and clause (c)); `taylor_term_invariant`, `taylor_terms` cover the general statement. |  |
| 2339 | One-pole tangent is quadratic | `quadric_transitive`, `invariant_scalar_quadric`, `block_scalar`, `one_pole_factor`, `one_pole_tangent` | F | `K_E = Φ(q_G) I_E` is needed only for the derived polynomial symbol (`block_scalar`, `one_pole_tangent`). |  |
| 2388 | Remark: local order | - | T |  |  |
| 2400 | History parity, normal form | `history_parity_symbol`, `even_symbol`, `one_pole_normal_form` | F | Realization fields discharged by the chain, with hU; the other hypotheses are suppositions of the statement. | EH |
| 2431 | Primitive tensor pole | `tensor_pole_master`, `fp_coefficient_ne`, `dressing_keeps_pole` | F | Realization fields discharged by the chain (`block_ne` derived by `histRead`, `block_count` by `poleRead`), hFFT, hU cited; `dressing_keeps_pole`: invertible dressing is the supposition. | EH |
| 2486 | Local Fierz-Pauli form | `tensor_pole_master`, `fp_coefficient_eq_U0`, `density_hasSymbol` | F | Realization discharged by the chain; `density_hasSymbol` a computation. | EH |
| 2531 | Persistence is recurrence | `persistence_equivalence`, `retained_return`, `block_persistent`, `energy_conserved`, `generator_skew` | F | The retained block is finite-dimensional: a linear group with continuous orbits is norm-continuous and has a generator (`exists_generator`; continuity derived, `contRead`, `pullbackAlg`). |  |
| 2648 | Lorentzian signature | `HistoryRealization.lorentzian`, `sheets_exchanged`, `paperI_chain` | F | HistoryRealization fields discharged by the chain: `single_form` from `RawClause.form` (reading), `hhist` from `RawClause.hist` (l. 2649-2650). | EH |
| 2734 | Lorentz and spatial frame groups | `frame_group`, `spatial_metric`, `spatial_stabilizer`, `stabilizer_of_spatial` | F | Linear algebra; its hypothesis on `G` is Theorem 2648, cited in the docstring of `spatial_metric`. | EH |
| 2779 | Newton-Hooke normal form | `poleLag`, `newtonHooke_first_variation`, `newton_hooke_mode`, `newton_hooke_scalars`, `newton_hooke_oriented`, `action_sign_involution`, `compliance_positive`, `stiffness_ratio_pos` | P | The dressed source-to-response map and "-C is the modal restriction of K^-1" missing; the sourced equation is present only as the first variation of the pole Lagrangian. |  |
| 2864 | Relabelling quotient | `relabelling_quotient`, `relabellingQuotientEquiv`, `invariants_gauge` | F | Null coordinates, `κ ≠ 0` a supposition. | any κ ≠ 0 |
| 2915 | General-dimensional provenance | `tensor_pole_provenance`, `kernel_parametrization`, `dressing_kernel`, `physical_quotient_dim` | F | Null coordinates; `n > 0`, `κ ≠ 0`, invertible dressing, `det ≠ 0` are suppositions. | Minkowski, any null k |
| 2947 | Translations rotate the quadrature | `translation_rotation`, `quadRot_deriv`, `quadrature_sq`, `no_quadrature_descent`, `planeWave_injective`, `planeWave_translation` | F | Trigonometry; nonzero data are suppositions. | trivial |
| 2990 | Return acts on the TT datum | `helicity_two_once`, `intertwiner_range`, `doubled_flow`, `tt_history_split`, `adjoined_copy` | F | `real` derived (`returnedImWorld`); `adjoined_copy`: `block` (equivalent to the text's sentence at l. 3028-3031) is the definition of the carrier block by clause (a); `bearer_unique` on `W` then gives `InCarrier T`. |  |
| 3047 | Joint selection | `JointRealization.dimension_four`, `paperI_chain`, `tt_return_exists_two`, `exists_plane`, `chain_of_pole`, `joint_selection_iff` | F | JointRealization discharged by the chain (`A ≠ B` from `changes`, `OneChain.two_le`), hSF, hSO, hFFT, hU cited. | `EH.chain_nonempty` |
| 3193 | Physical quotient | `symbol_radical`, `euler_rank`, `noether_null`, `positive_residue` | F | `symbol_radical`, `positive_residue`: realization discharged by the chain, signature is Theorem 2648; `euler_rank`, `noether_null`: suppositions. (`physical_quotient` belongs to row 1448.) | two TT directions at each null covector |
| 3229 | Universal static Green tail | `realization_static_stress`, `universal_green_tail_source`, `universal_green_tail_action`, `static_EL`, `static_field_equations`, `vector_tail`, `tt_tail`, `dressed_inverse`, `StaticTail.poisson`, `StaticTail.green_tail` | P | (i) only for the spatial components; (iv); general analytic F_stat; `φ = O(1/r)` is a hypothesis (it selects the Green response). Flat coordinates with comparison ±diag(1,−1,−1,−1). | response with `Q₀ = 8πz` in `green_tail` |
| 3348 | Inertia and free fall | `momentum_law`, `inertia`, `free_fall_leading`, `free_fall_with_stress` | P | External field only linear (`linearField`); static-stress bound `hbound` is a hypothesis. The source is supported in one compact set for all times, which restricts it to a centre in a bounded region. |  |
| 3414 | Kinetic and source normalization | `pullback_modulus`, `inverse_modulus`, `schur_modulus`, `self_calibration_from_bareness`, `dewitt_on_realization`, `boost_rescaling`, `dewitt_trace_line_matrix` | F | Algebra with suppositions; `self_calibration_from_bareness`: bare preparation and reading are the suppositions of the static clause (l. 553-561); `dewitt_on_realization` discharged by the chain. The three modulus lemmas live in `QEG/Unification/CommonModulus.lean`. | trivial / EH |
| 3566 | Mechanical degree | `action_degree`, `mechanical_degree_from_action`, `modal_degree_table`, `centre_degree`, `no_mass_term` | P | Minor: modal reduction is an abstract map `red`. |  |
| 3645 | Rank-one active scaling | `rank_one_active_scaling_derived`, `sector_factors_equal`, `amplitude_factor`, `piQEG`, `piQEG_ker`, `piQEG_degrees` | F | Factors and amplitude: suppositions or definitions; `p_m = 1` from the modal table (action of degree `D − 2`); `π_QEG` is the homomorphism, its kernel is spanned by `L T⁻¹`, `L M⁻¹`; the weights derived from the modal table at `D = 4` (`dimension_four`) are `π_QEG` of the laboratory dimensions (`piQEG_degrees`), and degree zero is invariance (`degree_zero_invariant`). | trivial |
| 3697 | Reference covariance | `reference_covariance` | F | `reference_covariance`: algebra, `λ ≠ 0` a supposition (in `PaperII/ScalingGluing.lean`). | trivial |
| 3735 | Action metric | `reparam_lagrangian`, `action_metric_invariant`, `jacobi_metric`, `unit_rate_chart`, `carrier_time_stiffness`, `action_metric_mode` | F | Algebra with suppositions; `action_metric_mode`: realization discharged by the chain, hSF, hFFT, hU cited. | EH |
| 3796 | Covariant symplectic structure | `div_curr`, `curr_closed`, `omega_slice_independent`, `omega_representative_independent`, `gauge_degenerate`, `realization_gauge_degenerate`, `coeff_TT`, `reduced_symplectic`, `Modes.reduced_modes`, `Modes.realization_modes` | P | "Exactly the relabellings" (reduced space = TT Cauchy space) and the dressing part (retarded/advanced, Peierls) missing; the chart is adapted by hypothesis. |  |
| 3912 | Complex structure, helicity planes | `Jf_sq`, `Kp_sq`, `Kp_Jf_comm`, `Jf_symplectic`, `helicity_split`, `helicity_orthogonal`, `omega_on_helicity`, `quarter_turn_unique` | F | Algebra; `m, ω ≠ 0` are suppositions (inertia and frequency, Theorems 2648, 3047). | m = ω = 1 |
| 4043 | One character, two helicities | `one_character_two_helicities` | F | `m, ω > 0` are suppositions. | trivial |
| 4069 | Canonical action of orbits | `canonical_action`, `helicity_orbit_action`, `action_parametrization` | F | Computation and suppositions (`canonical_action` in `PaperIII/ActionResponse.lean`). | trivial |
| 4102 | Winding and scaling | `lift_unique`, `orbit_winding`, `winding_scale_invariant`, `orbit_action_scaling` | F | `a ≠ 0`, `λ > 0` and the lift are suppositions. | trivial |
| 4143 | Heisenberg extension | `centre_action_line`, `weyl_system_unique`, `symplectic_implemented`, `hmul_restrict`, `schrodinger_ccr` | P | Explicit Schroedinger operators only on polynomials; W(x) on L^2 and Stone-von Neumann cited; projective/metaplectic statement missing. |  |
| 4219 | Nontrivial central character | `trivial_not_implements`, `trivial_forgets_form`, `nontrivial_records_form`, `internal_return_nontrivial`, `weyl_quadratic_generator`, `oscillator_generator` | F | `internal_return_of_world`: `formWorld` is a part of `W`, the postulate is that of `W`. (ii) the retained block is finite-dimensional, so the algebraic generator is the generator. |  |
| 4282 | Orbit-character matching | `descends_iff`, `faithful_iff`, `frequency_action_spectrum`, `full_turn_on_spectrum`, `helicity_spectrum`, `helicity_full_turn`, `least_eigenvalue`, `one_mode_spectrum` | P | Minor: full returns only on polynomial eigenvectors, not on L^2. |  |
| 4330 | Remark: marked covers | `descends_iff`, `cover_descends_iff`, `half_integral`, `universal_cover_free` | F | `ħ ≠ 0`, `q ≠ 0` are suppositions. | every `q ≠ 0` |
| 4346 | TT Fock representation | `ladder_ccr`, `tt_fock_relations`, `schrodinger_tt_fock`, `two_mode_eigen`, `circular_rotation`, `robertson` | P | Algebraic (polynomial domain): Hilbert Fock space and completeness of the spectrum missing. |  |
| 4429 | One-particle structure | `energy_eq_omega`, `energy_pos`, `field_J`, `J_unique`, `kay_unique` | P | Finite families of modes only; energy completion, one-particle Hilbert space, infinite-dimensional Kay uniqueness and (iii) missing. |  |
| 4504 | Field state is the Fock vacuum | `state_returned`, `FieldState.quasiFree`, `is_vacuum`, `is_fock`, `field_vacuum_red`, `field_vacuum_flow`, `fock_state` | P | Finite families of modes only; the cyclic vector and the implementer with positive generator are missing. |  |
| 4549 | Dilation covariance | `omega_dilation`, `dilation_covariance_frame`, `dilation_covariance_flow`, `dilation_covariance_field` | P | Second quantization / intertwining of the Fock representations missing. |  |
| 4622 | Intertwiners of the return | `intertwiner_form`, `anti_intertwiner_form` | F | `ω ≠ 0` and (anti)commutation with the rotation group are suppositions. | trivial |
| 4695 | Unique two-derivative form | `fp_unique_general` | F | Relabelling invariance and `M` symmetric invertible are suppositions; the restriction to the family is `Cited.FFTOrthogonalSymbols` (docstring). | Minkowski |
| 4724 | Null-shell reduction | `tensor_pole_provenance`, `tt_block_zero` | F | Null coordinates; `n > 0`, `κ ≠ 0`, `n ≤ 1` are suppositions. | trivial |
| 4769 | Rank-eight reduction | `rank_eight_form`, `invariants_gauge`, `rank_eight_det`, `physical_quotient_four` | F | Ring identities; `det ≠ 0`, `k` null nonzero are suppositions. | Minkowski, k null |
| 4825 | One central character | `orientation_and_unit_glue`, `chain_glue` | F | `hglue` is the statement's supposition («If the two phases agree on the interface», l. 4833-4835). | εA = εB, ħA = ħB |
| 4851 | One history orientation | `orientation_and_unit_glue`, `chain_glue` | F | Same theorems; the supposition of l. 4862-4864. | trivial |

## Supplement

| l. | Statement | Lean | Verdict | Missing, or field | Nonvacuity |
|---|---|---|---|---|---|
| 102 | Witness of the hypothesis class | `scalar_density`, `integral_Ld`, `act_natural`, `act_dil`, `act_contDiffOn`, `act_stationary`, `chain_nonempty`, `applied`, `fock_state` | P | Minor: c = 1 only; general c and the sign choice for the residue not stated. |  |
| 177 | Pair neutrality is quadratic | `pair_neutral_quadratic`, `quadratic_parallelogram` | F | Continuity, `F(0) = 0` and pair neutrality are suppositions. | any quadratic form |
| 202 | Quadratic from isotropy | `isotropy_quadratic`, `isotropy_quadratic_unique` | F | hII cited; the rest are suppositions. | Euclidean norm² |
| 229 | Closed return on a plane | `return_plane_closed`, `return_plane_spectrum`, `return_no_real_eigenvalue`, `return_exp_rotation`, `return_periodic` | F | hII cited; the rest are suppositions. | rotation generator |
| 266 | Plane-wise reflexivity | `planewise_pair_neutral`, `generator_orthogonal`, `pair_neutral_generators` | F | hII cited; the rest are suppositions. | trivial |
| 286 | Remark: scope | - | T |  |  |
| 307 | Integer homotopy class | `fibre_convex`, `minority_line_unique`, `deformation_retraction`, `flat_eq_iff` | P | Continuity of the global retraction, the homotopy classification and pi_3(RP^3) = Z missing. |  |
| 366 | Cauchy predictivity | `hyperbolic_iff`, `definite_not_hyperbolic` | F | Nondegeneracy, `G N N ≠ 0`, positivity are suppositions. | trivial |
| 388 | Hodge realization | `scalar_of_commutes_SO`, `commutant_rotation` | F | Commutation is a supposition. | trivial |
| 429 | Doubled Cauchy space | `J_sq`, `J_natural`, `flow_eq`, `flow_not_diagonal` | F | Algebra; `W` nontrivial a supposition. | trivial |
| 473 | Pole counting | `pole_counting_second_order` | F | hODE cited; irreducibility and symmetric coefficients are suppositions. | trivial |
| 516 | Isotypic block | `isotypic_commutant`, `schur_division`, `isotypic_kernel_iff`, `ker_invertible_factor`, `selfAdjoint_schur` | P | Minor: determinant over C and H, and the count of Cauchy data. |  |
| 540 | Matrix ladder | `modal_ladder` | F | The homomorphism property is a supposition. | trivial |
| 588 | Chernoff composition | `evolution_from_updates`, `resolvent_laplace` | P | Bounded generators and the Euler family only, not a closed generator on a core. |  |
| 652 | Spin connection | `spin_implements`, `gamma_independent`, `spin_lift_faithful` | P | Covariant derivative and uniqueness for each spin structure missing. |  |
| 695 | Gluing and factorization | `gluing_bijective`, `cross_term`, `factorization_iff`, `interface_iff` | P | The factorization statement is for a finite set of points. |  |
| 717 | Modal source map | `modal_block_diagonal`, `invariant_functional_trace`, `natural_is_spectral` | F | Rotation invariance and commutation are suppositions. | trivial |
| 745 | Census | `census_three_finrank`, `census_pole_block`, `JointRealization.census` | F | `census_three_finrank` without hypotheses; `κ ≠ 0` a supposition; `JointRealization.census` discharged by the chain (`census_pole_block` uses `QEG.Unification.Joint`). | EH |
| 759 | Projector provenance | `projector_provenance`, `natural_projector_subspace`, `natural_is_spectral` | F | `C.naturality` is the earlier theorem on naturality; the rest are suppositions. | trivial |
| 774 | Weinless uniqueness | `return_differences_dense` | N | Only density of the return differences; the uniqueness statement is missing. |  |
| 804 | Remark: geometric quantization | - | T |  |  |
| 818 | Remark: Groenewold-van Hove | - | T | Remark citing a classical theorem (`CITED.md`: Groenewold–van Hove); not used in a proof. |  |

## Log

* 22/12/2026, first count on commit 68b14aa: F 52, P 33, H 6, N 2, T 8.
* 22/12/2026: l. 2947 P → F; Suppl. l. 202 P → F; l. 3229 H → P. Two families of published theorems had hypotheses that only trivial fields satisfy, and are corrected: the static
  tail (l. 3229) asked for compact support of the field instead of the source, which forces `Q₀ = 0`; the symplectic theorems (l. 3796) asked for one compact support for all times,
  which excludes radiation.
* 22/12/2026: l. 906, 3047, 3193, 4330 P → F.
* 22/12/2026: l. 430, 539, 4504 H → P (one statement of the postulate, `OnePostulate.lean`; the junction, the invariance of the state and the additive coordinate are derived).
* 22/12/2026: the criterion of F now includes the starting point of each theorem. The 53 rows marked F before that had not been checked for it are S. l. 708, 729, 743, 950, 962 are F with it
  (`CongruenceFromPostulate.lean`: naturality, which was a hypothesis, is derived from the postulate).
* 22/12/2026: l. 824, 906, 1044, 1101, 1212, 1287, 1392, 1509, 1559, 1590 S → F and l. 1157 P → F, with the starting point checked. `InertiaOpen` and `TensorLagrange` were citations and are now
  theorems (`inertia_open`, `tensorLagrange`); `RosenlichtCoupling` is derived from Rosenlicht's theorem.
* 23/12/2026: l. 1448, 1472 P → F. The hypothesis of `radical_integrable` asked `ℒ_X G = 0` for every function `X`, differentiable or not, and no degenerate field satisfies it:
  it is restated for the smooth local sections of the radical, as in the text. The signature on a connected stratum of constant rank is proved without `InertiaOpen`.
* 23/12/2026: l. 1640, 1943, 2017, 2054, 2254 S → F, after checking each starting point. Part (i) of l. 1640 now follows from the postulate; `tangent_same_signature` uses the proved `inertia_open`; l. 1943 stated for `M ü + K u = 0`.
* 23/12/2026: the chain field `unmarked` (the propagating block is primitive unmarked) entered as data; it is now derived from the postulate (`BlockReading`, `free_le_generated`, `unmarkedBlock_of_postulate`): further Cauchy data would be unrecorded response coordinates. l. 2176 stays P for its own reason.
* 23/12/2026: the field `K_bound` (polynomial bound of the Hessian symbol, not in the text) is removed. «Symbol» now includes that the representing integral converges (`Tame`), and `Cited.SymbolUnique` is the L¹ uniqueness theorem without growth bound. Pending in `an`: the existence of the symbol and its regularity at the primitive zero.
* 23/12/2026: clause (c) of Prop. «Consequences of the single substrate» is formalized on the response (`OrderOfChanges.lean`: `orderWorld`, `poly_of_order`), and the field `K_analytic` is removed: the chain reads each symbol entry by the order of changes in `W` (`OneChain.orders`), and polynomiality and analyticity of the symbol are derived. Pending in `an`: existence of the symbol, its continuity.
* 23/12/2026: the field `block_prim` (the propagating block is primitive unmarked) is removed: the chain reads the Cauchy data of every symbol representing the block in `W` (`OneChain.poleRead`), and the count `histDim ≤ 2`, hence degree ≤ 1, follows from the postulate. Still in `pole`: the frame data (a choice that exists in dimension ≥ 4) and `block_ne`.
* 23/12/2026: the field `block_ne` (the propagating block is nontrivial, premise of l. 2178) is removed: the chain reads the histories of the block in `W` (`OneChain.histRead`, `HistoryReading.lean`), and a vanishing block symbol would leave every smooth curve a history, an uncaused difference (`no_free_history`). The corresponding lemma «The primitive block propagates» is added to the paper text with the author's approval.
* 23/12/2026: `ξ₀` is no longer a field: the generator and vacuum are stated for every non-characteristic covector orthogonal to `ds`, and one exists (`OneChain.exists_ξ₀`, `exists_perp_nonnull`). Classified: `comparison` is the definition of a configuration (l. 1478-1481); `ds` is the history covector of the return reading. Pending: `ds_nc` (supposition of l. 2649-2651, to derive), the frame data of `pole` (they carry `n ≥ 2`, to derive from l. 3133-3135 before choosing the frame), and in `an` the existence and continuity of the symbol.
* 23/12/2026: RawReturn.real (premise, l. 3009-3012) replaced by the reading `returnedImWorld` (clause (e), l. 463-467; `returned_im_zero`); new `exists_pole_frame` (n ≥ 2 ⇒ sign frame with two equal transverse signs), awaiting the derivation of n ≥ 2. Reviewed: OK.
* 23/12/2026: `n ≥ 2` is derived. Supposition of the statements `changes` (the substrate changes along a history; paragraph after the principle, approved by the author); Lemma «The primitive block is nonzero» (`FieldReturn.two_le_of_changes`, `two_le_of_polT`, through `tt`); `OneChain.two_le`; the sign frame of `pole` is a choice whose existence is a theorem (`OneChain.exists_frame`). Witness: `Fr.ret_changes`. Reviewed: OK.
* 23/12/2026: classified with the text: `start` is the definition of the history map (l. 620-622, 667-668); `linC` is the complexified return on `W ⊗ ℝ²` (l. 3014-3023); `RawClause.hist` keeps the existence-free form (orbits are histories in every additive coordinate up to its unit; the additive coordinate is derived, `exists_additive`), and `additive_hist` moves to the chain. Reviewed: OK (after reverting an ∃-form that absorbed a derived existence).
* 23/12/2026: `lin` (continuous linear return on the chart) removed: the reading `relationWorld` (clause (e), l. 465-466, 600-603) gives linearity (`relation_linear`); the field return carries `FieldBR` (linearity only), and continuity of the return holds on each finite-dimensional block (`pullbackAlg`). Reviewed: OK.
* 23/12/2026: `F_cont` removed: clause (c), change is progressive, read as `progressiveWorld` (the datum at a point and the same datum composed of the differences along an approach; l. 452-453, 1015-1020) gives continuity (`continuous_of_progressive`). Remaining regularity items: `resp_cont`/`resp_diff` (norm continuity and derivative, not given by the reading), `Gf_smooth`, `RawReturn.cont` (closable through weak continuity with a refactor). Reviewed: OK.
* 23/12/2026: `RawReturn.cont` removed: the continuity of the histories is read through each continuous functional with `progressiveWorld` (`contRead`, l. 1009, 1015-1020); the positions are read on the histories (`histPositionWorld`, same content as `positionWorld`, l. 629-634); norm continuity on each finite-dimensional block follows (`continuous_of_functionals`, `pullbackAlg`). `QEG/Unification/Chain/Example.lean` adapted mechanically. Reviewed: OK.
* 23/12/2026: `resp_cont` removed: the response read at each regular configuration by its distance to the response there, with `progressiveWorld` (`respRead`, `continuousOn_of_progressive`). Regularity items left: `resp_diff` (R_resp, C¹) and `Gf_smooth` (R_reg). Reviewed: OK.
* 23/12/2026: `K_cont` removed: continuity of the symbol from `progressiveWorld` on the real and imaginary parts of its entries (`symRead`, `continuous_of_parts`). `mode`/`tt` documented as the definition of the chart (l. 2990-2993; Theorem l. 2916 is `TT.tt_quotient`); `K_symbol_of_trans` as the item of Definition R_resp. Reviewed: OK.
* 23/12/2026: S rows, batch 1 (independent check of the starting point): 2224, 2400, 2431, 2486, 2648, 2734, 2864, 2915, 2947, 3047, 3193, 3414 → F; 3645 → P (integer weights and `π_QEG` missing). Count: F 35, S 25, P 29.
* 23/12/2026: S rows, batch 2 (independent check): the remaining 25 rows → F (Fierz–Pauli uniqueness cites `Cited.FFTOrthogonalSymbols` in its docstring). Count: F 60, S 0, P 29, H 2, N 2, T 8.
* 23/12/2026: P rows 2141, 2176, 2288, 2339, 2531 → F (their missing items are covered by the derived polynomial symbol and by the derived continuity on finite-dimensional blocks). Count: F 65, P 24.
* 23/12/2026: 2990 (H) and 4219 (H) → F (`adjoined_copy` with the definition of the carrier block; `formWorld` a part of `W`); 430, 539 → F (`static_or_history`); 818 → T (Groenewold–van Hove in `CITED.md`). Count: F 69, P 22, H 0, N 1, T 9.
* 23/12/2026: 3645 → F (`piQEG`, `piQEG_ker`, `piQEG_degrees`). Count: F 70, P 21.
* 23/12/2026: 3645, post-check: `piQEG_degrees` restated against `modal_degree_table` (no longer arithmetic on assumed weights); `degree_zero_invariant` added.
