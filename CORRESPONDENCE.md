# Paper I ↔ Lean: correspondence table

Numbering of `QEG_Paper_I_AFLB_v5`. Each row gives the Lean file and the theorems that
formalize the statement. `lake env lean Certificate.lean` prints the axioms of every theorem
listed (only `propext`, `Classical.choice`, `Quot.sound`).

| Paper | Statement | Lean file | Main theorems |
|---|---|---|---|
| Principle 3.1 | Generation (the postulate) | `Readings` | `LabelFree`, `Generated`, `Record` (definitions); `physical_iff_generated`, `physical_of_generated` |
| Prop. 3.2 | Recorded data only | `Generation`, `Readings` | `physical_initial_const`; `countable_cover_iff_records`, `fixedByRecords_iff_countable`, `determined_iff_records` |
| Prop. 3.3 | Primitive congruence and selectors | `Generation` | `invariant_congruent`, `no_physical_of_no_fixed` |
| Prop. 3.4 | Order of changes | `Generation` | `economy`, `economy_stable` |
| Prop. 3.5 | Sequential primitive order | `Master`, `Quadratic` | `compGrade_two`, `even_grade_one_zero` |
| Prop. 3.6 | Reflexivity | `Generation`, `Unmarked` | `physical_even`, `even_of_unoriented` |
| Prop. 3.7 | Nothing supplied | `ReadingsGrades`, `Unmarked`, `Flat` | `undetermined_of_invariant`, `fixed_of_unmarked`, `scalar_zero_of_unitfree`, `positive_dilation_is_unit_change` |
| Thm. 3.8 | Minimal physical closure | `Generation`, `ReadingsGrades`, `VacuumPrimitive` | `primitive_grade_le`, `ClosureGrading.primitive_le`, `pole_determined_iff`, `vacuum_determined_iff` |
| §3.3 | Regularity (finite order), ℚ-structure and real extension | `Regularity`, `SimpleZero`, `Extension` | `contDiff_one_of_germs'`, `contDiff_two_of_germs'`, `symbol_quadratic`, `U_constant_simple`; `real_linear_ext`, `real_bilinear_ext` |
| Thm. 4.1, Eqs. (4.1)–(4.3) | Quadratic comparison, metric | `Quadratic`, `Forms`, `Coeffs`, `Orbits`, `Master` | `quadratic_comparison`, `quadratic_comparison_rat`, `metric_polarization`, `quartic_dim_gt`, `not_determined_of_three_le`, `chainA_derived` |
| Eq. (4.4) | Levi-Civita connection | `Naturality`, `NaturalityExists`, `Readings`, `Jets`, `Principle/LeviCivitaForced` | `natural_eq_levi_civita`, `exists_unique_natural`, `levi_civita_forced_substrate`, `connection_law_iff`, `covariant_eq_levi_civita`; jet laws derived: `pullback_jet`, `vpull_jet` |
| Thm. 5.1, Eqs. (5.1)–(5.5) | Reciprocal response and history action | `Reciprocity`, `Action` | `circulation_zero`, `history_action`, `history_action_unique` |
| Prop. 6.1 | Minimal spectral content (one simple pole) | `ReadingsGrades`, `Pole`, `Master` | `one_pole_derived`, `one_zero_congruent`, `two_zeros_invariant`, `chain_one_pole` |
| Thm. 6.2, Eqs. (6.2)–(6.4) | Primitive tensor pole, Fierz–Pauli seed, U constant | `FierzPauli`, `FPGeneral`, `SimpleZero`, `Regularity` | `fierzPauli_invariant`, `fp_unique_null`, `gauge_invariant_iff`, `U_constant_simple`, `symbol_quadratic` |
| Prop. 6.3, Eqs. (6.6)–(6.7) | One normalization; DeWitt parameter | `Pole`, `FierzPauli`, `Master` | `one_normalization`, `dewitt_half`, `dewitt_equation`, `dewitt_chain_full` |
| Lemma 7.1 | Persistent primitive return | `Lemma71`, `Preservation`, `Return` | `persistent_return_derived`, `persistent_return_group`, `infinitesimal_preservation` |
| Prop. 7.2 | Transverse quotient of the massless tensor | `TTKernel`, `Derived`, `Return` | `tt_quotient`, `tt_dim`, `fp_polarization`, `stationary_iff_euler`, `tt_dim_two_iff` |
| Thm. 7.3, Eq. (7.7) | Lorentzian return selects three spatial dimensions | `Return`, `Commutant`, `Master` | `persistent_return`, `commutant`, `no_return_high`, `return_D4`, `Substrate.return_iff` |
| §7, flat substrate | Unmarked stationary state is flat | `Unmarked`, `FlatField`, `Compat`, `Isotropy`, `Flat` | `stationary_flat_generated`, `stationary_flat_field`, `isotropic_const_curv_general`, `sylvester_frame` |
| Prop. 7.4, Eq. (7.10) | Conserved source and static tail | `Tail`, `Tail2`, `Derived`, `Closure`, `Green`–`Green4` | `static_response`, `virial_zero`, `virial_first`, `static_tail`, `vector_tail`, `tt_tail`, `staticStress_of_relabelling`, `staticCurrent_of_source`, `fundamental_solution`, `potential_weak`, `static_potential_solves` |
| Cor. 7.5, Eq. (7.11) | Inertia of a localized source | `Moments`, `Newton`, `NewtonExact`, `Dynamic`, `Coupling` | `monopole_const`, `first_moment`, `momentum_law`, `inertia`, `newtonian_mass_identity`, `localizedSource_of_relabelling`, `localizedSource_of_generation` |
| Cor. 7.6 | Free fall | `Moments`, `Newton`, `Christoffel`, `ExternalForce` | `free_fall`, `equivalence`, `free_fall_metric`, `newtonian_force` |
| Eqs. (8.1)–(8.3) | Symplectic carrier, helicity | `Helicity`, `Fock`, `Vacuum` | `helicity_split`, `helicity_orthogonal`, `flow_helicity`, `vacuum_unique`, `circular_ccr` |
| Prop. 8.1, Eq. (8.4) | Nonzero central action element (ħ ≠ 0) | `Quantum`, `HbarConcrete`, `StandardResults` | `comm_not_implements`, `primitive_noncommutative`, `hbar_ne_zero_of_implements`, `prop81`, `weyl_exists` |

Formalized in `QEG/Foundations` (table below): the uniqueness of the decaying static solution
(Liouville/Weyl), the generation of the proper orthochronous Lorentz group by coordinate
rotations and boosts, and Kay's uniqueness of the positive-frequency complex structure on every
finite family of modes. Cited: the completion to the full field space and the Fock functor
(Kay 1979, Bratteli–Robinson). The real continuum `V = ℝ ⊗ W` is the paper's modelling
(uniqueness of the real extension proved).

From the principle alone (`QEG/Substrate.lean`): `minimal_determined_grade` (Thm. 3.8 with Prop. 3.5), `metric_of_generation` (Thm. 4.1 from Principle 3.1), `return_iff` (Lemma 7.1 and Thm. 7.3: a persistent return exists exactly for `D = 4`).

## Paper I (current version), formalized in order

Labels of the current `QEG_Paper_I.tex` and its Supplementary Material (`S`). The clauses
of the single principle enter through the postulate `CarrierModel.single`, except (d) (`F_grade`) and those listed in `CHAINS.md` as fields of the realizations
(`QEG/PaperI/Model.lean`); every other statement is a theorem whose hypotheses are those fields,
earlier theorems, side conditions stated in the paper, or the standard results listed in
`CITED.md` (section «Paper I»). `#print axioms` for all of them is in `Certificate.lean`.

| Paper | Statement | Lean file | Main theorems |
|---|---|---|---|
| Principle, Prop. «Consequences», clauses (a)–(f) | Model of the principle | `PaperI/Principle`, `PaperI/Model` | `Carrier`, `CarrierModel`; `aut_zero`, `physical_iff_generated`, `selector`, `naturality`; `single`, `World.no_uncaused_difference`, `F_reversible`, `F_primitive` |
| Thm. «Quadratic comparison» | Quadratic comparison from (d) | `PaperI/Model`, `PaperI/Comparison` | `quadratic_comparison`, `comparison_rigid` |
| Thm. «Reciprocal response», history action | Zero circulation, history action, symmetric derivative | `PaperI/Model`, `PaperI/Reciprocity` | `reciprocal_response`, `relabelling_naturality_model`, `resp_natural` |
| Lemma «Finite comparison is polynomial» | Lemma 1101 | `PaperI/FinitePolynomial` | `finite_comparison_polynomial`, `finite_comparison_data_polynomial` |
| Lemma «Radical integrable» | Frobenius on the kernel of a constant-rank field | `PaperI/HistoryClause` | `radical_involutive`, `radical_integrable` |
| Prop. «Formal content of the reflexive clause» | Static and history returns | `PaperI/HistoryClause`, `PaperI/Locality` | `HistoryReturn.ofHistories`, `static_return_from_bareness` |
| Thm. «Minimal physical closure» (l. 824), (i) | The realization lies in a level that carries no coupling; the rigid level is selected | `PaperI/RigidLevel` | `candidateWorld`, `coupling_not_discrete`, `PrimitiveOperation.no_coupling`, `PrimitiveOperation.rigid_level_selected`; (ii) `first_closed_level` (`PaperI/Closure`) |
| Def. «Pole content», Thm. «Minimal spectral closure» | One simple real zero among all real symbols | `PaperI/Spectral`, `PaperI/PoleContent` | `minimal_spectral_closure`, `history_dim`, `gen_closed_iff`, `minimal_spectral_closure_general` |
| Lemma «Configuration space», (ii) | `φ*G ∼prim G`, `ℒ_ξG = 2∇_(μξ_ν)` | `PaperI/ConfigCongruence`, `PaperI/Geometry` | `relabelling_congruent`, `unmarked_relabelling_congruent`, `model_relabelling_congruent`, `lie_derivative_metric` |
| Thm. «Persistent return», signature | Retained return, Lorentzian signature, real roots | `PaperI/Return`, `PaperI/Persistence` | `retained_return`, `RetainedBlock.sign`, `lorentzian_signature` |
| Thm. «Carrier-determined tensor pole» | Fierz–Pauli seed from the Hessian; `D = 2` vanishing | `PaperI/TensorPole`, `PaperI/TensorPoleChain`, `PaperI/FPTwoDim` | `tensor_pole`, `gauge_of_symbol`, `tensor_pole_from_hessian`, `fp_vanishes_two`, `tensor_pole_needs_three` |
| Cor. «Scale-free Hessian», Lemma «Dimension weights» | Symbol dilation, `p = D − 2`, no mass term | `PaperI/Symbol`, `PaperI/MassExclusion` | `symbol_dilation`, `symbol_annihilation`, `scale_free_hessian`, `mass_term_excluded` |
| Lemma «Single-carrier normalization» | Scalar bare source, self-calibration, DeWitt form | `PaperI/Normalization`, `PaperI/NormalizationComposite` | `bare_source_scalar_irreducible`, `self_calibration_from_bareness`, `minus_one_degenerate_matrix`, `dewitt_from_calibration`, `dewitt_from_bareness`, `dewitt_trace_line_matrix` |
| Thm. «General-dimensional provenance», «Physical quotient» | TT quotient, counts | `PaperI/Quotient` | `tensor_pole_provenance`, `kernel_parametrization`, `physical_quotient_count` |
| Prop. «Static Green response» | Universal `1/r` tail, stability under dressing | `PaperI/GreenTailComposed`, `PaperI/TailDressing` | `universal_green_tail`, `dressed_inverse` |
| Lemma «Modal degrees», Thm. «Rank-one active scaling» | Degree table, one-dimensional dilations | `PaperI/ModalDegrees` | `modal_degree_equations`, `modal_degree_table`, `rank_one_active_scaling` |
| Prop. «Covariant symplectic structure» | Conserved symplectic current | `PaperI/CovariantSymplectic` | `symplectic_current_div`, `symplectic_current_closed` |
| §6, helicity, orbit action, matching | Helicity planes, canonical action, `J/ħ ∈ ℤ`, `J = ħ` | `PaperI/HelicityPlanes`, `PaperI/OrbitAction`, `PaperI/Matching` | `omega_on_helicity`, `quarter_turn_unique`, `helicity_orbit_action`, `descends_iff`, `faithful_iff` |
| §2, Prop. «Formal content of the reflexive clause» (l. 539) ⇒ mode data | History return of the block ⇒ generator `B`, `R_{[a,b]} = exp((t_b−t_a)B)`; `ModeData` built from the return | `PaperI/ReturnToMode` | `HistoryReturn.preserving`, `positions_transitive`, `recorded_form_preserved`, `character_connected`, `BlockReturn.exists_generator`, `PrimitiveRealization.ModeData.ofReturn` |
| §4, Thm. «Persistence is recurrence of the return» (l. 2531) on the realization | Every history of a transverse mode block is bounded and recurrent (`ω₀² = −c/a > 0`) | `PaperI/BlockPersistence` | `HistoryRealization.block_persistent` |
| §2, Cor. «Stage-stability» (l. 1392), (i) tangent clause | `L_x = m⁻¹DR_x` returns the datum (Euler) and, as a return, preserves `H` | `PaperI/StageTangent` | `euler_tangent`, `stage_stable_tangent` |
| §6, Thm. «Canonical action of closed orbits» (l. 4069), parametrization | `q_σ(A) = exp(σI₊A/J)q(0)`, period `2πJ`, action circle | `PaperI/OrbitAction` | `Orbit.action_parametrization` |
| §6, Lemma «Internal return requires nontrivial central character» (l. 4219), (ii) generator | Weyl-quantized quadratic Hamiltonian: `(i/ħ)[Ĥ,·]` = Hamiltonian vector field; oscillator `Ĥ_A/ħ` | `PaperI/QuadraticGenerator` | `weyl_quadratic_generator`, `heisenberg_eq_hamilton`, `oscillator_generator` |
| §4, Lemma «History parity» (l. 2400) on the realization | Reflection along `ds` (G-isometry, involution) reverses `ω`; the symbol at `±ω` is conjugate, `det K` even | `PaperI/HistoryParityRealization` | `dsRefl_iso`, `dsRefl_covector`, `AnalyticRealization.history_parity_symbol` |
| §4, Prop. «Analytic one-pole tangent is quadratic» (l. 2339), any signature | O(G) transitive on non-null quadrics (reflections); invariant scalar = Φ(q_G) | `PaperI/QuadricTransitive` | `quadric_transitive`, `invariant_scalar_quadric` |
| §6, Thm. «Full TT Fock representation» (l. 4346), uncertainty | `ΔQΔP ≥ |ħ|/2` from `[Q,P] = iħ` (Robertson) | `PaperI/Uncertainty` | `robertson` |
| §5, Prop. «Universal infrared static Green tail» (l. 3229), field equations from the action | Static scalar action `∫ z(¼|∇τ|² − ∇τ·∇φ) + ρφ + ½J_⊥τ`; stationarity ⇒ weak EL (integration by parts) ⇒ universal tail | `PaperI/StaticAction` | `fp_static_scalar`, `ibp_grad`, `static_EL`, `universal_green_tail_action` |
| §6, Prop. «Dilation covariance» (l. 4549), generator relation | `B'σ = λ⁻¹σB` derived from the time translation of dilated solutions | `PaperI/DilationCovariance` | `generator_of_flow`, `dilation_covariance_flow` |
| §4, Cor. «Local Lorentz and spatial frame groups» (l. 2734) | Frame group `O(η)` in a Lorentz frame; stabilizer of `u` = isometries of `(u^⊥, γ)` | `PaperI/Persistence` | `frame_group`, `spatial_stabilizer`, `stabilizer_of_spatial` |
| Suppl. S10, Prop. «Pole counting reduces to second order» (l. 473), composed | Scalar symbol on an irreducible block + minimal spectral closure ⇒ `P(ω) = a(ω² − z₁) I` | `PaperI/SpectralRealizations` | `SpecReal.pole_counting_second_order` |
| §5, Thm. «Rank-one active scaling» (l. 3645), derived | Temporal = spatial factor from the single dilation factor of the comparison on a timelike and a spacelike increment (`sector_factors_equal`); amplitude factor not independent; `p_m = 1`, `p_K = −1`, `deg J = 0` from the field action of degree `D − 2` at `D = 4` (no free homogeneity) | `PaperI/ModalDegrees` | `sector_factors_equal`, `rank_one_active_scaling_derived` |
| §5, Thm. «Rank-one active scaling» (l. 3645), kernel of `π_QEG` | `a+b+c = 0` ⇔ span of `LT⁻¹`, `LM⁻¹`, rank two | `PaperI/ModalDegrees` | `rank_one_active_scaling`, `boost_naturality`, `amplitude_factor`, `modal_action_dilation`, `piQEG_kernel_span`, `piQEG_kernel_independent` |
| §5, Lemma «Propagation of the primitive mechanical degree» (l. 3566), from the field action | With the quadratic action of degree `D − 2` (`action_degree`) and a modal reduction whose coefficients have degrees by definition, `deg m = D − 3`, `deg K = D − 5`; the dilation maps static solutions of `Kq = J` to solutions iff `deg J = D − 4` (no free homogeneity hypothesis) | `PaperI/ModalDegrees` | `mechanical_degree_from_action` |
| §6, Prop. «Covariant symplectic structure» (l. 3796), independence of Σ | Conserved, spatially compactly supported current ⇒ constant charge `∫ j⁰` | `PaperI/ChargeConservation` | `charge_conserved` |
| §3, Thm. «Complete comparison and exhaustion» (l. 1509), equivalence | Same relations and Gram ⇔ related by a carrier isometry | `PaperI/Geometry` | `complete_comparison_iff`, `readout_factors` |
| §4, Lemma «Relabelling-invariant analytic tensor symbol» (l. 2288), non-homogeneous germ | Each Taylor term inherits `K(Lk) = T K(k)` | `PaperI/TaylorInvariance` | `taylor_term_invariant` |
| Suppl. S11, Prop. «Matrix closure on an isotypic block» (l. 516), real Schur algebra | Commutant of `V^r` is `I_V ⊗ M_r(ℝ)`; poles = zeros of `det H` | `PaperI/IsotypicBlock` | `isotypic_commutant`, `isotypic_kernel_iff`, `SpecReal.ker_mul_invertible` |
| §6, Thm. «Winding fixes topology» (l. 4102), winding | Lifts unique up to 2πℤ; helicity orbit has winding σ; amplitude scaling preserves it | `PaperI/Winding` | `lift_unique`, `orbit_winding`, `winding_scale_invariant`, `Orbit.orbit_action_scaling` |
| §3–4, l. 906/2176, dressed symbols | `Φ = P·U`, `U` nowhere zero: zeros of `P`; primitive ⇒ `Φ = a(z−z₁)U` | `PaperI/DressedSymbol`, `PaperI/Closure` | `dressed_zeros`, `dressed_minimal_closure`; on analytic germs: the multiplicity of each zero of `P·U` (`U` an analytic unit) is its analytic order, and a level-`n` candidate `∏(z − z_j)U` has total multiplicity `n` (`poly_order`, `dressed_grade`, `spectral_grade_unit`, `spectral_grade_reparam`) |
| §5, Cor. «Inertia and free fall» (l. 3348), without bound-body hypothesis; conservation | Exact law `Ẍ = ½a − (Σ a_j∫S^{ji})/Q₀` (stress correction O(v²)); `⟨J, L_ξ g⟩ = 0` from invariance of the action and the sourced law | `PaperI/FreeFall` | `free_fall_with_stress`, `coupling_annihilates_relabellings` |
| Supplement, Prop. «Chernoff composition of the carrier evolution» (S13) | With the cited Chernoff and Laplace theorems: the evolution is the limit of repeated Euler updates `(1 + (s/N)𝔄)ᴺ` (stability proved), and the resolvent is the Laplace transform of the bounded evolution | `PaperI/Chernoff` | `euler_stable`, `evolution_from_updates`, `resolvent_laplace` |
| Supplement, Cor. «Spin connection is a carrier lift» | The spin lift `ω ↦ ¼ω_{ab}γ^aγ^b` implements `ω` on the gamma vectors and is injective (gamma vectors independent for nondegenerate `η`); proved, not cited | `PaperI/SupplementConstructions` | `spin_implements`, `gamma_independent`, `spinCover_holds`, `spin_lift_faithful` |
| §4, Prop. «The analytic one-pole tangent is quadratic» (l. 2339), on the realization | On the TT block (`HG⁻¹k = 0`, `tr(G⁻¹H) = 0`) the realization's symbol is `Φ(q_G(k)) tr(G⁻¹HG⁻¹H)` with `Φ(q) = −uq`, `u ≠ 0`: simple zero at `0`, quadratic jet `U(0) q_G` | `PaperI/OnePoleRealization` | `fp_on_TT`, `one_pole_tangent`; Cor. «Scale-free primitive Hessian» (l. 2486): `K₂ = c K_FP` with `c = U(0)`, `fp_coefficient_eq_U0` |
| §4, Prop. «The analytic one-pole tangent is quadratic» (l. 2339) and Supplement «Isotypic block», Schur step for every Schur type | On an irreducible real orthogonal representation (commutant `ℝ`, `ℂ` or `ℍ`), a self-adjoint equivariant operator is a real scalar (eigenspace argument, no Frobenius classification needed) | `PaperI/IsotypicBlock` | `selfAdjoint_schur` |
| §6, Cor. «Exact orbit–character matching» (l. 4282), helicity spectrum | From the CCR alone: `[ℓ̂, Q₀ ± iQ₁] = ±ħ(Q₀ ± iQ₁)`, same for `P`; circular creators `B± = b₀ ± i b₁` raise helicity by `±ħ`, circular annihilators satisfy the CCR, the Gaussian vacuum has helicity 0; so `ℓ̂ B₊ᵏB₋ˡΩ = ħ(k − l)B₊ᵏB₋ˡΩ ≠ 0` and the full turn `exp(2πiℓ̂/ħ)` is the identity on it | `PaperI/HelicitySpectrum` | `helicity_comm`, `raise_pow`, `helicity_spectrum`, `helicity_full_turn` |
| §6, Prop. «Covariant symplectic structure» (l. 3796), reduced form on a constrained sector | For fields with values in the kernel of linear constraints (TT: `h_{0μ} = 0`, `tr h = 0`), if `C^{00} = κ⟨·,·⟩` and `C^{0i} = 0` on that subspace, the current is `κ Σ(ḣ₁h₂ − ḣ₂h₁)`; the reduced form on Cauchy data is nondegenerate on any data space closed under `(h, ḣ) ↦ (ḣ, −h)`. The two conditions hold for the symmetric density of the realization, in flat coordinates adapted to the history direction (`coeff_TT`), which gives the density of `Ω_red` on the realization (`reduced_symplectic`) | `PaperI/GaugeNoether`, `PaperI/ReducedOnRealization` | `d1_constraint`, `omega_constrained`, `omegaData`, `omegaData_nondegenerate`, `fullCoeff`, `PrimitiveRealization.coeff_TT`, `PrimitiveRealization.reduced_symplectic` |
| Suppl., Prop. «Quadratic comparison from unmarked isotropy» (l. 202), uniqueness | `F = Q^{m/2}` for a unique positive-definite quadratic form `Q` | `PaperI/SmallCompletions` | `isotropy_quadratic_unique` |
| Suppl., Prop. «Regional gluing and effective factorization» (l. 695), last sentence | On a finite set of points: the quadratic action factorizes for every state iff the kernel vanishes across the cut; the regional states are independent iff there is no shared interface | `PaperI/SmallCompletions` | `factorization_iff`, `interface_iff` |
| §5, Lemma «Translations rotate the orbital quadrature factor» (l. 2947), factorization | `Q_k ⊗ W → fields` is injective for `k ≠ 0`; the translation by `a` acts as the rotation of angle `k·a` on `Q_k` and as the identity on `W` | `PaperI/SmallCompletions` | `planeWave_injective`, `planeWave_translation` |
| §6, Prop. «Covariant symplectic structure» (l. 3820-3824), the reduced form on modes | `∫(π₁·h₂ − π₂·h₁) d³x = ∫d³k Σ_r (p₁q₂ − p₂q₁)` for transverse traceless Cauchy data, with real mode coordinates in an orthonormal basis of `W(k)` (which has two elements for `k ≠ 0`); for the density of the realization, with `π = κ∂_t h^TT` | `PaperI/ModeSymplectic` | `Modes.plancherel_real`, `Modes.exists_basis`, `Modes.reduced_modes`, `Modes.realization_modes` |
| §5, Prop. «Universal infrared static Green tail» (l. 3229), (i) for the spatial components and (iii), on the realization | For a static smooth field of symmetric tensors whose source `J = 𝕂h` has compact support (the field has not), in flat coordinates with comparison `±diag(1, −1, −1, −1)`: the stress is conserved; `J^{uu} + ΣJ^{ii} = −2zΔφ`, derived from the density; `φ = Q₀/(8πz r) + O(r⁻²)`, `Q₀ = ∫J^{uu}`, when `φ` is bounded by `C/r`; `z` is the static transverse traceless stiffness (`Stiffness`); and there is such a response with `Q₀ = 8πz`. Not formalized on the realization: `∂_iJ^{iu} = 0`, (iv), and a general analytic `F_stat` | `PaperI/StaticSource`, `StaticTail`, `StaticTailExample` | `realization_static_stress`, `StaticTail.exists_scalar`, `StaticTail.poisson`, `StaticTail.green_tail` |
| Supplement, Prop. «Hodge realization of the reflexive source return» (S8), the map `h ↦ h(*·,·)` | `𝒥h = h(J·,·)` preserves `Sym²₀`, `𝒥² = −1`, commutes with rotations, anticommutes with the reflection, and equals `−I₊` in polarization coordinates | `PaperI/HodgeQuarterTurn` | `hodgeT_W0`, `hodgeT_sq`, `hodgeT_rot`, `hodgeT_refl`, `hodgeT_Iplus` |
| Supplement, Prop. «Matrix closure on an isotypic block» (S11), every Schur type | Schur algebra is a division algebra (`schur_division`); components of an equivariant block map lie in it, so the commutant is `M_r(𝔻)` (`isotypic_components_commute`); the inverse of an invertible equivariant map is equivariant, so poles = non-invertibility in `M_r(𝔻)` (`equivariant_inverse`); invertible factors keep kernels (`ker_invertible_factor`); self-adjoint Schur for all types (`selfAdjoint_schur`) | `PaperI/IsotypicBlock` | `schur_division`, `isotypic_components_commute`, `equivariant_inverse`, `ker_invertible_factor` |
| Supplement, Prop. «Modal source map» (S16) | In the frame adapted to `u`, an `O(3)`-equivariant pairing on the symmetric carrier is block diagonal between `𝓗_sc`, `𝓗_tr`, `𝓗_sh`: the reflection `Q = −1` separates `𝓗_tr`, and an invariant functional on `3 × 3` matrices is a multiple of the trace; within `𝓗_sc` the projectors are spectral projectors of the Hessian | `PaperI/ModalSource`, `PaperI/ProjectorSpectral` | `invariant_functional_trace`, `rot_conj`, `modal_block_diagonal`, `natural_is_spectral` |
| Supplement, Cor. «Projector provenance» (S18), quotient and marked cases | A linear map natural under every isometry preserving a recorded subspace `N` (null/constraint distribution, or the span of a marked source, momentum or label) is `a P_N + b P_{N⊥}`; a natural projector is `0`, `P_N`, `P_{N⊥}` or `1` (the spectral case is `natural_is_spectral`) | `PaperI/ProjectorProvenance` | `natural_map_subspace`, `natural_projector_subspace` |
| Supplement, Cor. «Three-dimensional carrier census» (S17), pole block identified | The physical radiative quotient `ker 𝕂_FP / im 𝒟_k` at a null momentum has dimension 2 (`ttEquiv₂`), equal to `dim Sym²₀` of the transverse plane; its complement in `Sym²(ℝ^{1,3})` has dimension 8 | `PaperI/CensusPole` | `census_pole_block` |
| §2, Prop. «Formal content of the reflexive clause» (l. 539) and Prop. «Persistence = recurrence» (l. 2531), mode data from the return | The realization is built from the history return of each transverse block (`ReturnData`); the mode data are obtained by `ModeData.ofReturn`, the history and joint realizations are constructed from it, and the master theorems hold on it | `PaperI/ReturnRealization` | `ReturnData`, `ReturnData.toMode`, `ReturnRealization.toHistory`, `ReturnJoint.toJoint`, `paperI_master_return` |
| §5, proof of Theorem «Persistence» (l. 2609-2618), irreducibility and orbits | The TT block is irreducible under `SO(n)`, `n ≥ 2` (the text takes it from `ν(W) = 1`); what holds for one returned datum holds for the block | `PaperI/TTIrreducible`, `PaperI/HistoryRealization` | `tt_irr`, `tt_all_of_one`, `JointRealization.tt_gen_sq` |
| §2, Prop. «Formal content of the reflexive clause» (l. 539), full TT block | The generator, the group, the invariance of the block and the continuous `±1` character of `SO(n)` used by `TTModeData` are derived from the return of the block, natural under rotations up to the unmarked orientation; the master theorem holds with the TT data built from its return | `PaperI/ReturnToTT`, `PaperI/ReturnRealization` | `generator_preserves`, `generator_sign`, `character_continuous`, `TTReturnData`, `TTReturnData.exists_mode`, `TTReturnData.toMode`, `ReturnJoint.toJoint`, `paperI_master_return` |
| §3, Thm. «Sequential neutrality and the lifted action» (l. 1875), single valuedness | The recorded circulation is read on every closed polygonal regular history (`circ_recorded`); its circulation vanishes (`poly_circulation_zero`), so the periods vanish, polygonal accumulated response is history-independent, every point of a connected open regular set is reached, and `𝒮` is single valued with `D𝒮 = 𝓔`, unique up to a constant (no universal cover needed once the periods vanish) | `PaperI/Bridge`, `PaperI/PolygonalAction` | `polyInt`, `PolySeg`, `poly_circulation_zero`, `triangle_recorded`, `polyInt_path_indep`, `polygonal_reach`, `CarrierModel.single_valued_action`; remark on `p dq`: `pdq_even` |
| §5, Cor. «Inertia and free fall» (l. 3348), conservation w.r.t. the full configuration, on the model | Relabelling naturality of the history action (master theorem 3) + sourced law ⇒ the source annihilates the first-order action of every automorphism family through `G` (`∇J = 0` for the full `G`) | `PaperI/SourceConservation` | `CarrierModel.source_annihilates_relabellings`, `action_natural_const`, `source_annihilates_stationary` (reference = stationary carrier, no normalization) |
| §5, Cor. «Inertia and free fall» (l. 3348) and Prop. «Green tail» (l. 3229), conservation of the source on the realization | Noether–Bianchi identity: for the realization's Euler operator, whose symbol satisfies the cubic condition (`noether_cubic`), the source `J = 𝕂h` of any smooth field is divergence-free pointwise, `∂_μ J^{μν} = 0` | `PaperI/GaugeNoether`, `PaperI/RealizationNoether` | `euler_d1`, `source_div_free`, `realization_cubic`, `realization_source_conserved` |
| §6, Prop. «Represented field state is the Fock vacuum» (l. 4504), energy frame from Ω_red | `B = SΩ_c⁻¹S` skew, conjugates the flow, `E ↦ 1`, `Ω_c ↦ B⁻¹` | `PaperI/EnergyFrame` | `FieldFock.energy_frame_of_symplectic` |
| §3, Lemma «Physical quotient is a manifold» (l. 1448), descent | In a Frobenius chart, leaf-invariant `G` with radical along leaves is basic and descends to a nondegenerate `Ḡ` on the leaf space | `PaperI/LeafDescent` | `leaf_descent`, `radical_involutive`, `radical_integrable`; with the hypothesis `L_X G = 0` as stated: `lieLeafG`, `leaf_descent_lie` |
| §3, Thm. «Sequential neutrality and lifted action» (l. 1875), global action | Vanishing periods on a connected open component ⇒ single-valued `𝒮` with `D𝒮 = ℰ`, unique up to a constant | `PaperI/GlobalAction`, `PaperI/Reciprocity` | `global_history_action` (generic), `goodPath_all`, `path_indep`, `global_action`, `global_action_unique` |
| Suppl. S6, Prop. «Integer homotopy class» (l. 307), fibrewise retraction | Flattened forms in the fibre; straight-line homotopy stays in the fibre; flattened forms ≅ lines | `PaperI/TopologicalSectors` | `flat_inFibre`, `retraction_in_fibre`, `flat_eq_iff`, `flatOf_eq`, `deformation_retraction` |
| §3, Lemma «Configuration space» (l. 1640), (i)–(ii) on sections | Configuration = section; every relabelling (diffeomorphism) is a congruence acting by pullback `(Dφ)ᵀH(φ·)Dφ`, functorial; Lie derivative in any chart | `PaperI/DiffeoPullback`, `PaperI/SectionRealization` | `pullT_comp`, `pullT_affine`, `pullT_vecF`, `lieT_const`, `SectionRealization`, `SectionRealization.toFlat` |
| §3, Lemma «Configuration space» (l. 1640), (ii) congruence derived | On the unmarked carrier every relabelling acting by pullback is an automorphism of the stage (`aut_zero`); the fields only state the pullback action | `PaperI/FlatRealization` | `FlatRealization.mem_aut`, `pullAff_aut` |
| §3, Lemma «Configuration space» (l. 1640), (i) «no other configuration variable» | Two quadratic comparisons agree iff their symmetric carrier forms agree (polarization), so every readout of the complete data is a function of `G`, and `G` is one | `PaperI/Reconstruction` | `no_other_configuration_variable`, `readout_factors_gram` |
| §4, Prop. «Persistence supplies a positive variational representative» (l. 1943), M and K | From bounded histories: `M = A`, `K = AW` symmetric positive definite and `ü + Wu = 0 ⇔ Mü + Ku = 0` | `PaperI/Bridge` | `persistence_multiplier_of_bounded`, `persistence_variational_MK` |
| §5, Thm. «Carrier Newton–Hooke normal form» (l. 2779), (i) on the realization | On each mode block `M = m1`, `K = k1`, `m = q_G(ds)`, `k = −q_G(ξ)`, `k/m = ω² > 0` | `PaperI/HistoryRealization`, `PaperI/NewtonHookeRealization` | `HistoryRealization.newton_hooke_mode`; (ii)–(iii) on the realization: orientation `s = sign m`, `sM, sK > 0`, compliance symmetric and positive, `HistoryRealization.newton_hooke_oriented` (with `action_sign_involution`, `compliance_positive`) |
| §6, Lemma «Reparametrization-invariant action metric» (l. 3735) | `g_J = √(MK) g₀ = Mω g₀` is unchanged by `M ↦ λM`, `K ↦ K/λ`; in the unit-rate chart the mode Lagrangian is `½ g_J(q̇, q̇) − ½ g_J(q, q)`; on a mode of the realization with the oriented `M, K` | `PaperI/ActionMetric`, `PaperI/NewtonHookeRealization` | `reparam_lagrangian`, `action_metric_invariant`, `jacobi_metric`, `unit_rate_chart`, `HistoryRealization.action_metric_mode` |
| §2, Thm. «Primitive faithful character» (l. 962), circle = action circle (l. 4069) | Kernel of a phase representing the orbit return is `2πJ ℤ` (`hfaith` derived from `action_parametrization`); `χ(σA) = exp(2πiA/A_*)` | `PaperI/FaithfulOrbit` | `faithful_character_orbit` |
| §6, Prop. «The represented field state is the Fock vacuum» (l. 4504), on Ω_red | Any finite family of modes (any number of helicity planes): Ω = Gram of `Ω_red`, antisymmetric; energy frame `B = SΩ⁻¹S`; every represented state is the vacuum | `PaperI/FieldVacuumRed` | `omegaGram`, `omegaGram_antisymm`, `field_vacuum_red` |
| §6, Thm. «Field-level one-particle structure» (l. 4429), (i) energy, and Prop. (l. 4504) composed | `E(a,b) = ½Ω_red(a, Ab)` with `A(q,v) = (v, c²Δq)` (`energy_eq_omega`, by `ibp_grad`); `E ≥ 0`, `E(a,a) = 0 ⇒ a = 0` (`energy_pos`); Gram positive definite on independent modes; energy frame `S = √E` and vacuum | `PaperI/FieldEnergy` | `SData`, `energyB`, `energy_eq_omega`, `energy_pos`, `energyGram_posDef`, `field_vacuum_energy`, `energyGram_flow`, `field_vacuum_flow` (frame generator = flow `A` conjugated by `S = √(2E)`) |
| §6, Prop. «Covariant symplectic structure» (l. 3796), on fields | Leibniz: `∂_μω^μ = divCurrent` (`div_curr`); conserved on solutions (`curr_closed`); `∫_{Σ_t} ω⁰` independent of the slice for spatially compact solutions (`omega_slice_independent`) | `PaperI/SymplecticField` | `theta`, `curr`, `div_curr`, `curr_closed`, `omega_slice_independent`, `omega_late_vanishing` |
| §6, Prop. «Covariant symplectic structure» (l. 3796), degeneracy | Noether identity `K(k)·G(k) = 0` ⇒ linearized relabellings solve the linearized equation (polarization of the cubic form, symmetric third derivatives); compactly supported relabellings are degeneracy directions of `Ω` on every slice | `PaperI/GaugeNoether` | `polarization3`, `cubic_symm_zero`, `cubic_contract_symm`, `gauge_solves`, `gauge_degenerate`, `omega_gauge_invariant` (Ω depends only on classes modulo relabellings), `omega_representative_independent` (Ω depends only on the symbol: independent of the representative of Θ), `omega_sector` (on a sector with `C^{00} = κδ`, `C^{0i} = 0`, Ω is κ times the reduced form `∫(v₁q₂ − v₂q₁)`) |
| §6, Prop. «Covariant symplectic structure» (l. 3796), on the realization | Position-space coefficients `C = sym(c)` of the realization's density; reciprocity gives `C^{μν}_{pq} = C^{νμ}_{qp}`; `K·G_relab = 0` gives the cubic Noether identity; relabellings `∂_iξ_j + ∂_jξ_i` are degeneracy directions of `Ω` on every slice | `PaperI/RealizationNoether` | `symCoeff`, `relabCoeff`, `AnalyticRealization.noether_cubic`, `AnalyticRealization.realization_gauge_degenerate` |
| §5, Prop. «The primitive return acts on the retained TT datum» (l. 2990) | The helicity-two part of `Sym²(T*M)` is exactly `W_k`, and every equivariant map from `W_k` has range in `W_k` (single occurrence); the flow of all Cauchy data is `g ⊗ 1` only where `sin ωs = 0`; every history is uniquely a sum of two returns of opposite orientation, and is one return exactly when `q̇ = Aq`; on the realization with its return generator. The adjoined copy, read as a second bearer (hypothesis `hcopy`), is excluded by the postulate | `PaperI/ReturnDatum` | `helicity_two_once`, `intertwiner_range`, `doubled_flow`, `history_split`, `returned_iff`, `return_ne_zero`, `JointRealization.tt_history_split`, `no_adjoined_copy`, `block_ne_iff` |
| §5, Thm. «Physical quotient of the homogeneous carrier» (l. 3193), on the realization | The radical of the Hessian symbol for the carrier comparison itself, any signature and `D ≥ 3`: off the cone it is exactly the relabelling orbit (no second pole), on the cone it is `{H : H G⁻¹k = ½ tr(G⁻¹H) k}`; at `D = 4` dimensions `Sym² = 10`, radical 6, orbit 4, quotient 2 | `PaperI/SymbolRadical`, `PaperI/PhysicalQuotient` | `fp_polar`, `radical_iff`, `eul_offshell`, `eul_null`, `physical_quotient_dim`, `physical_quotient_four`, `PrimitiveRealization.symbol_radical`, `JointRealization.physical_quotient` |
| §5, Thm. «Physical quotient of the homogeneous carrier» (l. 3193), constraints | Rank of the Euler restriction at characteristic momentum is `n+2` (= 4 at d = 3): Hamiltonian constraint `h₋₋`, `n` transverse momentum constraints `h₋A`, transverse trace `Σh_AA`, independent; the longitudinal equation is dependent by the Noether identity `k^μE_μν = 0` | `PaperI/Quotient` | `noether_null`, `eulerL`, `constraintL`, `constraintL_surjective`, `euler_rank` |
| §4, Thm. «Relabelling quotient of the symmetric carrier at a characteristic covector» (l. 2864) | `𝒟_k` injective of rank `D = n+2`; a symmetric tensor is a relabelling iff its components without a `+` index vanish, so `Ξ ∝ h₋₋`, `A^cmp ∝ h₋A`, `τ`, `t^TT` (from `h_AB`) are a complete set of quotient invariants (null-frame form of the adapted decomposition) | `PaperI/Quotient` | `gaugeL`, `relabelling_quotient`; quotient isomorphism `Sym²/im 𝒟_k ≃ ℝ ⊕ W_⊥* ⊕ Sym²(W_⊥*)`: `invL`, `invL_surjective`, `relabellingQuotientEquiv` |
| §3, Thm. «Bilinear reconstruction» (l. 1472), (i) on the model | `G = ½D²F(0) = B` with `B` from `quadratic_comparison` (`metric_half_hessian`); `F` constant on cosets of the radical; the induced form on `V/rad` has trivial radical | `PaperI/Reconstruction` | `CarrierModel.metric_half_hessian`, `CarrierModel.radical_invariant`, `CarrierModel.quotient_nondegenerate` |
| §3, Thm. «Complete comparison and exhaustion» (l. 1509), complete data | The comparison on all linear combinations of a family ⇔ its Gram matrix (`complete_data_iff_gram`); every readout of the complete data factors through relations and Gram (`readout_factors_gram`) | `PaperI/Reconstruction` | `CarrierModel.complete_data_iff_gram`, `CarrierModel.readout_factors_gram` |
| §2, Lemma «Moduli rigidity of grade two» (l. 1157), (ii) completed | No orbit open; uncountably many orbits (an uncountable family of pairwise non-congruent forms, from the coupling on a ball of its locus) | `PaperI/Rigidity` | `grade_no_open_orbit`, `grade_uncountable_orbits` |
| §5, Cor. «Local Lorentz and spatial frame groups» (l. 2734), on the realization | The stabilizer of the history covector preserves `ds^⊥` and its negative definite spatial form (from `lorentzian`) | `PaperI/HistoryRealization` | `HistoryRealization.spatial_stabilizer_realization` |
| §6, Prop. «Dilation covariance of the quantum kinematics» (l. 4549), field level | `Ω_red` bilinear on regular Cauchy data, dilation linear, `σ_λ^*Ω_red = λ²Ω_red` ⇒ `σᵀB'⁻¹σ = λ²B⁻¹` on mode families; σ = √λ·orthogonal, commutes with J, scales g by λ² | `PaperI/FieldDilation` | `CData`, `omegaB`, `dilL`, `dilation_covariance_field` |
| §5, Def. «Pole content» (l. 2100) and Thm. «Lorentzian signature» (l. 2648), irreducibility | Pole content of a completely reduced block counts irreducible summands (`blockGrading`, `block_history_dim`); minimal closure gives one summand and one simple pole (`block_minimal_closure`); an indefinite transverse plane gives two null summands (`indefinite_complete_reduction`), so for `n = 2` the transverse directions have equal sign; for `n ≥ 3` the plane is chosen with equal signs (`exists_equal_sign_pair`) | `PaperI/PoleContent`, `PaperI/HistoryRealization` | `blockGrading`, `block_closed_iff`, `block_minimal_closure`, `CompletelyReduced`, `indefinite_complete_reduction`, `ModeData.σ_AB`; Thm. «Minimal physical closure» (ii): `Graded.supplied`, `first_closed_level` (`PaperI/Closure`) |
| Consistency of the complete chain (Supplement, «Nonvacuity of the hypothesis class») | A carrier and a `ChainData` on it, with the first variation of the Einstein–Hilbert action as response; this is the witness of the Supplement, with `c = 1` | `PaperI/EHDensity`, `EHInvariant`, `EHSpace`, `Superposition`, `EHAction`, `EHCarrier`, `EHPole`, `EHChain`, `ChainExample` | `EH.scalar_density`, `EH.act_natural`, `EH.flatS`, `EH.chain_nonempty`, `EH.applied`, `EH.fock_state` |
| Consistency of the return part of the chain (l. 2658-2674, 2690-2700, 3093-3096) | A return of the field block in `D = 4` with the data of every transverse block; a `ChainData` from its section, symbol and block | `PaperI/FieldReturnWitness`, `QuarterTurn`, `PlaneWitness`, `ChainWitness` | `RetWitness.fieldReturn`, `RetWitness.exists_plane`, `chain_of_pole` |
| Paper I on one chain | Flatness, quadratic comparison, reciprocity, signature, `D = 4`, the return generator of a mode block and the field vacuum, on realizations each built on the previous one, with one return for the whole field block | `PaperI/PaperIChain` | `ChainData`, `ChainData.exists_tt`, `paperI_chain` |
| §5, proof of Theorem «Lorentzian signature …» (l. 2658-2674), action on transverse modes | The return of the field block commutes with the translations of the slice, carries a mode of covector `ξ` to one of covector `ξ`, and restricts to the return of `W_ξ`; the plane and the TT block read the same restriction | `PaperI/FieldReturn`, `PaperI/FieldReturnToMode` | `FieldReturn.commT`, `mode_ret`, `retBlock`, `retBlock_nat`, `plane`, `ttBlock`, `transverse_signs`, `history_planeTT`, `PlaneData.exists_tt`, `mode_generator` |
| §3, Lemma «Configuration space» (l. 1640), (ii) relabellings (l. 1687-1694) | The relabellings are the diffeomorphisms of the chart acting by pullback, `F^{φ^*G}_x(v) = F^G_{φ(x)}(dφ_x v)`; `φ^*G` and `G` read the same, from the postulate | `PaperI/ChartCarrier` | `pull_comparison`, `Relab`, `ChartCarrier.relabelled_same`, `ChartSection.pullDiff` |
| §4, Corollary «The unmarked stationary carrier is flat» (l. 2254) | Isotropic curvature (unmarked frames), scalar carried by relabellings, congruence to the dilations from the postulate for their choice, «a dimensional ruler» (`single_scale`, `selected`) ⇒ Riemann = 0; global flat chart; the flat realization | `PaperI/FlatFromModel`, `PaperI/PaperIMaster` | `UnmarkedSection.riemann_zero`, `UnmarkedSection.globalFlatChart`, `UnmarkedSection.toFlatRealization`, `paperI_master_sections`; no cosmological term: `invariant_cov_scalar`, `invariant_contra_scalar` (an `O(G)`-invariant symmetric tensor is `Λ G⁻¹`), `first_variation_flat`, `ScaledRealization.no_cosmological_term_dilated`, `FlatRealization.no_cosmological_term_flat` (by naturality) (`PaperI/CosmologicalTerm`) |
| §3, Lemma «Configuration space» (l. 1640), (ii) the flow (l. 1694-1698) | `d/dt φ_t^*G = ℒ_ξ G` at `t = 0`, pointwise and on configurations | `PaperI/RelabellingFlow` | `Hann.lie_deriv`, `Hann.flow_deriv`, `Hann.flow_isDiffeo`, `Hann.smoothFamilies_chart`; flow of a compactly supported field cited |
| §3, Lemma «Configuration space» (l. 1640), (iii) the unforced law | `𝓔_G = −J_G`, no source mark recorded ⇒ `J = 0` and `𝓔 = 0` | `PaperI/ResponseLaw` | `ResponseLaw`, `ResponseLaw.unforced`, `FlatRealization.stat`; the covector type of the response is the type of `CarrierModel.resp`, and that the pointwise forms with different ratios `b/a` are inequivalent is `dewitt_ratio_free` (`PaperI/Geometry`) |
| §3, Lemma «Configuration space, relabelling action» (l. 1640) ⇒ realization | Isometries, translations and the dilation act by pullback and are automorphisms (derived from `Gbar_flat` and `pullAff`) | `PaperI/FlatRealization`, `PaperI/ScaledRealization` | `FlatRealization.iso`, `FlatRealization.trans`, `pull_constField`, `ScaledRealization.dilRelab`, `pull_dilation` |
| §4, Lemma «Refinement dilation» (l. 2224), `σ_λG = λ²G` | Polarization of `v ↦ F(λv)` is `λ²G` (quadratic comparison) | `PaperI/Geometry`, `PaperI/ScaledRealization` | `refinement_dilation_metric`; on the realization: `ScaledRealization.metric_dilation`, `ScaledRealization.resp_scale` (`DS_{λ²G}(λ²h) = λ^p DS_G(h)`), `ScaledRealization.stationary_dilation_iff` |
| §6, Prop. «Dilation covariance» (l. 4549), `σ_λ^*Ω_red = λ²Ω_red` | Field-level: `∂_t` gives `λ⁻¹`, `d³x` gives `λ³` | `PaperI/SymplecticDilation` | `omega_dilation`, `gram_dilation` (mode matrices, `hΩ`) |
| §6, Cor. «Exact orbit–character matching» (l. 4282): spectrum derived | `ħ(n₁+n₂+1)` and `ħ(n+½)` from `[a,a†]=1`, `aΩ=0` in the Schrödinger realization of the TT modes | `PaperI/OscillatorSpectrum` | `number_eigen`, `fock_ne`, `two_mode_eigen`, `g_ccr`, `frequency_action_spectrum`, `one_mode_spectrum`, `full_turn_on_spectrum`, `least_eigenvalue` |
| Thm. «Carrier Heisenberg extension» | The symplectic form is recorded by the represented operators, hence a nontrivial central character (Lemma l. 4219); group law, SvN covariance | `PaperI/InternalReturn` | `form_recorded`, `internal_return_nontrivial`, `hmul_assoc`, `symplectic_implemented` |
| Thm. «Fock representation» | CCR derived | `PaperI/FockDerived` | `ladder_ccr`, `tt_fock_relations` |
| Thm. «Field Fock», (i)–(ii) | Energy frame, `J = A|A|⁻¹`, uniqueness (finite family of modes) | `PaperI/FieldComplexStructure`, `PaperI/FieldVacuum` | `ker_zero`, `energy_frame`, `field_J`, `field_J_mode`, `J_unique` |
| Prop. «Field vacuum» | Invariant state: no linear term, `J`-linear covariance, least energy | `PaperI/FieldVacuum` | `linear_term_vanishes`, `covariance_commutes`, `vacuum_least_energy` |
| Props. «Intertwiners», «Dilation covariance» | Intertwiner forms, dilation covariance | `PaperI/Intertwiners` | `intertwiner_form`, `anti_intertwiner_form`, `dilation_covariance`; `FieldFock.dilation_covariance_frame` (`PaperI/DilationCovariance`: `σᵀσ = λ`, `σJ = Jσ` via `J_unique`, `σ⁻¹R(t)σ = R(t/λ)`, `σ*g_𝒵 = λ² g_𝒵`) |
| App. «Unique invariant form», «Null-shell reduction», «Rank eight» | FP uniqueness, null shell, `det C(k) = −ρ⁴/4` | `PaperI/TensorPole`, `PaperI/Quotient`, `PaperI/RankEight` | `tensor_pole`, `tensor_pole_provenance`, `rank_eight_form`, `invariants_gauge`, `rank_eight_det` |
| App. «Central action character» | Orientation and unit glue | `PaperI/Gluing` | `orientation_and_unit_glue`, `chain_glue` |
| A model of the clauses of the principle (the witness of the Supplement is `EH.chain_nonempty`) | A model of the clauses | `PaperI/Witness` | `model`, `witness_quadratic` |
| S «Pair neutrality» | Jordan–von Neumann | `PaperI/PairNeutrality` | `pair_neutral_quadratic`, `quadratic_parallelogram` |
| S «Isotropy», «Closed plane return», «Plane-wise reflexivity» | Quadratic regime on a definite locus | `PaperI/QuadraticCharacterizations` | `isotropy_quadratic`, `exp_smul_J`, `return_plane_quadratic`, `planewise_pair_neutral` |
| S «Topological sectors» | Minority line, convex fibres | `PaperI/TopologicalSectors` | `fibre_convex`, `minority_line_unique` |
| S «Cauchy predictivity», «Hodge return», «Doubled Cauchy space» | Lorentzian inertia, `n = 2`, `𝕁² = −1` | `PaperI/CauchyPredictivity`, `PaperI/HodgeReturn`, `PaperI/DoubledCauchy` | `hyperbolic_iff`, `definite_not_hyperbolic`, `scalar_of_commutes_SO`, `commutant_rotation`, `square_minus_one`, `J_sq`, `flow_not_diagonal` |
| S «Further realizations of the spectral class» | Ostrogradsky, matrix closure, ladder, Chernoff | `PaperI/SpectralRealizations` | `symmetric_commutant_scalar`, `symbol_scalar`, `ostrogradsky_from_closure`, `ker_mul_invertible`, `modal_ladder`, `generator_skew`, `energy_conserved` |
| S «Further constructions» | Invariance counterexamples, spin lift, gluing, census, provenance, Weinless density | `PaperI/SupplementConstructions` | `rank_one_not_invariant`, `rank_one_not_involutive`, `spin_implements`, `gluing_bijective`, `cross_term`, `svt_dimension`, `census_three_finrank`, `census_TT` (`PaperI/CensusSpaces`), `projector_provenance` (`PaperI/ProjectorProvenance`), `return_differences_dense` |

### Second round (21/12): naturality, realizations and symbols

| Paper I | Lean | Status |
|---|---|---|
| Lemma «Relabelling-invariant analytic tensor symbol»: `O(G)`-naturality of the symbol | `ONaturality.O_natural_from_invariance`, `symbol_linear`, `formOf_pull`, `symbolQ_transform` | derived from the isometry invariance of the Hessian |
| Thm «Carrier-determined primitive tensor pole», gauge and isometry inputs | `FlatRealization.D_iso_invariant`, `D_relab_annihilates`, `tensor_pole_model`, `tensor_pole_model'` | derived from clause (a) (`resp_natural`), stationarity, reciprocity |
| Hermitian / real symbol | `symbol_hermitian`, `symbol_conj`, `AnalyticRealization.K_real`, `K_even` | derived |
| Lemma «Refinement dilation of carrier states», exponent `p` | `ScaledRealization.D_scale`, `mult_pos_power`, `symbol_homogeneous` | derived from clause (f) on the response line and `δ_λ` as relabelling |
| Cor. «Scale-free primitive Hessian»: homogeneous analytic germ is a polynomial | `homog_analytic_line`, `homog_analyticAt`, `homog_analytic_poly`, `AnalyticRealization.K_poly` | derived |
| Cor. «Scale-free primitive Hessian»: local density | `density_hasSymbol`, `cplx_realDens`, `tensor_pole_density` | derived (Plancherel) |
| Cor. «Scale-free primitive Hessian»: degree two | `tensor_pole_analytic`, `PrimitiveRealization.degree_two` | derived: null-boost invariance of the TT block, identity theorem, `minimal_spectral_closure_general`; `D ≥ 4` (two transverse directions) |

Readings entered once: `FlatRealization` (configurations contain the chart fields; isometries fix
`Ḡ` and act by pullback; relabelling flows act differentiably with derivative `ℒ_ζ Ḡ`; `Ḡ`
stationary; `R_reg` at second order), `ScaledRealization` (clause (f) on the response line;
`δ_λ` is a relabelling), `AnalyticRealization` (`R_resp`: analytic symbol germ), `PrimitiveRealization`
(the primitive TT block propagates: nonzero symbol with a nontrivial history; clause (f) read on the block:
its Cauchy data are generated data, i.e. histories of a realization at the first closed level
(Definition «Φ-closed», no supplied datum); `block_degree_one` is derived by counting histories).

## Long version of Paper I, results used by Paper II

| Paper I (long) | Statement | Module | Main theorems |
|---|---|---|---|
| Prop. 3.3 | Static reflexive return `DΦ = I_L` | `StaticReturn` | `static_return`, `static_return_congruent`, `static_return_linear` |
| Thm. 3.11 | Primitive faithful character of a derived circle | `PaperII/ActionLine` | `char_faithful_iff` |
| Cor. 5.14 | Local Lorentz and spatial frame groups | `Frames` | `spatial_metric_pos`, `stabilizer_preserves_spatial` |
| Lemma 5.24, Thm. 5.26 | One scale character; rank-one weight `π(L) = π(T) = π(M) = 1` | `PaperII/ScalingGluing`, `PaperII/DimensionCollapse` | `common_lorentz_factor_pos`, `no_amplitude_weight`, `action_degree`, `modal_weights`, `piQEG_ker`, `centre_dil`, `energy_degree`, `mass_degree`, `rank_one_collapse` |
| Prop. 5.27 | Reference-coordinate covariance | `PaperII/ScalingGluing` | `reference_covariance`, `degree_zero_invariant` |
| Prop. 6.2 | Conserved symplectic current (mode form) | `Frames` | `symplectic_current_conserved` |
| Prop. B.1 | One central action character | `PaperII/ScalingGluing` | `single_action_character` |

## Paper II

| Paper II | Statement | Module | Main theorems |
|---|---|---|---|
| §4 | Action line, descent and faithfulness, admissible rescalings | `PaperII/ActionLine`, `PaperII/AdmissibleRegular` | `descent_iff`, `faithful_iff`, `least_orbit`, `reparam_ratio`, `action_chart_covariance`, `admissible_generators` |
| §5, regular locus | `M_reg` is open and dense | `PaperII/AdmissibleRegular` | `le_rank_iff`, `rank_lsc`, `regular_locus_of_family` |
| §5, phase closure | Invariant quadratic forms of a curvature; `E·B` is a divergence | `PaperII/PhaseClosure`, `PaperII/PhaseDivergence` | `no_linear_invariant`, `quad_invariant`, `phase_quadratic_invariants`, `topological_divergence` |
| §5, Maxwell | Two radiative modes; Euler–Lagrange equations; conserved current; integer charge | `PaperII/PhaseClosure`, `PaperII/MaxwellEL`, `PaperII/Currents`, `PaperII/Charge` | `maxwell_null_iff`, `radiative_modes_two`, `maxwell_EL_iff`, `stationary_conserves`, `curv_gauge`, `current_conservation`, `integer_weight` |
| §6, `Λ = 0` | Unit-free records generate no cosmological coefficient | `PaperII/Cosmological` | `cosmological_zero_of_unitfree` |
| §6, Einstein seed | Quadratic Einstein–Hilbert = Fierz–Pauli; linear Ricci curvature | `PaperII/EinsteinSeed`, `PaperII/LinearRicci`, `PaperII/CurvatureResponse` | `einstein_quadratic_eq_fp`, `einstein_quadratic_gauge`, `linear_ricci_plane_wave`, `linear_curvature_response` |
| Prop. 6.10 | One Hilbert source, one coupling | `PaperII/Currents` | `universal_coupling` |
| Thm. 6.11 | Phase stress: trace, energy, metric variation, conservation | `PaperII/PhaseStress`, `PaperII/PhaseVariation`, `PaperII/Jacobi`, `PaperII/PhaseConservation` | `phase_stress_trace`, `phase_energy`, `phase_metric_variation`, `phase_stress_divergence`, `phase_stress_conservation` |
| §6, free fall | Geodesic motion of a conserved tube | `PaperII/Geodesic`, `PaperII/TubeMoments` | `geodesic_of_moments`, `monopole_law`, `dipole_law`, `geodesic_free_fall` |
| §7 | Heisenberg extension; one action unit | `PaperII/Heisenberg` | `heis_assoc`, `heis_central_iff`, `hbar_unique` |
| §8 | Scalar channel: common cone, stability, Klein–Gordon, Schrödinger limit | `PaperII/ScalarConditions`, `PaperII/ScalarChannel` | `scalar_principal_tensor`, `scalar_stable_of_return`, `common_cone`, `kg_dispersion`, `schrodinger_identity`, `schrodinger_bound` |
| §9 | Riesz storage law and exact quartic closure | `PaperII/Quartic` | `unmarked_section`, `min_storage`, `storage_law`, `exact_quartic_closure` |

The global principal `U(1)` bundle is formalized in `Unification/PhaseBundleGlobal`; the Noether
identities in integral form and Lovelock's theorem at linear order are formalized in
`QEG/Foundations` (table below). Cited: the field-level Lee–Wald construction.

## Gravity and electromagnetism as the strain and the phase twist of one carrier

Numbering of `QEG_GravityElectromagnetism_v2`. Module paths are under `QEG/Unification/`.

| Manuscript | Statement | Lean file | Main theorems |
|---|---|---|---|
| Thm. 4.3 | Two independent readings: weights two and one derived from the action of the rotation on `Sym²₀(ℝ²)` and on `ℋ_ph(k₀)`, no equivariant map, `ℋ_rad = ℋ_TT ⊕ ℋ_ph` of dimension `2 + 2` | `RadiativeContent`, `Independence`, `PaperII/PhaseClosure` | `strain_weight_two`, `vector_weight_one`, `phase_weight_one`, `no_equivariant_strain_vector`, `no_equivariant_TT_ph`, `finrank_sym0`, `finrank_Hph`, `radiative_content_dim`, `radiative_blocks_compl`, `no_equivariant_two_one`, `radiative_modes_two`; joint operator (`JointRadiative`): `ttEquiv`, `ttEquiv₂`, `ker_FPop`, `ker_Mop`, `joint_kernel`, `radiative_joint` |
| Lemma 4.1 (i) | The quarter-turn depends only on the future null ray; the circles of all rays are identified by the same angle, independently of the rotation; on the rays of the carrier: Rodrigues rotations, `SO(3)`, the weight-two meaning of the angle | `PhaseDescent`, `RayCircle` | `dirOf_smul`, `rod_add`, `rod_equivariant`, `SO_cross`, `circleOp_add`, `circle_identified`, `circle_identified_indep`, `one_circle_rays`, `circleOp_weight`,  `screenData_smul`, `quarterTurn_ray`, `quarterTurn_equivariant`, `little_group_commutes`, `circle_identification`, `circle_identification_indep`, `one_circle`, `circ_add` |
| Lemma 4.1 (ii) | No frame of the character line is physical | `PhaseDescent`, `PhaseBundle` | `no_physical_origin`, `no_recorded_origin` |
| Lemma 4.1 (iii) | Regional frames give the cocycle; the principal `U(1)` bundle is glued from it; the frame dependence is derived as a character from the naturality of the construction, hence trivial, `c₁ = 0` | `PhaseDescent`, `PhaseBundleGlobal`, `LorentzCharacter` | `frameChar`, `phase_frame_natural`, `phase_bundle_trivial_natural`, `displacement_const`, `hnat_of_labelFree`, `labelFree_iff_equivariant`, `phase_bundle_trivial_generated`, `RegionalFrames.cocycle`, `RegionalFrames.fibreEquiv`, `PhaseCocycle.fiberBundle`, `PhaseCocycle.trivialization`, `frameCharacter`, `phase_bundle_trivial`, `phase_bundle_U1` |
| Prop. 4.2 | Every connection is admissible off shell (admissibility physical at a stage realizing the changes of phase frame); curvatures exact and closed; constant-curvature connections stationary | `PhaseAdmissible` | `every_connection_admissible_physical`, `exists_phase_change`, `every_connection_admissible`, `admissible_curvatures`, `closed_form_curvature`, `constant_curvature_stationary`, `aEx_curv_ne`, `aEx_stationary` |
| §4.2 | Gauge invariance of the curvature; integer charge | `PaperII/Currents`, `PaperII/Charge` | `curv_gauge`, `integer_weight` |
| Sect. 5.1 | Grading by derivatives, factor property, monomials of grade at most two | `DerivativeGrading` | `Mon.grade`, `grade_le_two`, `grades_high`, `closedStage_trivial`, `factor_property`, `derivClosure`, `primitive_vanishes_above`, `primitive_grade_two`, `closed_response_primitive` |
| Sect. 5.1 | Intrinsic closed grades (`GradeAdm`, `gradeAdm_two`, `gradeAdm_ge_two`, `derivClosureFrame`; exclusion above two by `ClosureGrading.primitive_le`), first closed grade (`FirstAdmissible`, `firstAdmissible_two`, `firstAdmissible_unique`); invariance under the proper orthochronous Lorentz automorphisms (`LorentzStageInv`); selection of the joint action (`primitive_einstein_maxwell`, `maxwell_response_primitive`); grades zero to two: no cosmological term, no Lorentz invariant linear in `f` or `∇f`, linear curvature invariants `∝ R` with Weyl's theorem (`WeylFFT4`, `frame_linear_curvature`), quadratic invariants of `f` (`lorentz_phase_quadratic`, `phaseInv`) | `DerivativeGrading`, `Principle/UnificationChains`, `PaperII/PhaseClosure`, `PaperII/Cosmological` | `no_linear_invariant_rank3`, `frame_no_linear_invariant_rank3`, `eps_contr_zero`, `linear_curvature_invariant`, `phase_quadratic_invariants`, `topological_divergence`, `cosmological_zero_of_unitfree`, `einstein_maxwell_selected` |
| Thm. 5.1 | Second variation of the Einstein–Hilbert density | `PaperII/EinsteinSeed` | `einstein_quadratic_eq_fp` |
| Thm. 5.1 | One modulus for every block, inverse response and Schur complement; invariant phase coefficient | `CommonModulus` | `pullback_modulus`, `block_modulus_unique`, `inverse_modulus`, `schur_modulus`, `alpha_invariant` |
| Thm. 5.1 | Vanishing mixed metric–phase Hessian of `S₀(G) + S₂(G, a)` | `MixedHessian` | `mixed_hessian_zero`, `mixed_hessian_zero'`, `mixed_hessian_zero_phase`, `quadratic_homogeneous_two` |
| Thm. 5.1 | Field equations of any first-order quadratic action | `QuadraticField` | `quadratic_first_variation`, `quadratic_field_iff` |
| Thm. 5.1 | Maxwell's equations from the action at field level | `MaxwellField`, `PaperII/MaxwellEL` | `maxwell_first_variation`, `maxwell_field_iff`, `maxwell_EL_iff` |
| Thm. 5.1 | Linearized Einstein equations from the Fierz–Pauli action at field level | `FPIdentity`, `LinearizedEinstein` | `fp_density`, `fp_einstein_identity`, `fp_qEL`, `linearized_einstein_iff` |
| Thm. 6.1 (i) | One coupling `-κ_g/2c` for all sector sources | `SectorSource`, `PaperII/Currents` | `one_source`, `universal_coupling` |
| Thm. 6.1 (ii) | Phase stress: trace, energy, Hilbert source (pointwise and at field level), conservation | `PaperII/PhaseStress`, `PaperII/PhaseVariation`, `PhaseStressField`, `PaperII/PhaseConservation` | `phase_stress_trace`, `phase_energy`, `phase_metric_variation`, `phase_field_variation`, `phase_stress_divergence`, `phase_stress_conservation` |
| Thm. 6.1 (iii) | Conserved charge current | `PaperII/Currents` | `current_conservation` |
| Thm. 6.1 (iv) | One symplectic form (no mixed pairing by the weights), one action unit (restriction of the carrier representation) | `SectorSource`, `SymplecticSplit`, `PaperII/ScalingGluing`, `PaperII/Heisenberg` | `mixed_pairing_zero`, `radiative_symplectic_split`, `restrictRep_mul`, `sector_central_character`, `sector_hbar`, `symplectic_split`, `restrict_nondegenerate`, `hbar_unique` |
| §7 | Isotropy of the unit directions and their fourth moment | `SphereMoment` | `integral_isometry`, `sphere_moment`, `comparison_sphere` |
| §7 | Shear and bulk moduli `1/15`, `1/9`; static reciprocity `G·K_e = 3/5` | `DirectionalComparison` | `comparison_eq`, `comparison_moduli`, `three_fifths`, `static_reciprocity` |

## Gravity and electromagnetism: points added after review

| Result | Lean theorems (module, relative to `QEG/`) |
|---|---|
| Master theorem (the main results stated together, each with its hypotheses) | `QEG.unification_master` (`UnificationMaster`) |
| One relative parameter between the two blocks: no mixed block, a unique ratio of the block coefficients | `invariant_two_parameters`, `cross_invariant_zero`, `block_invariant_scalar`, `one_relative_parameter` (`Unification/RelativeCoupling`) |
| Static readings: `K_e = κ C(S_ph)`, `𝒢 = (κ C(S_E))⁻¹`, `𝒢 K_e = 3/5` | `comparison_smul`, `stiffness_reading`, `stiffness_sphere`, `static_readings` (`Unification/StaticReadings`) |
| Lemma 4.1 (i): identification independent of the rotation | `Lorentz.conj_indep` (`Unification/LorentzCharacter`) |
| Lemma 4.1 (iii): no character of the Lorentz frames | `Lorentz.char_trivial_family`, `Lorentz.lorentz_char_trivial`, `Lorentz.lorentz_char_trivial_subgroup` (homomorphisms defined on the generated group) (`Unification/LorentzCharacter`) |
| Field equations with variable coefficients | `var_first_variation`, `var_field_iff` (`Unification/VariableQuadraticField`) |
| Maxwell on a general metric, from the action | `curved_density_eq`, `curved_maxwell_iff` (`Unification/CurvedMaxwell`) |
| Conservation of the current on a general metric | `double_divergence_antisymm`, `current_density_conserved` (`Unification/CurvedConservation`), `curved_maxwell_current` (`Unification/CurvedMaxwell`) |
| Jacobi's formula | `fderiv_detA` (`Unification/Jacobi`) |
| Christoffel symbols: symmetry, contraction, antisymmetric term | `christoffel_symm`, `christoffel_contract`, `christoffel_antisymm_zero` (`Unification/Christoffel`) |
| `√(-G) ∇_μ F^{μν} = ∂_μ(√(-G) F^{μν})` | `LorentzField.dd_det`, `LorentzField.dd_sqrtDet`, `LorentzField.covariant_divergence_antisymm` (`Unification/CovariantDivergence`) |
| Derivative of the inverse metric | `LorentzField.differentiable_invMet`, `LorentzField.dd_invMet` (`Unification/InverseMetric`) |
| Covariant conservation of the phase stress (Theorem 6.1 (ii)) | `stress_metric_part` (`Unification/StressMetricPart`), `bianchi`, `stress_divergence`, `stress_conserved` (`Unification/PhaseStressCurved`), `ThetaA_symm`, `raise_Td`, `christoffel_stress`, `stress_covariant_divergence` (`Unification/StressCovariant`) |
| Exclusion of curvature-squared terms (Section 5.2) | `GB.gauss_bonnet_symbol`, `GB.quartic_symbol_zero_iff`, `GB.curvature_squared_excluded` (`Unification/GaussBonnet`) |

The second challenge file, `ChallengeUnification2.lean`, contains eight of these statements;
`./scripts/verify-comparator.sh comparator_unification2.json` checks them with three kernels.

## Gravity and electromagnetism: closures of v2.03.0 (Annals submission, version 8)

| Manuscript | Result | Lean theorems (module, relative to `QEG/Unification/`) |
|---|---|---|
| Thm. 4.3 with Thm. 5.1 | The joint linearized operator is the second variation of the total action at the phase vacuum; its mixed blocks vanish because the phase action is homogeneous of degree two in the phase (derived, no longer a hypothesis); the phase block is the second variation of the Maxwell density on a plane wave; the radiative content is `sym0 × Hph`, of dimension `2 + 2` | `secondVar`, `IsHessian`, `totalAction`, `hessian_mixed_zero₁₂`, `hessian_mixed_zero₂₁`, `blk₁`, `blk₂`, `split_apply`, `ker_split`, `hessian_ker_split`, `ker_maxwell_form`, `maxL_secondVar`, `radiative_joint_hessian`, `radiative_joint_maxwell`, `prodQuotEquiv`, `joint_quotient` (`MixedBlocks`) |
| Thm. 5.1 | One relative parameter on the radiative content `ℋ_TT ⊕ ℋ_ph` itself (not only on `ℂ`) | `phEquiv`, `rotRad`, `sym0_rot`, `ph_rot`, `radiative_one_relative` (`RadiativeCoupling`) |
| Thm. 5.1 | The carrier form is `κ K̂` by the bare return (previous manuscript, Prop. 6.3, `QEG.Pole.one_normalization`); the tensor and phase blocks carry the same `κ` | `carrier_form_modulus`, `common_modulus_from_return` (`CommonModulus`) |
| Thm. 5.1 | Einstein's equations with the phase stress as source (linearized, with the universal coupling constant) | `phaseSource`, `Dph_eq_source`, `flatG`, `einstein_phase_source` (`FieldEquations`) |
| Thm. 6.1 (ii) | The Hilbert source is the phase stress `𝔗` whose covariant divergence is the Lorentz force density; on Maxwell's equations `c Z_ph ∇_μ 𝔗^μ_ν = c ħ 𝔧^ρ f_{νρ}`, `Z_ph = ħ/(4πα)`, also from the action | `TdM`, `Td_eq_TdM`, `hilbert_source_eq_stress`, `onshell_lorentz_force`, `action_lorentz_force` (`FieldEquations`) |
| §7 | The static readings do not depend on the representative unit shear or unit volume change | `comparison_unit_shear`, `comparison_unit_volume`, `Sph_unit_shear`, `SE_unit_volume`, `static_readings_intrinsic` (`StaticReadings`) |

Numbering of the gravity–electromagnetism manuscript as in its version 6 (Annals of Physics submission); the closures above follow version 8.

## Quantum gravity from one carrier

| Result | Lean theorems (module, relative to `QEG/`) |
|---|---|
| The tensor block carries the carrier's action unit; its quanta have `ħ ≠ 0`; no sector has an action unit of its own | `restrictWeyl`, `restrict_W`, `restrict_hbar_ne_zero`, `sector_hbar_eq` (`Gravity/QuantumTensor`) |
| `ℓ_QG = √(ħG/c³)` as the invariant ratio of action element to tensor stiffness | `qg_length_sq`, `qg_length_unit_invariant` (`Gravity/QuantumTensor`) |
| Unitary finite-resolution evolution | `finite_evolution_group`, `finite_evolution_unitary` (`Gravity/QuantumTensor`) |
| One phase space: conservation of the symplectic current of the graviton | `symplectic_divergence`, `symplectic_conserved`, `cfp_symm`, `fp_symplectic_conserved` (`Gravity/SymplecticCurrent`) |
| Tensor quanta and classical waves: Heisenberg equations of each mode, expectation values in every state | `heis_q`, `heis_p`, `expectation_classical` (`Gravity/CoherentModes`) |
| Gaussian blocking keeps the pole and the solutions | `blocking_det`, `blocking_pole_iff`, `blocking_kernel` (`Gravity/GaussianBlocking`) |
| Neumann series of the fast resolvent, quasilocality of generated terms, contraction factor | `resolvent_series`, `resolvent_bound`, `generated_term_bound`, `contraction_factor_lt_one` (`Gravity/CoefficientDetermination`) |
| Determination of the higher-derivative coefficients by the contracting block map | `irrelevant_determined` (`Gravity/CoefficientDetermination`) |
| Causal locality on a finite complex: commutators at graph distance `d` appear only at order `t^d` | `ad_iter_mem`, `ad_iter_comm`, `norm_ad_iter_le`, `tail_le`, `causal_locality`, `causal_locality_limit` (`Gravity/CausalLocality`) |
| Hermiticity of the finite Hamiltonian from the real symmetric Hessian | `real_symmetric_hermitian`, `real_evolution_unitary` (`Gravity/Derivations`) |
| Quantum dynamics as the classical symplectic flow on the Weyl labels, same `ħ` | `weylTransport`, `weyl_transport_W` (`Gravity/Derivations`) |
| Locality of `ad_H` from the form of the Hamiltonian | `local_of_sum` (`Gravity/Derivations`) |
| Uniform iteration of the block map: trace-mass growth, quartics, mixing, irrelevant floor | `mass_growth`, `schur_quarter`, `mass_growth_small_cell`, `quartic_drift`, `drift_in_range`, `mixing_below_half`, `irrelevant_iterate`, `geom_quarter_le`, `irrelevant_floor` (`Gravity/UniformIteration`) |
| Compact block of the cube: exact harmonic spectrum; quarter contraction; small-cell condition and scale range at the carrier point | `octahedron_spectrum`, `octahedron_basis`, `harmonic_frequencies`, `quarter_contraction`, `small_cell_margin`, `scale_range_margin` (`Gravity/CarrierPoint`) |
| Only the trace channel is rotation invariant; the cosmological term is the vacuum channel `Λ = 8πGρ_vac/c⁴` | `rotation_invariant_scalar`, `vacuum_channel` (`Gravity/Consequences`) |
| Fierz–Pauli symbol on the transverse traceless block is `k²`; the tensor pole is null; the tensor speed is `c` | `fp_symbol_tt`, `tensor_pole_null`, `tensor_speed` (`Gravity/Consequences`) |
| Restriction of the symplectic form along the tensor block | `restrict_bilinear` (`Gravity/Consequences`) |
| `G` read from the stiffness; `ℓ_QG² = ħ/(16πζ) = ħG/c³` as a theorem | `newtonOf`, `qgArea`, `stiffness_of_newton`, `qgArea_eq`, `qgArea_unit_invariant` (`Gravity/Consequences`) |
| Suppression of generated terms by the gap, `O((k/M_gap)²)` | `schur_suppression`, `gap_suppression` (`Gravity/Consequences`) |
| Shell factors of the block step: majorant `𝔍₁ = 7/512`, decay with the mass, exact massless value; source ratio `R₀ = 9`; engineering factor `≤ 1/4` | `shell_le_majorant`, `shell_trace_decay`, `shell_massless`, `source_ratio`, `engineering_factor` (`Gravity/ShellFactors`) |
| Second-order quartic beta of the block step (coefficients `18, 5/2; 3, 2, 7; 1/2, 26`), signs, one-step relative bound, factor-two window, drift constant `54R₀²U₀𝔍₁` | `beta_trace`, `beta_mixed`, `beta_shear`, `beta_signs`, `beta_relative`, `quartic_window`, `drift_constant` (`Gravity/QuarticBeta`) |
| Canonical block step: vacuum `×16`, mass `×4`, quartic `×1`; positive trace tadpole; one-step mass relation | `canonical_scaling`, `block_factors`, `canonical_commutator`, `fastVar_pos`, `tadpole_nonneg`, `trace_mass_step`, `trace_mass_relation` (`Gravity/CanonicalStep`) |
| Schur sandwich (`A ≥ A₀ > 0 ⇒ xᵀA⁻¹x ≤ xᵀA₀⁻¹x`); mixing bound `B_{N,n} ≤ √2 B_{N,0}` from the explicit `B_N`; contraction of the block map on the irrelevant coordinates | `inv_quadratic_antitone`, `schur_sandwich`, `shifted_ge`, `U2_window`, `BN_window`, `irrelevant_lipschitz`, `irrelevant_contracting`, `engineering_diag` (`Gravity/SchurSandwich`) |
| Higher-order quartic remainder `η ≤ 𝔎ε²/(1-ε)`, `ε` the single-insertion factor; window of `≥ 143` block steps with `(N+1)(δ+η) ≤ 1/2`, `(1+η)^{N+1} ≤ 11/10` at the carrier point | `feshbach_remainder`, `pow_le_of_mul_small`, `carrier_window`, `carrier_remainder`, `carrier_flow_hypotheses` (`Gravity/Remainder`) |
| Initial data of the carrier point from `ν = 1/(2πc⁶)`, `λ_QEG`, `a₀`: ranges of `ν`, `γ₄ = νλ`, `U₀ = 9γ₄`, `μ_{τ,0} = 3νa₀`, the fast moments of `D = 42`, the prefactor, `B₀ = B_N(0) ≤ 7·10⁻⁴⁶`; small-cell condition, scale range and flow window from the inputs | `nu_range`, `gamma_range`, `U_range`, `mu_range`, `fast_moments`, `prefactor_range`, `B0_range`, `carrier_from_inputs` (`Gravity/CarrierInputs`) |
| Pole conditions of the cell: closed form of the orbit `μ_{n+1} = 4(μ_n + g_n)`; uniqueness of the bounded shear orbit (`b₀`) and its formula, `-5γ₄ < μ_{S,n} < 0`; the trace limit and uniqueness of the trace cell value (`a₀`) | `orbit_closed_form`, `weighted_summable`, `bounded_orbit_unique`, `bounded_orbit_formula`, `shear_window`, `shear_window_carrier`, `trace_limit`, `trace_cell_unique` (`Gravity/PoleConditions`) |
| Self-consistent pole orbit `μ_{n+1} = 4(μ_n + γ₄ f(μ_n))`: existence and uniqueness of the bounded orbit as the fixed point of the tail contraction of constant `(4/3)γ₄L` on bounded sequences; carrier point | `tail`, `tail_bound`, `Φ`, `Φ_lipschitz`, `tail_succ`, `tail_fixed_flow`, `self_consistent_orbit`, `self_consistent_carrier` (`Gravity/SelfConsistent`) |
| Local quartic coupling `λ_QEG = ħ_ch ρ_vac/(2S_ret) = 1/(4π c⁵ S_pack² (1-7α²)²)`; packing depth `log(1+√5) ∈ [1.17435, 1.17437]`; `λ_QEG ∈ [2.3844, 2.3847]·10⁻⁴⁴`; the carrier point from `α` | `lambda_identity`, `phi_range`, `spack_range`, `lambda_range`, `carrier_from_alpha` (`Gravity/LambdaChain`) |
| Packing depth from the least exact cubature of the carrier Hessian: equality case of the tight-design bound (`|u_a·u_b|² = 1/5`), the transverse contour of a primitive axis (`r₀² = 6/5 - 2√5/5`, `r_c² = 16/5`, both attained, `r_c = (1+√5) r₀`), the Haar density `dr/r`, `S_pack = log(1+√5)`; the returned cube character `q₃ = 1 + α/(1+7α+12α²)` (coefficient `-7`, exact remainder) and the robust quartic window | `simplex_entries`, `shell_equiangular`, `gram4_det`, `det_equal4`, `contour_separations`, `contour_ratio`, `haar_density`, `packing_depth`, `caliper_of_squares`, `cube_character`, `cube_remainder`, `lambda_range_robust` (`Gravity/PackingDepth`) |
| Least cardinality of the primitive shell: equal-weighted Hessian exactness over `m` lines forces `m ≥ 6` (twelve incidences), via `0 ≤ Σ (δ - 1/m - (15/2m) G)² = m - 6` for the Gram matrix of the traceless projectors | `shell_card` (`Gravity/ShellCardinality`) |
| Fine-structure return of the homogeneous vacuum (Paper III): renewal series and closed return `α⁻¹ = z⁻¹ - 1 + 2z/(1+zq)`; finite-history load `4π²(1-e^{-z})`; storage seed `z = 1/(16π√(4πσ_C))`, `σ_C = 3/5`; `R(0) = 1`, `q(0) = 95/9`; `137.035998 ≤ α_ret⁻¹ ≤ 137.036`; the quartic coupling at `α_ret` | `renewal_sum`, `return_inverse`, `history_load`, `seed_residue`, `moment_normalization`, `alpha_window`, `lambda_from_return` (`Gravity/AlphaReturn`) |
| Structural data of the fine-structure return (Paper III): homogeneous order-zero profile `∫ρ² = Q²/V + ∫(ρ-Q/V)²`; the surface shell outside the storage domain (`≥ Q²/(4πR²ε)`); capacitance residue `σ_C = 3/5` by shell assembly; seed `z = N_g N_Δ N_C^{-1/2}`; canonical atlas `{0,1}³` with multiplicities `(3,3,1)` and the primitive spectrum `Σ P_{-,i} w_σ = |σ| w_σ`; source ray `(9,6,1)`; second-depth moment `δ₂ = 18 + 10/9`, `q = 1 + (86/9)R`; the bubble over the atlas equals `R(ε)`; the window from these data | `uniform_minimizer`, `shell_norm_bound`, `shell_assembly`, `seed_factorization`, `atlas_multiplicities`, `walsh_eigen`, `source_ray`, `second_depth_moment`, `atlas_sum`, `bubble_ratio`, `alpha_from_atlas` (`Gravity/AlphaStructure`) |
| Per-order Feshbach bound from one insertion: resolvent series `(h₀+v)⁻¹ = Σ(-gv)ᵏ g`; the coefficient of the Feshbach correction as the sum of the terms `L(b(-gv)ᵏgc)`; `|T_k| ≤ 𝔎‖b‖‖gc‖‖gv‖ᵏ`; the degree-≥3 terms bounded by `𝔎βγ εᵏ⁺²` and their sum by `𝔎βγ ε²/(1-ε)`; gap form `‖g‖‖v‖ ≤ w/Δ` | `resolvent_series`, `feshbach_series`, `feshbach_term_bound`, `feshbach_higher_order`, `insertion_bound` (`Gravity/FeshbachSeries`) |
| Transfer of the ultraviolet remainder (Paper V): one-insertion factor `ε₁ = 54R₀²U₀𝔍₁ ≤ 2.814·10⁻⁹³`; `η₃ ≤ 𝔎₀ε₁²/(1-ε₁) ≤ 7.92·10⁻¹⁸⁶` (`𝔎₀ ≤ 1`) and `≤ 10⁻¹²⁰` (`𝔎₀ ≤ 10³⁰`); shift of the Cayley generator `|R|/(2𝒥u²)`, `< 2.1·10⁻⁸⁹`; exact shift of the closed return; `|δα⁻¹| < 1.9·10⁻⁹³` | `insertion_value`, `eta3_carrier`, `moment_shift`, `moment_carrier`, `return_shift`, `alpha_remainder_carrier` (`Gravity/RemainderTransfer`) |
| Spectral Cayley return (Paper III): Cayley transfer `C(I+zΣ) = I-zΣ` of the rank-one generator `Σ = uu*`, `I+zΣ` injective; readout `⟨b,Cb⟩ = 1 - 2z/(1+qz)` with `u = b + w`, `w ⟂ b`, `q = 1 + ‖w‖²`; primitive value `(1-z)/(1+z)`; Gram moment `‖w‖² = 9J_τ/J_τ(0) + (5/4)(u_{τS}/u_{ττ})²J_S/J_τ(0)`, `q = 1 + (86/9)J/J(0)`; the window from the Cayley return | `cayley_transfer`, `cayley_readout`, `cayley_primitive`, `gram_moment`, `alpha_from_cayley` (`Gravity/CayleyReturn`) |
| One-insertion factor on the pair block (Paper V): the second-order chain `V(GV)` is the channel sum `S_{ab,cd}`; pair rows of the quartic insertion `≤ 16U`, entries `≤ 6U`; row sums of powers; chain terms `|V(-GV)^{k+1}(GV)| ≤ 6U(16U𝔍)^{k+2}`, their sum `≤ 6U(16U𝔍)²/(1-16U𝔍)`; `16U𝔍 ≤ 54R₀²U𝔍` | `sym_rowsum`, `lam_coeff`, `lam_rowsum`, `lam_entry`, `row_pow_bound`, `triple_bound`, `chain_second_order`, `ladder_terms`, `ladder_remainder`, `ladder_factor` (`Gravity/LadderChain`) |
| Full quartic insertion on the fast window (Paper V): truncated oscillator `‖y‖_∞ ≤ 2√L/√(2ω)`; product windows keep row sums; row sums submultiplicative and subadditive; `‖Σ Λ y y y y‖_∞ ≤ 6D⁴Ux⁴`; chain terms `≤ V ε^{k+2}` with `ε = V/Δ` and their sum; at the carrier point (`D = 42`, `x² ≤ 100`, `Δ ≥ 2`) `ε ≤ 4.7·10⁻⁸⁴` and the relative remainder `≤ 10⁻¹²⁰` for `𝔎 ≤ 10³⁰` | `rowsum_mul`, `rowsum_sum`, `rowsum_smul`, `osc_rowsum`, `kron_rowsum_left`, `kron_rowsum_right`, `quartic_rowsum`, `window_terms`, `window_remainder`, `window_carrier` (`Gravity/FastWindow`) |
| Selection principles from the principle of generation (Paper I) and the Riesz storage law (Paper II): equal weights of the shell lines from uniformity before any change; least cardinality and equiangularity for physical weights; vanishing odd moments (lines) from unmarked reversal; unit source direction as the normalized minimum-storage section with `w ⟂ b`, `D w = 0`; scale-free readout; spectral return with `q` the storage ratio `‖v‖²/‖B a‖²`; unmarked preparation `q = 1`, return `(1-z)/(1+z)` | `shell_weights_uniform`, `weighted_sum_uniform`, `shell_card_generated`, `shell_equiangular_generated`, `odd_moment_vanishes`, `norm_B_pos`, `source_unit`, `readout_scale_free`, `cayley_from_storage`, `primitive_return_from_storage` (`Gravity/SelectionChain`) |
| Third-order Feshbach remainder on the whole fast space (Paper V, with the positive quartic of Paper II): Cauchy–Schwarz for a positive operator; symmetric positive inverses; exact two-step resolvent identity `R = R₀ - R₀BR₀ + R₀BRBR₀`; `⟨Bu, R Bu⟩ ≤ ⟨u, Bu⟩`; remainder `0 ≤ ⟨v, R₀BRBR₀ v⟩ ≤ ⟨R₀v, B R₀v⟩ ≤ V_B‖v‖²/Δ²`; a diagonal propagator keeps and a quartic insertion raises by at most four the number of fast quanta; Schur test; at the carrier point `ε ≤ 1.6·10⁻⁸⁴`, remainder `≤ Vε² ≤ 8·10⁻²⁵²`, relative remainder `≤ 10⁻¹²⁰` for `𝔎 ≤ 10³⁰` | `psd_cauchy_schwarz`, `inverse_symm`, `inverse_nonneg`, `resolvent_identity`, `resolvent_two_step`, `schur_quotient_le`, `third_order_remainder`, `resolvent_norm`, `third_order_bound`, `diag_support`, `shift_support`, `schur_test`, `third_order_carrier` (`Gravity/PositiveRemainder`) |
| Uniform iteration (Theorem *Uniform iteration*) in the form of the paper: one-step relations with `β_n`, `C_g`; small-cell condition `10B₀ < 1`, `8C_gβ₀² < μ₀`; window; (i) quartics in `[λ₀/2, ϑλ₀]`, (ii) `B_n ≤ √2ϑB₀ ≤ 2B₀ < 1/5`, `β_n ≤ ϑβ₀`, (iii) `μ_n ≥ 3ⁿμ₀`, (iv) `‖r_n‖ ≤ 4^{-n}‖r₀‖ + (16/3)C_gβ₀²` for general `r₀` | `BN_window_theta`, `quartic_window_cond`, `uniform_iteration` (`Gravity/IterationPaper`) |
| Theorem *Determination* (both bounds) and Theorem *Canonical trajectory* | `determination`, `determination_sup`, `canonical_trajectory` (`Gravity/IterationPaper`) |
| The uniform iteration at the carrier point from the derived `γ₄ = gammaQEG`, with `C_g = 385`, `ϑ = 11/10`, `N ≤ 10⁸⁵`: small-cell condition and window derived; `B_n ≤ 2B₀ ≤ 1.4·10⁻⁴⁵`, `‖r_n‖ ≤ 4^{-n}‖r₀‖ + 6.1·10⁻¹⁸³` | `betaQEG`, `betaQEG_window`, `BzeroQEG`, `BzeroQEG_window`, `carrier_iteration`, `carrier_iteration_coeff` (one-step relations from the coefficient bound) (`Principle/GravityChains`) |
| Lemma S-dressed (arithmetic) and Lemma S-coeff: `α_n ≤ 5.4·10⁻⁴⁸`, `U₂ < 5·10⁴⁸`, `η_b < 10⁻¹⁹`, `β_n ≤ B_n`; chain products; every generated coefficient `≤ 385 β_n²` from the second-order operator bound, the Leibniz weights and the count of the terms of orders three to six | `alpha_carrier`, `U2_carrier`, `eta_carrier`, `beta_le_BN`, `chain_bound`, `generated_coeff_bound`, `generated_coeff_carrier` (`Gravity/CoeffLemma`); `coeff_second_order` (`Gravity/CoeffSecondOrder`); `order_count`, `interior_factor`, `ground_energy_bound`, `newton_drift` (`Gravity/CoeffSource`) |
| Eq. `lrfinite`: locality of the linear dynamics, `|σ(e^{tM}f, g)| ≤ ‖f‖‖g‖(|t|‖M‖)^d/d! e^{|t|‖M‖}` | `tail_partial_le`, `norm_pow_apply_le`, `linear_locality`, `support_vanishing`, `linear_locality_support` (`Gravity/LinearLocality`) |
| Theorem *Quantum evolution*: the Heisenberg derivative acts on the labels of the linear observables as the classical generator | `heis_linear`, `modesH`, `heisDs`, `modeH_comm`, `heis_linear_modes` (`Gravity/CoherentModes`) |
| Proposition *Generated operators are quasilocal*: symmetric Neumann series `[Q(H-z)Q]⁻¹ = 𝒢₀^{1/2} Σ(-X)ⁿ 𝒢₀^{1/2}` and the bound `‖𝒢₀‖ η_b^{n_f}` of a term with `n_f` excursions | `resolvent_series_symm`, `resolvent_series_bounded` (bounded data only, no truncation), `excursion_term_bound` (`Gravity/FeshbachSeries`) |
| Section S2.2: parity of the block map; the storage is invariant under the permutations of the cells; the Feshbach–Schur operator commutes with the inversion; the coefficient of the parity-odd invariant vanishes | `storage_perm_invariant`, `feshbach_commute`, `odd_coefficient_zero`, `parity_chain` (`Gravity/ParityChain`) |
| Third challenge file of the quantum-gravity paper: `ChallengeGravity2.lean` (Lemma S-dressed and S-coeff bounds, Theorems *Determination* and *Canonical trajectory*, `lrfinite`, parity, generator check, one action element); `./scripts/verify-comparator.sh comparator_gravity2.json` checks them with three kernels | `ChallengeGravity2`, `SolutionGravity2` |
| Square-integrable domain of the order-zero storage (Paper III, from the principle of generation): a quadratic storage of order zero is diagonal, and its self-storage coefficient, physical before the cells are distinguished, is constant, so the storage is `c Σ f_i²`; invariance under refinement of equal cells (the storage is `c ∫ρ²` on simple functions, with completion `L²`); storage profile `Σ wρ_i² = Q²/V + Σ w(ρ_i - Q/V)²`; uniqueness of the uniform minimizer | `ultralocal_storage`, `storage_refinement`, `storage_profile`, `uniform_profile_unique` (`Gravity/StorageDomain`) |
| Tensor-product atlas of the primitive incidences (Paper III, endpoint-algebra exhaustion, Dirichlet-to-Neumann endpoint form and primitive additivity): exchange-invariant endpoint form vanishing on constants is a multiple of the odd projector; the three endpoint exchanges reach every cell, so a closed block is the whole cube `{0,1}³`; Walsh characters factor over the directions and are orthogonal with norm `8` (tensor product); generator `Σᵢ κᵢ(I - Tᵢ)` with physical, hence equal, coefficients acts as `2κ|σ|` | `endpoint_form`, `flips_reach`, `closed_flips_univ`, `walsh_factor`, `chi_sum`, `walsh_orthogonal`, `atlas_generator` (`Gravity/AtlasDerivation`) |
| Contraction of the irrelevant flow and fourth-order remainder: resolvent difference; Lipschitz bound of the Schur source `B G C` with couplings entering affinely; step map `J + g` with Lipschitz constant `1/4 + L`; contraction of differences of two flows (step maps may depend on the step) and comparison with different sources; at the carrier point `L < 10⁻¹³`, `1/4 + L ≤ 1/2`; remainder after third order `0 ≤ ⟨w, (A+B)⁻¹w⟩ ≤ ‖w‖²/Δ`, `w = BA⁻¹v`, at most `Vε³ ≤ 3.03·10⁻⁸⁵(1.6·10⁻⁸⁵)³` | `resolvent_difference`, `schur_source_lipschitz`, `step_lipschitz`, `trajectory_contraction`, `trajectory_comparison`, `source_lipschitz_carrier`, `fourth_order_remainder`, `fourth_order_carrier` (`Gravity/FlowContraction`) |
| Locality and origin-freedom in the selection chain: additivity over disjoint supports gives a diagonal storage, hence `c Σ f_i²`; invariance under a common shift gives zero row sums of the endpoint form, hence the odd projector; free action of the endpoint exchanges; antipodal pairs of equal weight under unmarked reversal | `additive_diagonal`, `ultralocal_additive`, `endpoint_shift`, `endpoint_from_shift`, `flips_free`, `antipodal_weight` (`Gravity/SelectionLocality`) |
| Flow window and fine-structure return from the complete fourth-order remainder (no restriction to the pair channel): insertion coefficient `6D⁴x⁴ ≤ 6.05·10⁹`; relative remainder `𝔎(V/U)(V/Δ)³ ≤ 10⁻¹²⁰` for `𝔎 ≤ 10³⁰`, hence the window of `master_flow_v3` over `143` steps; moment shift `|R|/(2𝒥U²) < 2.6·10⁻¹⁴⁹` for `|R| ≤ 𝔎₀V⁴/Δ³`, `𝔎₀ ≤ 1`; return shift `< 2.4·10⁻¹⁵³` | `coeff_bound`, `positive_flow_eta`, `carrier_flow_positive`, `positive_moment_carrier`, `positive_alpha_carrier` (`Gravity/ReturnPositivity`) |
| Quadratic suppression on the physical window: `(1 + x)ⁿ ≤ 1 + 2nx` for `2nx ≤ 1`; `(1/4 + L)ⁿ ≤ (1 + 1.2·10⁻¹⁰)·4⁻ⁿ` for `L ≤ 10⁻¹³` and `n ≤ 143` | `pow_le_linear`, `window_quadratic` (`Gravity/WindowSuppression`) |
| Signed remainder after second order `0 ≤ ⟨v,(A⁻¹-(A+B)⁻¹)v⟩ ≤ ⟨A⁻¹v, B A⁻¹v⟩`, relative size `≤ 1.6·10⁻¹³⁰` and the 143-step window; closed return moved by `< 1.6·10⁻⁶⁸`; extraction of the covariant coefficients (`𝔎 L ≤ 10⁻¹³`); spatial inversion of the cell and its preservation by the Feshbach step; canonical trajectory and source mismatch `< 10⁻⁵⁹` | `CanonicalBridge`: `second_order_remainder`, `second_order_carrier`, `carrier_flow_second`, `second_order_moment`, `second_order_alpha`, `extraction_lipschitz`, `extraction_carrier`, `octahedral_inversion`, `inversion_involution`, `inverse_commute`, `schur_commute`, `mismatch_carrier`, `geometric_half`, `trajectory_step` |
| Direct stability of the canonical trajectory: `‖r_n - r'_n‖ ≤ 4⁻ⁿ‖r_0 - r'_0‖ + (4/3)·2γ` for sources of norm at most `γ`, residual `(32/3) C B₀² < 5.3·10⁻⁶⁰` at the carrier point; the canonical trajectory starts at zero and stays below `(4/3)γ < 2.7·10⁻⁶⁰`; the block projector carries a symmetry of the Hamiltonian to the fast block and the vertices | `DirectStability`: `geometric_quarter`, `direct_comparison`, `direct_carrier`, `canonical_size`, `canonical_carrier`, `block_commute` |
| Coefficient-level sources with the dressed fast vacuum: mixing `β₀ = 𝒦_q γ Y₃/√8 ≤ 1.72·10⁻⁹³`; second-order contribution `6·4^j/Δ^{2j+1} ≤ 384.0001` for `j ≤ 3`, `Δ ≥ 1 − 10⁻²⁰`, so `C_g = 385`; canonical coefficients below `6.1·10⁻¹⁸³`, residual below `1.3·10⁻¹⁸²`, `8 C_g β₀² < 6.5·10⁻⁵²`; relative changes of the quartics `δ < 5.3·10⁻⁸⁸`, `χ < 1.4·10⁻¹¹⁶` and the scale window for `N ≤ 10⁸⁵`; two-sided quartic relation and `β_n ≤ ϑ β₀` | `CoeffSource`: `beta0_range`, `coeff_constant`, `canonical_coeff_carrier`, `drift_window`, `quartic_two_sided`, `beta_window` |
| Master theorems: flow sector through the scale range (v3: no domination hypothesis on the quartic remainder, vector form of the irrelevant step), kinematic sector, carrier point | `master_flow_v2`, `master_flow_v3`, `schur_quarter_zeta`, `BN_window_zeta`, `master_kinematic`, `master_carrier_point` (`Gravity/Master`) |

The challenge file `ChallengeGravity.lean` contains two hundred and thirty-one of these statements;
`./scripts/verify-comparator.sh comparator_gravity.json` checks them with three kernels.
The Lieb–Robinson bound for the quadratic dynamics, uniform in the size of the complex, the
slice independence of the symplectic form and the Hadamard expansion identifying the commutator
series with the conjugation `e^{itH} x e^{-itH}` are formalized in `QEG/Foundations` (table below).
Computed in the fixed-connectivity analysis and entering through bounds with wide margins: the
input values `B₀,₀`, `μ_τ,₀`, `U₀` at the carrier point, and the anharmonic first excitation of
the compact block of the cube. Remaining inputs of `master_flow_v3`, each tagged in the
statement: the one-insertion bound `‖g‖‖v‖ ≤ ε` of the quartic insertion on the fast block,
bounded on the two-quantum (pair) block of the fast sector by `‖GV‖_∞ ≤ 16U𝔍 ≤ ε₁ = 54R₀²U₀𝔍₁`
(`ladder_terms`, `ladder_factor`) and on the full fast window, with all its quanta components,
by `ε = 6D⁴Ux⁴/Δ ≤ 4.7·10⁻⁸⁴` for windows of mode row sums `x² ≤ 100` (`window_terms`,
`window_carrier`), and on the whole fast space, without truncation, by the positivity of the quartic: the remainder after third order is `≤ Vε²` (`third_order_remainder`, `third_order_carrier`) (the
per-order bound of the whole Feshbach
expansion follows from it by `feshbach_higher_order`, then `feshbach_remainder` gives `η` and
`carrier_flow_hypotheses` the window); the extraction norms `𝔎 = ‖L‖` and `C` of the coefficient
functionals of the finite retained window, of which `carrier_from_alpha` admits any value
`𝔎 ≤ 10³⁰`; and, at
the carrier point, the fine-structure invariant `α`, now evaluated in `alpha_window` from the
closed return of Paper III (`137.035998 ≤ α_ret⁻¹ ≤ 137.036`), from which `lambda_identity` gives
`λ_QEG` and `carrier_from_alpha` the initial data `γ₄`, `U₀`, `μ_{τ,0}`, `B₀`; the cell values
`a₀`, `b₀` are fixed by the pole conditions and the self-consistent orbit. The structural data
of the return are derived in `Gravity/AlphaStructure` (`σ_C = 3/5`, the atlas `(3, 3, 1)`, the
ray `(9, 6, 1)` and the moment `86/9`), and `alpha_from_atlas` evaluates the window from them.
The second Feshbach coefficients `18` and `5/2` are those of `beta_trace`; the
spectral return `r = 1 - 2z/(1 + qz)` is the Cayley transfer of the enlarged rank-one generator
(`cayley_readout`, `alpha_from_cayley`). The packing depth
`S_pack = log(1+√5)` is derived in `Gravity/PackingDepth` from the Hessian exactness of an
equal-weighted antipodal shell, its least cardinality (`shell_card`, six lines) and the
dilation invariance of the scale density; `lambda_range_robust` shows that the quartic window does not
depend on the order at which the returned factor `1 - 7α²` is truncated.

## Cited foundations, formalized

Module paths are under `QEG/Foundations/`. The challenge file `ChallengeFoundations.lean` contains
nine of these statements; `./scripts/verify-comparator.sh comparator_foundations.json` checks them
with three kernels.

| Result | Statement | Lean file | Main theorems |
|---|---|---|---|
| Hadamard expansion | `exp(tA) X exp(-tA) = Σ tⁿ/n! adₐⁿ X` in a complete normed algebra over `ℝ` or `ℂ` | `Hadamard` | `conj_exp_eq_exp_ad`, `hadamard`, `hadamard_param` |
| Lorentz group | Pure boost preserves the pairing, has determinant one; boost–rotation decomposition; generation of the proper orthochronous group by coordinate rotations and boosts (`ch > 0`) | `LorentzDecomposition`, `LorentzGenerators`, `LorentzGeneration` | `boost_preserves`, `boost_det`, `lorentz_decomposition_proper`, `rot_det`, `bst_det`, `givens`, `lorentz_generation` |
| Lovelock, linear order | The covariant ansatz is divergence free and gauge invariant iff it is a multiple of the linearized Einstein tensor | `LovelockLinear` | `lovelock_linear` |
| Noether, integral form | Divergence-free current vanishing on the spatial faces: equal flux through initial and final slices (slice independence of the symplectic form) | `ConservedCharge` | `conserved_charge` |
| Liouville/Weyl | Harmonic `C²` function on `ℝ³` tending to zero at infinity vanishes; uniqueness of the static solution | `Liouville` | `second_deriv_nonpos_of_localMax`, `nonpos_of_harmonic_decay`, `harmonic_decay_eq_zero`, `static_unique` |
| Lieb–Robinson | Locality of powers; `|exp(tA)ₓᵧ| ≤ (|t|M)^d/d! · e^{|t|M}`, uniform in the size | `LiebRobinson` | `pow_far`, `rowsum_pow`, `tail_bound`, `lieb_robinson`, `lieb_robinson_exp` |
| Kay | Uniqueness of positive square roots; uniqueness of the positive-frequency complex structure on a finite family of modes; on a mode it is `J_freq` | `KayUniqueness` | `sq_root_unique`, `kay_unique`, `mode_unique` |

## Paper III

All 149 numbered statements of Paper III (`III_v20261127b_citas`, with the Born-rule revision of
17/12/2026) are formalized. Module paths are relative to `QEG/`.

| Statement | Title | Modules | Theorems |
|---|---|---|---|
| Prop 3.3 | Constitutive necessity inherited from primitive congruence | `PaperIII/DegreeLedger` | `no_sectoral_factor` |
| Prop 3.5 | Coordinate invariance of normalized residues | `PaperIII/ActionResponse` | `residue_invariant`, `residue_chain_invariant`, `adjoint_convention_trivial` |
| Thm 4.1 | Degree ledger | `PaperIII/DegreeLedger` | `degree_ledger` |
| Thm 4.2 | Laboratory-dimension quotient behind the rank-one grading | `PaperII/DimensionCollapse`, `PaperII/DimensionCollapse` | `piQEG_basis`, `piQEG_ker` |
| Thm 4.4 | Intrinsic/SI separation and typed-section covariance | `PaperIII/DegreeLedger` | `chart_rescaling`, `degree_zero_invariant` |
| Prop 4.5 | Joint descent of state-dependent data | `PaperIII/DegreeLedger` | `no_sectoral_factor` |
| Prop 4.6 | Universal torsional carrier response | `PaperIII/ActionResponse` | `symmetric_commutant_scalar`, `const_of_transitive` |
| Lemma 4.7 | Primitive integral-character source is fixed by winding | `PaperIII/ActionResponse` | `circulation`, `circulation_fixes_source` |
| Prop 4.8 | Carrier-distinguished primitive response circle | `PaperIII/ActionResponse` | `response_radius` |
| Thm 4.10 | Hessian--canonical bridge and primitive action period | `PaperIII/ActionResponse` | `canonical_action`, `action_ge_area`, `action_eq_area_iff`, `hbar_eq_area` |
| Cor 4.11 | Primitive action character and metrological covariance | `PaperIII/ActionResponse` | `action_ratio_covariant` |
| Prop 5.1 | Completeness of the resolved Weyl event algebra | `PaperIII/WeylCompleteness`, `PaperIII/RecordsBorn` | `selfAdjoint_scalar`, `commutant_eq_scalars`, `bicommutant_eq_univ`, `spectral_plus_one` |
| Prop 5.2 | Prepared-ray stabilizer of the resolved event algebra | `PaperIII/RecordsBorn` | `conj_hom`, `conj_orthogonal`, `conj_selfAdjoint`, `conj_prepared`, `pair_unitary`, `phase_align`, `stabilizer_transitive` |
| Lemma 5.3 | A resolved record is determined by its projector | `PaperIII/RecordsBorn` | `record_frame_independent`, `spectral_plus_one` |
| Lemma 5.4 | Prepared-record quotient and its scalar consequences | `PaperIII/RecordsBorn` | `rankOne_absorb`, `prepared_record_laws` |
| Thm 5.5 | Unique positive scalarization: the Born rule | `PaperIII/BornIsotropy` | `born_from_isotropy` |
| Cor 5.6 | Density-operator representation of prepared mixtures | `PaperIII/BornIsotropy` | `trace_mul_rankOne`, `prepared_mixture` |
| Cor 5.7 | Local irreversibility of an exported record | `PaperIII/RecordsBorn` | `exported_record`, `local_commutes` |
| Lemma 6.1 | Ordered-index Maxwell coefficient and Euler--Lagrange operator | `PaperIII/ResidueChain` | `ordered_index_coefficient`, `action_variation`, `stationary_iff` |
| Cor 6.2 | Location of the carrier-to-phase factor | `PaperIII/ResidueChain` | `stationary_iff` |
| Thm 6.3 | Closed-cell boundary-pair Hilbert structure | `PaperIII/ResidueChain` | `cross_term_vanishes` |
| Lemma 6.4 | Exact gluing induces the Haar conditional expectation | `PaperIII/GluingMap`, `PaperIII/PartialCompletions` | `gluingMap`, `gluingMap_invariant`, `gluingMap_fix`, `gluingMap_idem`, `gluingMap_quarter`, `tracePairing_injective`, `tracePairing_surjective`, `gluing_unique`, `gluing_positive`, `gluing_bimodular` |
| Cor 6.5 | Complex-line and phase-generator projectors | `PaperIII/ResidueChain` | `complex_line_projector`, `gluing_complex_line` |
| Thm 6.6 | Carrier-to-phase quarter response; identity $\mathsf G_{1/4}$ | `PaperIII/PhaseCell` | `carrier_quarter` |
| Lemma 6.7 | Coherent-frame contraction of the compact phase cell | `PaperIII/PhaseCell`, `PaperIII/FubiniStudy` | `frame_contraction`, `fubiniStudy`, `fubiniStudy_mass`, `fubiniStudy_sphere`, `fubiniStudy_unitary`, `fubiniStudy_frame` |
| Prop 6.9 | Unit-flux residue |  | `fundamental_solution`, `static_potential_solves` |
| Prop 6.10 | One-boundary character of the primitive localized storage channel | `PaperIII/ResidueChain` | `no_scale_free_weight` |
| Lemma 6.11 | Isotropy fixes the primitive storage domain | `PaperIII/ReturnBlock` | `rotation_transitive`, `storage_domain_ball` |
| Lemma 6.12 | Classification of the unmarked order-zero storage functional | `Gravity/StorageDomain` | `ultralocal_storage`, `storage_refinement` |
| Lemma 6.13 | Unique homogeneous order-zero storage profile | `Gravity/AlphaStructure`, `Gravity/StorageDomain` | `uniform_minimizer`, `uniform_profile_unique` |
| Cor 6.14 | Bulk domain of the primitive storage residue | `Gravity/AlphaStructure` | `shell_norm_bound` |
| Prop 6.15 | Spherical capacitance residue | `Gravity/AlphaStructure` | `shell_assembly` |
| Thm 6.16 | Complete residue factorization of the primitive one-pass phase response | `Gravity/AlphaStructure` | `seed_factorization` |
| Thm 6.17 | Derived conservative and amplitude-level invariants | `PaperIII/ResidueChain` | `conservative_capacity`, `amplitude_square` |
| Thm 6.18 | Primitive intrinsic charge-lattice generator | `PaperIII/ResidueChain` | `faithful_character_iff` |
| Cor 6.19 | Normalization invariance of the fine-structure seed | `PaperIII/ActionResponse` | `residue_chain_invariant` |
| Thm 6.20 | Primitive transverse phase-response coefficient | `Gravity/AlphaStructure`, `Gravity/AlphaReturn` | `seed_factorization`, `seed_residue` |
| Cor 6.21 | Primitive return clock | `PaperIII/ResidueChain` | `return_clock` |
| Thm 6.23 | Operator first-return identity and scalar renewal | `Gravity/AlphaReturn` | `renewal_sum`, `return_inverse` |
| Lemma 6.24 | Gram-normalized rank-one spectral residue | `PaperIII/ResidueChain` | `gram_normalized_isometry` |
| Lemma 6.25 | The Schur excursion is the one-pass chain | `PaperIII/ResidueChain` | `schur_excursion`, `schur_excursion_nonneg` |
| Prop 6.26 | Primitive Cayley transfer forced by the carrier boundary pair | `Gravity/CayleyReturn` | `cayley_transfer`, `cayley_readout` |
| Thm 6.27 | Uniqueness of the primitive passive reciprocal return | `PaperIII/ResidueChain` | `cayley_return_properties` |
| Thm 6.29 | Cayley--Feshbach closure of the primitive return | `Gravity/CayleyReturn` | `alpha_from_cayley` |
| Cor 6.30 | Primitive fine-structure return | `Gravity/AlphaReturn` | `alpha_window` |
| Prop 6.32 | Primitive residue identities | `PaperIII/ResidueChain` | `residue_identities` |
| Thm 7.1 | Trace channel from the natural carrier volume | `PaperIII/TraceShear` | `det_one_add_smul_deriv`, `jacobi_log_det` |
| Lemma 7.2 | Frame record of the homogeneous trace | `PaperIII/TraceShear` | `trace_line_weight`, `trace_contact` |
| Cor 7.3 | Typing of the thermal record | `PaperIII/TraceShear` | `dewitt_trace` |
| Lemma 7.4 | Hessian trace source--record contact | `PaperIII/TraceShear` | `trace_contact` |
| Thm 7.5 | Trace--shear source record | `PaperIII/TraceShear` | `trace_shear_split`, `trace_shear_norm`, `source_family_norm`, `coupling_slot` |
| Cor 7.6 | Spatial dimension of the closed return | `PaperIII/TraceShear` | `return_dimension` |
| Prop 7.7 | Generated trace--shear Riesz storage and the $(9,6,1)$ ray | `Gravity/AlphaStructure` | `source_ray`, `second_depth_moment` |
| Lemma 7.10 | One primitive relation per direction | `PaperIII/TraceShear` | `series_elimination`, `chain_elimination`, `parallel_relations` |
| Thm 7.12 | Exact two-endpoint Schur reduction and endpoint algebra | `Gravity/AtlasDerivation` | `endpoint_form` |
| Thm 7.13 | Primitive additivity of the Haar-compressed incidence Hessian | `Gravity/AtlasDerivation` | `atlas_generator` |
| Thm 7.14 | Exact normalization of the first-Haar insertion | `Gravity/AlphaStructure` | `walsh_eigen` |
| Lemma 7.15 | Cubic orbit classification | `PaperIII/TraceShear` | `orbit_eigenvalues` |
| Thm 7.16 | Generation of the primitive homogeneous extension | `PaperII/Quartic`, `PaperIII/RecordsBorn`, `PaperII/Quartic` | `min_storage`, `unmarked_section`, `same_datum_forces_id`, `exact_quartic_closure`, `homogeneous_coefficient` |
| Thm 7.17 | Canonical homogeneous scale-free finite representative of the derived primitive extension | `PaperIII/ReturnBlock` | `incidence_multiplicities`, `orbit_eigenvalues` |
| Thm 7.18 | Canonical three-direction incidence atlas | `Gravity/AlphaStructure`, `Gravity/AtlasDerivation` | `atlas_multiplicities`, `flips_reach`, `walsh_orthogonal` |
| Thm 7.19 | Restriction of the unreduced carrier to the alpha fast block | `PaperIII/ReturnBlock` | `diagonal_commutes_projector` |
| Thm 7.20 | Fine-structure operator closure of the canonical homogeneous vacuum | `Gravity/AlphaStructure` | `bubble_ratio`, `alpha_from_atlas` |
| Thm 7.22 | Dressed electromagnetic identification of the scalar return | `PaperIII/ReturnBlock` | `schur_phase_elimination` |
| Cor 7.23 | Dressed damping character of the scalar return | `PaperIII/RecordsBorn` | `dressed_damping` |
| Thm 7.24 | Rigidity of the scalar-return data | `PaperIII/ReturnBlock` | `incidence_multiplicities`, `trace_shear_split` |
| Prop 7.25 | Discrete data of the return | `Gravity/AlphaReturn`, `Gravity/AlphaStructure` | `moment_normalization`, `second_depth_moment` |
| Thm 7.26 | Unitary universality of the canonical homogeneous return | `PaperIII/ReturnBlock` | `resolvent_trace_unitary` |
| Prop 8.1 | Order-zero Maxwell impedance identities | `PaperIII/CubeCochain` | `maxwell_impedance` |
| Thm 8.3 | Directional dual response of the returned scalar character | `PaperIII/DualResponse` | `directional_dual_response`, `isotropic_compliance` |
| Lemma 8.4 | Natural-volume factorization of the spatial compliance | `PaperIII/CubeCochain` | `volume_pullback`, `bulk_compliance` |
| Thm 8.5 | Unique volumetric torsional exponent | `PaperIII/CubeCochain` | `volumetric_exponent` |
| Lemma 8.6 | Primitive angular period of the torsional character | `PaperIII/CubeCochain` | `angular_period` |
| Thm 8.7 | Azimuthal torsional normalization | `PaperIII/ClosureAssembly` | `quarter_orbit_jacobi`, `torsional_normalization` |
| Prop 8.9 | Torsional potential and Maxwell magnetic energy | `PaperIII/GravityExchange` | `torsional_dual_charts` |
| Thm 8.11 | Derived electromagnetic master representation | `PaperIII/RecordsBorn` | `schur_scaling`, `completed_core_ratios`, `torsional_normalization` |
| Thm 8.12 | Exact electromagnetic rank-two pullback and storage coordinate | `PaperIII/CubeCochain` | `pullback_identities` |
| Lemma 8.13 | Polarity of the static Schur responses | `PaperIII/DualResponse` | `diagonal_resolvent_trace`, `torsional_modulus_factor` |
| Lemma 8.14 | Directed labels of the source and returned contractions | `PaperIII/DualResponse` | `directed_labels`, `transverse_cayley_product` |
| Lemma 8.16 | Torsional coupling vector | `PaperIII/DualResponse` | `torsional_modulus_factor` |
| Lemma 8.17 | Trace-complete transverse coupling norm | `PaperIII/CubeCochain` | `transverse_projector` |
| Prop 8.18 | Exact cube spectra and source census | `PaperIII/CubeSpectra`, `PaperIII/CubeCochain` | `cochain_complex`, `vertex_spectrum`, `face_spectrum`, `coexact_spectrum`, `electric_generator`, `rank_d0`, `rank_d1`, `cube_vertex_spectrum`, `walsh_orthogonal` |
| Thm 8.19 | Single elimination of the returned phase invariant | `PaperIII/GravityExchange` | `single_elimination`, `stationary_hessian_invariant` |
| Cor 8.20 | First-Haar Schur block of the cochain responses | `PaperIII/DualResponse` | `diagonal_resolvent_trace`, `direct_electric_factor`, `direct_magnetic_factor` |
| Thm 8.21 | Exact cube--cochain core closure on the primitive cube | `PaperIII/CubeCochain`, `PaperIII/DualResponse` | `core_closure`, `direct_electric_factor`, `direct_magnetic_factor`, `torsional_modulus_factor` |
| Cor 8.22 | Second-order coefficients of the cube--cochain core | `PaperIII/CubeCochain` | `core_expansions`, `impedance_square_expansion` |
| Thm 8.23 | Unitary and subdivision universality | `PaperIII/DualResponse`, `PaperIII/PartialCompletions` | `resolvent_trace_orthogonal`, `iso_dot`, `intertwiner_invariance` |
| Prop 8.25 | First-order constitutive slopes | `PaperIII/CubeCochain` | `first_order_slopes` |
| Prop 8.27 | Exact retained-core cubic identity | `PaperIII/CubeCochain` | `storage_core_identity` |
| Thm 8.28 | Second-order electromagnetic constitutive closure | `PaperIII/StoragePort`, `PaperIII/SecondDepth` | `completed_masters`, `Uf_isometry`, `Udip_isometry`, `Pdip_projector`, `endpoint_green`, `quadrupole_kernel`, `endpoint_unique`, `sandwich_mul`, `K_sandwich`, `AE_shells`, `shell_traces`, `covariance_inverse_sqrt`, `plaquette_variance`, `quartic_second_derivative`, `rotor_hessian_shift`, `rotor_coefficient`, `second_depth_census`, `quarter_defect`, `second_depth_bookkeeping` |
| Cor 8.29 | Passive response length | `PaperIII/CubeCochain` | `pullback_identities` |
| Cor 8.30 | Rank-one constitutive dependence of the Maxwell multiplet | `PaperIII/ClosureAssembly` | `rank_one_constitutive` |
| Cor 8.31 | Exact permeability--permittivity square law | `PaperIII/CubeCochain` | `pullback_identities` |
| Lemma 9.1 | Exact scalarization of the trace compliance | `PaperIII/ThermalTrace` | `schur_scalarization` |
| Thm 9.2 | Absolute thermal trace response | `PaperIII/ThermalTrace` | `thermal_trace_ratio` |
| Thm 9.3 | Prepared trace contact and thermal trace factor | `PaperIII/ThermalTrace` | `prepared_trace_contact` |
| Thm 9.4 | Canonical normalized trace-source coordinate | `PaperIII/ThermalTrace` | `unit_generator_unique` |
| Lemma 9.5 | Carrier record measure and record entropy | `PaperIII/RecordsBorn` | `invariant_counting_form`, `record_entropy` |
| Thm 9.6 | Gibbs variational bridge for the carrier record measure | `PaperIII/ThermalTrace` | `gibbs_variational`, `uniform_record_entropy` |
| Lemma 9.7 | Trace pairing of energy and record entropy | `PaperIII/TraceShear` | `jacobi_log_det` |
| Thm 9.8 | Carrier records, KMS temperature and trace-energy conversion | `PaperIII/ThermalTrace` | `kms_condition` |
| Lemma 9.9 | Finite trace record | `PaperIII/ThermalTrace` | `det_exp_spectral`, `trace_record_entropy`, `record_composition` |
| Lemma 9.10 | Finite trace exchange at a fixed reservoir source | `PaperIII/ThermalTrace` | `trace_record_entropy` |
| Thm 9.11 | Unit realization of an elementary trace record | `PaperIII/ThermalTrace` | `unit_trace_record` |
| Thm 10.2 | Unique local gravitational coupling across the metric readouts | `PaperIII/ClosureAssembly` | `feshbach_quadratic`, `residue_unique`, `einstein_hilbert_coefficient` |
| Thm 10.4 | Conserved-source Fierz--Pauli exchange | `PaperIII/GravityExchange` | `gauge_terms_vanish`, `dust_numerator`, `dust_cross_term`, `newton_potential`, `fundamental_solution` |
| Lemma 10.5 | Static interaction of isolated bodies | `PaperIII/GravityExchange`, `PaperIII/VonLaueDecay` | `integral_fderiv_eq_zero`, `von_laue`, `dust_numerator`, `newton_potential`, `exists_cutoff`, `cutoff_parts`, `von_laue_decay` |
| Thm 10.7 | Quotient comparison and stage-stability of the calibration | `PaperIII/StoragePort`, `PaperIII/PartialCompletions` | `quotient_lift`, `schur_phase_elimination`, `schur_scalarization`, `iterated_least`, `symm_eq_of_quad` |
| Cor 10.8 | Canonical tensor comparison | `PaperIII/GravityExchange` | `canonical_chart` |
| Thm 10.9 | Boundary-channel derivation of the transport--static identity | `PaperIII/StoragePort` | `boundary_susceptibility` |
| Thm 10.11 | The storage port and its undressed normalization | `PaperIII/StoragePort` | `rank_one_port`, `storage_residue`, `shape_moment` |
| Lemma 10.12 | Normalized storage compliance and the unwhitened source Gram | `PaperIII/StoragePort` | `source_gram` |
| Lemma 10.13 | Completed phase-line boundary determination | `PaperIII/StoragePort` | `boundary_susceptibility` |
| Thm 10.14 | Exact homogeneous longitudinal compliance | `PaperIII/ExchangeGram` | `longitudinal_average`, `longitudinal_compliance` |
| Thm 10.15 | One pre-addressing residue in four channel readings | `PaperIII/GravityExchange` | `storage_readings`, `primitive_storage`, `four_readings` |
| Cor 10.16 | Dressing ledger and channel series | `PaperIII/ClosureAssembly` | `dressing_ledger`, `dressing_series`, `completed_masters` |
| Lemma 10.17 | Typed separation of the direct metric contact and the exchange calibration | `PaperIII/MetricContact` | `tt_projector`, `no_scalar_contact` |
| Lemma 10.18 | Exact isotropic Hilbert-source exchange | `PaperIII/ExchangeGram` | `isotropic_exchange` |
| Lemma 10.19 | Record--source splitting of the stationary contact | `PaperIII/MetricContact`, `PaperIII/ReturnClock` | `record_source_splitting`, `stationary_blocks`, `inverse_neumann`, `clock_square_expansion`, `clock_expansion` |
| Lemma 10.20 | Two origins of the shape moment $3/5$ | `PaperIII/ExchangeGram` | `exchange_quadratic_form`, `shape_moment` |
| Lemma 10.22 | Directional record comparison of a spatial strain | `PaperIII/ExchangeGram`, `PaperIII/SphereMoments`, `PaperIII/UniformDirections` | `directional_comparison`, `exchange_quadratic_form`, `uniform_isotropic`, `uniform_moments` |
| Lemma 10.23 | The unit phase is the unit shear angle | `PaperIII/ExchangeGram` | `unit_shear` |
| Lemma 10.24 | Rest energy is a trace source |  | `virial_zero`, `virial_first` |
| Lemma 10.25 | The unit energy is the unit relative volume change | `PaperIII/ExchangeGram` | `unit_volume` |
| Lemma 10.26 | Universal static Hooke law of the carrier | `PaperIII/ClosureAssembly` | `static_hooke`, `block_stiffness` |
| Lemma 10.28 | Unit-source interaction coefficients in the comparison measure | `PaperIII/StoragePort`, `PaperIII/ClosureAssembly` | `normalized_green`, `coulomb_newton_blocks`, `force_energy`, `flux_energy`, `interaction_energies`, `interaction_coefficients` |
| Thm 10.29 | Static modal reciprocity | `PaperIII/ExchangeGram` | `modal_reciprocity` |
| Cor 10.30 | Agreement with the constitutive storage residue | `PaperIII/ClosureAssembly` | `primitive_storage` |
| Cor 10.32 | Static value of the carrier modulus | `PaperIII/ClosureAssembly` | `primitive_storage`, `modal_reciprocity` |
| Lemma 10.33 | Exact stationary-graph Hessian | `PaperIII/ExchangeGram`, `PaperIII/ReturnBlock` | `stationary_hessian_invariant`, `schur_phase_elimination` |
| Lemma 10.34 | Record contribution of the returned datum to the comparison | `PaperIII/GravityExchange` | `quarter_turn_variation`, `record_gram` |
| Cor 10.35 | Comparison contacts are Hessian contacts | `PaperIII/GravityExchange` | `comparison_contact` |
| Lemma 10.36 | Unit mixed vertex in the strain chart | `PaperIII/MetricContact`, `PaperIII/ReturnClock` | `mixed_vertex`, `clock_expansion` |
| Thm 10.37 | Second metric contact: normalized scalar/TT dressing quotient | `PaperIII/ConstitutiveClosure`, `PaperIII/MetricContact`, `PaperIII/ReturnClock`, `PaperIII/ExchangeGram`, `PaperIII/ReturnBlock` | `contact_quotient`, `tt_projector`, `clock_expansion`, `isotropic_exchange`, `stationary_hessian_invariant`, `schur_phase_elimination` |
| Prop 10.38 | Global tensor action character and rigidity of the TT comparison | `PaperIII/GravityExchange` | `squeeze_rigidity` |
| Lemma 10.39 | Primitive metric coefficient | `PaperIII/GravityExchange` | `primitive_metric_coefficient` |
| Prop 10.40 | Torsional cell length and bulk action cell | `PaperIII/GravityExchange` | `cell_length_ratio` |
| Lemma 10.41 | Torsional cell length | `PaperIII/MetricContact` | `segment_stiffness`, `cell_length` |
| Thm 10.42 | Absolute kinematic--Hilbert calibration and completed metric coupling | `PaperIII/MetricContact` | `absolute_calibration`, `storage_readings` |
| Cor 11.1 | Intrinsic Boltzmann response through second order | `PaperIII/ConstitutiveClosure` | `boltzmann_prefactor`, `trace_factor`, `metric_thermal_rows` |
| Thm 11.2 | Complete second-order linear constitutive closure | `PaperIII/ConstitutiveClosure` | `em_second_order_table`, `metric_thermal_rows` |
| Prop 11.3 | Electromagnetic cubic coefficient and storage-reciprocal bookkeeping | `PaperIII/ConstitutiveClosure` | `storage_cubic_bookkeeping` |
| Prop 11.4 | Six-channel spatial response product | `PaperIII/ConstitutiveClosure`, `PaperIII/PartialCompletions` | `contractive_evolution`, `coherent_isometric`, `nsd_kernel`, `strict_decay`, `coherent_dissipative_split` |
| Lemma 11.5 | Scalar form of the unmarked compliance | `PaperIII/ConstitutiveClosure` | `scalar_compliance` |
| Thm 11.6 | Ten-incidence baseline on the unmarked carrier | `PaperIII/ConstitutiveClosure` | `symmetric_fibre_dimension`, `ten_channel_determinant` |
| Cor 11.7 | Ten-channel comparison determinant dressing | `PaperIII/ConstitutiveClosure` | `ten_channel_determinant` |
| Cor 11.8 | Comparison-chart determinant--energy diagnostic | `PaperIII/ClosureAssembly` | `determinant_energy`, `determinant_energy_primitive` |
| Prop 11.9 | Exact electromagnetic--thermal--gravity ladder | `PaperIII/ConstitutiveClosure` | `em_thermal_ladder`, `metric_thermal_rows`, `storage_readings` |
| Thm 11.11 | Complete linear universal-constant closure | `PaperIII/ClosureAssembly` | `universal_closure`, `em_thermal_ladder`, `born_from_isotropy` |

## The single-substrate principle and the forced identifications

`QEG/Principle/SingleSubstrate.lean` formalizes the postulate of Paper I through the clauses
(a)–(f) of its consequences, as the structure `SingleSubstrate`. Its fields are complete records
ordered by changes, uniformity, accumulation of records, the unmarked reversal, and dilation by
rational factors without a ruler. Stages are stabilizers of complete records, and *physical*
means fixed by every automorphism of the stage (clause (b)).

An identification is `Forced` when exactly one candidate is physical and compatible, and
`Selected` when exactly one candidate satisfies a predicate read at a stage; `MinimallyForced`
adds the grade of clause (c).

Every identification below is stated at the stages of a single substrate, so that the properties
of the record it uses come from the fields of the structure. The column *candidate conditions*
lists what defines the class of candidates; everything else comes from the principle.

| Paper | Identification | Substrate and stage | Clauses | Candidates | Candidate conditions | Theorem |
|---|---|---|---|---|---|---|
| I | Levi-Civita connection | `chartSubstrate`: the chart presentation at a point records no chart; the second-order changes of chart `ChartJet ι` form a group acting on metric 1-jets, connection coefficients and connection rules; reversal the point reflection, dilations the scalar charts | (a), (b), (e) | first-order connection rules on nondegenerate metric jets | none | `levi_civita_forced_substrate`, `rule_eq_lc` |
| I | Pair grade | `uniformSubstrate n`: nothing recorded; every invertible substitution is an automorphism | (a) uniformity, (c) finite records | grades `d ≥ 2` | forms of every number of increments determined by records at the stage (clause (c)) | `pair_grade_selected_substrate` |
| I | Metric | any `SingleSubstrate` on recorded increments with reversal `-1`; `incrementSubstrate` | (b), (e) reversal | symmetric bilinear forms | diagonal equal to the physical pair response (definition of the metric of a response) | `metric_forced_substrate` |
| I | One pole | `poleSubstrate`: zeros carry no recorded scale | (a), (f) | grades of nonzero zeros | at least one zero, determined by records at the stage | `one_pole_selected_substrate` |
| I | Vacuum | `vacuumSubstrate k`: nothing, then the flow and polarization | (a), (b), (c) | covariances | candidate state, primitive at the stage | `vacuum_selected_substrate` |
| I | `D = 4` | `transverseSubstrate n`: the transverse block records no direction | (a), (b) | return operators | persistent return: preserves traceless tensors, squares to `-1`, skew, nonzero block (definition of a reflexive return, clause (e)) | `return_selected_substrate` |
| II | No cosmological term | any `SingleSubstrate` whose relabellings act on the coefficient by a character of dilation weight `-1` | (f) | cosmological coefficients | none | `cosmological_forced_substrate` |
| II | One action unit | `regionSubstrate ι`: regions of one carrier | (a), (b) | assignments of units to regions | the unit of one region (definition of the unit) | `action_unit_forced_substrate`, `action_unit_overlap` |
| III | Born rule | `preparedSubstrate ψ`: nothing, then the prepared ray; or any substrate whose record is the ray | (a), (b) | weights on projectors | nonnegative, additive, normalized, certain on the ray (definition of an outcome weight of a preparation) | `born_forced_substrate`, `born_forced_of_record` |
| III | Haar conditional expectation | `phaseSubstrate`: the complex structure | (a), (b), (e) reversal `-1` | gluing rules | real-linear, identity on the commutant (definition of a gluing rule) | `gluing_forced_substrate` |
| III | Endpoint determination `J_∂` | `cubeSubstrate`: nothing, then the face directions; reversal the point reflection, dilations the scalar frames | (a), (b), (e), (f) | endpoint factors | positive, Green-normalized (definition of the endpoint normalization) | `endpoint_forced_substrate` |
| III | Second-depth defect `15/16` | no record involved: holds on every sector | (e) conservative completion | aggregate Grams | Gram of a conservative completion of `T_g = I/4` | `quarter_defect_selected` |

## One substrate: the master theorem

`QEG/Principle/Sectors.lean` defines a *sector* of a single substrate: a homomorphism of
relabellings that carries every stage, the reversal and the dilations of the substrate onto those
of the sector. Products of single substrates (`SingleSubstrate.prod`, `SingleSubstrate.pi`) are
single substrates whose factors are sectors, and sectors compose.

`QEG/Principle/GlobalSubstrate.lean` builds one single substrate, `qegSubstrate` (parameters: the
chart index, the increments, the vacuum scale, a carrier, a prepared vector, the reversal of
histories and the storage port), whose sectors
are the aspects used in Papers I–III, and states every identification at its stages, read in the
corresponding sector. The stage hypotheses of the metric chain and of the zero-circulation theorem
(the reversal belongs to the stage) are discharged by the reversal of the substrate.

| Sector | Substrate | Results at the stages of `qegSubstrate` |
|---|---|---|
| charts at a point | `chartSubstrate` | `qeg_levi_civita` |
| recorded increments | `incrementSubstrate` | `qeg_reversal_increments`, `qeg_metric`, `qeg_metric_closed` (chain A of Paper I) |
| uniform increments, every number | `SingleSubstrate.pi uniformSubstrate` | `qeg_pair_grade` |
| zeros of a primitive response | `poleSubstrate` | `qeg_one_pole`; scale character `cosmoChar` for `qeg_cosmological` |
| phase plane | `vacuumSubstrate k` | `qeg_vacuum_preserves`, `qeg_vacuum` |
| transverse block, every dimension | `SingleSubstrate.pi transverseSubstrate` | `qeg_dimension` |
| regions of one carrier | `regionSubstrate` | `qeg_action_unit` |
| prepared sector | `preparedSubstrate ψ` | `qeg_born` |
| phase cell | `phaseSubstrate` | `qeg_gluing` |
| primitive cube | `cubeSubstrate` | `qeg_endpoint` |
| closed histories | `historySubstrate rev` | `qeg_circulation`, `qeg_history_action` (Thm. 5.1 of Paper I, with `accumulated_reverse`) |
| labels of `m` slots | `SingleSubstrate.pi (regionSubstrate ∘ Fin)` | `qeg_atlas_generator`, `qeg_ultralocal_storage` (Paper III) |
| zeros (scale) | `poleSubstrate` | `qeg_scalar_zero`, `qeg_stationary_flat` (Prop. 3.7 of Paper I) |
| spacetime frames | `frameSubstrate`: light cone of `η` after the first change | `qeg_scalar_principal`, `qeg_no_linear_invariant`, `qeg_phase_quadratic` (Paper II) |
| spatial directions | `directionSubstrate` | `qeg_isotropic_directions` (Paper III, `IsotropicDirections`) |
| regions of space | `regionSpaceSubstrate` | `qeg_storage_domain` (Paper III, storage domain) |
| common scale | `scaleSubstrate`: the dilations `ℚˣ`, nothing else recorded | `qeg_symbol_quadratic` (Paper II, tensor symbol), `qeg_U_constant` (Thm. 6.2 of Paper I) |
| storage port, one factor per determination `D` | `SingleSubstrate.pi portSubstrate`: isometries of the port; after the first change, `D` | `qeg_unmarked_section` (Paper II, quartic closure) |
| spacetime configurations up to relabelling | `relabSubstrate relabModes` | `qeg_localizedSource` (Cor. 7.5 of Paper I) |
| positions of space, no origin | `originSubstrate` | `qeg_homogeneous_coefficient` (Thm. 7.16 of Paper III) |
| spacetime frames (four-index tensors) | `frameSubstrate`, action `C ↦ act4 gᵀ C` | `qeg_linear_curvature_response` (Paper II) |

`single_substrate_master` collects all of them, with the second-depth defect, at every stage after
the first change; `master_hypotheses_met` shows that its hypotheses are met.

## The residue chain of Paper III, derived

`QEG/Principle/ResidueForced.lean` derives the normalizations that the constitutive statements
of Paper III use, and discharges them.

| Quantity | Value | Theorem | Hypotheses discharged |
|---|---|---|---|
| Shape moment `σ_C` | `3/5`, only coefficient of the shell-assembly work | `shape_moment_selected` | — |
| Flux residue `N_Δ` | `1/(4π)`, only normalization of the unit kernel | `flux_residue_selected` | — |
| Gauge factor `N_g` | `1/4`, only scalar of the forced gluing map on a line projector | `gauge_quarter_selected` | — |
| Reading weight `λ` | `1`, fewest inserted or removed recorded factors (clause (c)) | `reading_weight_selected` | — |
| `N_C`, `K_Z`, `α_prim` | `12π/5`, `√N_C`, `16π K_Z α_prim = 1`, seed `(1/16π)√(5/12π)` | `residue_chain` | `KZ ^ 2 = 12π/5` in `primitive_storage`, `determinant_energy_primitive`, `four_readings`; `hprim` in `four_readings`; `hz` in `alpha_window` |
| `K_μ` | `π`, quarter-orbit Jacobi factor times transverse trace | `Kmu_eq` | `Kμ = π` in `pullback_identities` |
| `‖V‖²` | `4`, entries of the transverse projector and its square | `torsionalV_norm` | `hV` in `torsional_modulus_factor` |
| Finite-history load `ε` | its integral | `alpha_window_derived` | `hε` in `alpha_window` |
| Fine-structure window | from the derived seed and load | `alpha_window_derived`, `lambda_from_return_derived` | the window hypotheses of `lambda_from_return` |
| Cayley moment `q` | `1 + ‖w‖²`, Gram norm of the fast image over the bubble of the eliminated characters, `= 1 + (86/9) R(ε)` | `cayley_moment_eq`, `alpha_window_structural` | `hq` in `alpha_window` |

## Economy and homogeneity on the substrate

`QEG/Principle/EconomyForced.lean` and `QEG/Principle/ScaleSector.lean` read Proposition 3.4
(economy), Proposition 8.1 (`ħ ≠ 0`) and the homogeneity of the symbols on the stages of the
substrate.

| Statement | Theorem | Hypotheses discharged |
|---|---|---|
| Economy: first stage at which the inputs of an operation are physical | `substrate_economy`, `qeg_economy` | `History` built from the stages (`SingleSubstrate.history`) |
| Economy, stability | `substrate_economy_stable`, `qeg_economy_stable` | as above |
| Returns of a response | `curvatureForm` | biadditivity and antisymmetry of `Ω` in `prop81`, `chainB` |
| Primitive realization: one operation, Weyl product, `ħ ≠ 0`, not commutative | `primitive_structure` | `hpos`, `hcomm1` of `primitive_noncommutative` |
| The kind of every primitive realization is the quantum product | `primitive_selected`, `primitive_selected_of_response`, `qeg_primitive` | — |
| Homogeneity of a reading from the dilations (a continuous character of `ℝ₊` is a power) | `homogeneous_of_relation`, `char_rpow` | — |
| Tensor symbol quadratic | `symbol_quadratic_of_relation`, `qeg_symbol_quadratic` | `hf` of `symbol_quadratic` |
| `U` constant | `U_constant_of_relation`, `qeg_U_constant` | `hhom` of `U_constant_simple` (only rational dilations and continuity at the primitive zero are used) |

## Composed chains and further readings

`QEG/Principle/Compositions.lean` composes three chains whose links were proved separately;
`QEG/Principle/ReadingsForced.lean` reads three more hypotheses on single substrates.

| Statement | Theorem | Hypotheses discharged |
|---|---|---|
| Lapse-weighted source is a localized source, from relabelling invariance in the static field | `weighted_localized` | `cons_u`, `cons_i` and the force density of `LocalizedSource` (from `newtonian_force`) |
| Free fall, exact: `½ a` less the stress along `a` per unit monopole | `free_fall_exact` | `hfa` of `free_fall` |
| Free fall `½ a`, independent of the monopole, without stress along the field | `free_fall_composed` | as above |
| Termwise weights from the weight `D - 2` of the action | `termwise_weights`, `field_action_weight` | `hkin`, `hpot`, `hsrc`, `hE` of `modal_weights` |
| Modal weights of `m, K, J, E` | `modal_weights_composed` | as above |
| Lorentz force density from the Euler–Lagrange equations on a plane wave | `maxwell_force_composed` | `hj` of `phase_stress_conservation` (from `maxwell_EL_iff`) |
| Phase stress conserved without source | `phase_stress_conserved_composed` | as above |
| Four-index tensors in the frame sector; physical ⇒ isotropic | `act4_act4`, `frame_isotropic` | `hC` of `linear_curvature_response` |
| First curvature response is the scalar curvature, on `qegSubstrate` | `qeg_linear_curvature_response` | as above |
| Unmarked section at a stage of the port substrate | `unmarked_section_stage` | `hinv` of `unmarked_section` |
| Localized source from the relabelling substrate | `relab_physical`, `localizedSource_of_substrate` | `hphys` of `localizedSource_of_generation` |
| No origin: a physical coefficient is constant | `homogeneous_coefficient_stage` | `h` of `homogeneous_coefficient` |

## Paper V (first block)

`QEG/PaperV/Resolution.lean` and `QEG/PaperV/Phenomenology.lean` formalize Sections 1, 3 and 6–11
of Paper V.

| Paper V | Lean |
|---|---|
| Prop. 1.1, one dimensional coordinate | `coord_passive`, `coord_degree_zero`, `coord_ratio`, `weight_zero_relation`, `chart_identity` |
| Thm. 3.1, sub-aperture refinement | `refinement_sum`, `refinement_transport` |
| Prop. 3.3, cellular push-forward | `cell_action`, `omegaPerp_anti` |
| Thm. 3.4, descent and integrality | `Jres_integer`, `Jres_add`, `Jres_neg`, `Jres_least`, `multiplicity_constant` |
| Thm. 3.5, atomic accumulation | `atomic_sum` |
| Lemma 3.6, fourth-jet projector | `jet_of_split`, `jet_unique`, `jet_self`, `jet_refine`, `jet_add`, `jet_smul` |
| Thm. 3.7, refinement splitting | `refinement_splitting` |
| Prop. 3.8, time labels | `time_chart` |
| Prop. 3.9, Thm. 3.10 (ii), frame similarity | `relDistortion_frame`, `frame_inverse`, `holonomy_frame`, `similarity_invariants` |
| Prop. 3.13, blocking pole | `blocking_pole` |
| Prop. 6.1, zero-point pressure | `zero_point_pressure` |
| Thm. 7.1, ideal plates | `zeta_neg_three`, `gamma_ratio`, `casimir_energy`, `casimir_pressure` |
| Cor. 7.2, bulk ratio | `casimir_bulk_ratio` |
| Thm. 8.1, Planck, Stefan–Boltzmann, Wien | `bose_integral`, `stefan_boltzmann`, `wien_condition` |
| Prop. 9.1, photoelectric threshold | `photoelectric` |
| Prop. 10.1, Hall and Aharonov–Bohm | `hall_field`, `ab_phase` |
| Thm. 10.2 (iii), Compton shift | `compton` |
| Prop. 11.1, emission–dispersion identity | `emission_dispersion` |
| Props. 12.1–12.2, low-strain threshold and acceleration | `lowStrain_certificates`, `lowStrain_acceleration`, `lowStrain_value` |
| Thm. 12.3, coherent bound and shear target | `coherent_bound`, `deep_shear_mass`, `deep_shear_density` |
| Thm. 12.4 (ii)–(iii), protected fast quanta | `sector_threshold`, `level_counts`, `parity_selection` |
| Lemma 12.6, light characters | `light_charge_equal` |
| Prop. 12.7, primitive Green readout | `character_sums`, `light_readout` |
| Prop. 12.8, dark-to-baryon ratio | `dark_baryon_ratio` |
| Prop. 12.9, pair structure | `pair_structure` |
| Prop. 12.10, connectivity rate | `connectivity_rate` |
| Cor. 12.12, transfer strength | `transfer_strength` |
| Prop. 12.13, cell quantum and defect scale | `cell_quantum_coupling`, `edge_energy_bound`, `defect_scale` |
| Lemma 12.14 (i)–(ii), oriented-area port | `diagLap_walsh`, `face_area` |
| Thm. 12.15, geometric partition | `partition_ratio`, `lepton_partition`, `lepton_ratio` |
| Prop. 12.16, single-record channel | `axial_reading`, `trace_line_cost`, `channel_threshold` |
| Prop. 12.17, thermal partition | `neutrality`, `visible_ratio_zero`, `partition_at_closing`, `partition_limit` |
| Prop. 13.1, field energy of a ball | `ball_interior_energy`, `ball_exterior_energy`, `five_sixths` |
| Thm. 13.2 (b), (d), readout coefficient | `ball_potential_mean`, `comoving_friedmann` |
| Prop. 13.3, convex mixture | `coherent_coefficient`, `convex_mixture` |
| Prop. 13.5, energy balance of the flux reading | `flux_balance` |
| Prop. 13.7, distance-ladder rate | `ladder_rate`, `duality_eta` |
| Prop. 13.8, aligned phase-amplitude image | `aligned_phase` |
| Prop. 13.9, quadratic onset | `quadratic_onset` |
| Prop. 13.10, reduced scalar-mode equation | `memory_equation` |
| Thm. 13.11, one-pole transfer | `one_pole` |
| Prop. 13.12 (ii), matter-era amplitude | `matter_era_amplitude` |
| Prop. 13.13, retarded impulse kernel | `retarded_kernel` |
| Prop. 13.14, monotone passive crossover (finite spectrum) | `passive_crossover` |
| Cor. 13.15, Laplace form | `laplace_crossover` |
| Thm. 13.17, Bianchi transfer | `bianchi_split`, `reservoir_bounds` |
| Prop. 13.18, luminal tensor propagation | `tensor_speed` |
| Thm. 13.19, two-TT infrared memory law | `record_TT_density`, `TT_pair_amplitude`, `TT_spectral_coefficient`, `TT_gamma_zero` |
| Thm. 13.20, zero-excitation preparation | `oscillator_ground` |
| Thm. 13.21, Einstein–Boltzmann interface | `lensing_response` |
| Prop. 13.22, exterior one-quantum vertex | `exterior_vertex` |
| Thm. 14.1, Prop. 14.2, gap–vacuum identity | `haar_character`, `gap_vacuum` |
| Prop. 14.3, cosmological vacuum channel | `vacuum_channel`, `rotation_invariant_trace` |
| Prop. 14.4, packing coordinate | `packing_coordinate` |
| Thm. 14.5, Cor. 14.6, parity protection | `nonzero_character_odd`, `parity_selection` |

## Paper V (second block): metrology, the action cell and the localized shell

Statements of the metrological section of Paper V and of its Supplemental Material,
by title. Modules `QEG/PaperV/Metrology.lean` and `QEG/PaperV/SupplementI.lean`.

| Paper V | Lean |
|---|---|
| Cor., Maxwell master-response syzygy | `maxwell_syzygy` |
| Prop., modal form of the two static force laws | `static_force_laws` |
| Prop., torsional causal-cell chain | `torsional_chain` |
| Thm., finite-resolution realization of the carrier return subgroup | `return_subgroup`, `return_subgroup_descent`, `returnCircle` |
| Lemma, rank-two Hessian exactness is an antipodal spherical 5-design | `fourth_moment`, `second_moment`, `odd_vanish`, `hessian_five_design`, `doubled_iff` |
| Thm., tight-design classification of the localized shell (bound, attainment, equiangularity of the equality case) | `tight_bound`, `ico_fourth`, `ico_exact`, `hessian_of_fourth`, `tight_equiangular` |
| Thm., primitive-axis decagonal transverse shell; decagon radius and caliper | `decagon_angles`, `sin_pi_div_ten`, `decagon_circumradius`, `caliper_ratio` |
| Thm., normalized scale-Haar depth; Prop., depth interval | `scale_haar_unique`, `packing_depth` |
| Prop., localized action representation | `localized_phase_invariance` |
| Prop., primitive residue identities | `primitive_residues` |
| Prop., vacuum action-cell syzygies | `vacuum_cell_syzygies` |
| Supp. Thm., exact Walsh diagonalization and quadratic character gap | `walsh_edge`, `walsh_parseval`, `walsh_gap` |
| Supp. Prop., exact Gaussian block kernel (mass protection) | `blockKernel_zero` |
| Supp. Thm., exact two-step Gaussian composition | `two_step_composition` |
| Supp. Prop., exact shear–cosmological ratio | `shear_cosmological_ratio` |
| Supp. Thm., exact shear-dominated core profile | `csch_deriv`, `csch_deriv2`, `shear_profile`, `source_core_law` |
| Supp. Thm., two-observable identifiability of `b` and `κ_V` | `shear_identifiability` |
| Supp. Prop., trace-sector coercivity | `trace_coercivity` |
| Supp. Thm., action-chart covariance of the Maxwell charge | `charge_chart_covariance` |
| Supp. Prop., equivalent mechanical charts of the cosmological constant | `lambda_charts` |
| Supp. Prop., common Gauss denominator of Coulomb and Newton forces | `gauss_denominator` |

## Paper V (third block): Supplemental Material, second block

Module `QEG/PaperV/SupplementII.lean`.

| Paper V | Lean |
|---|---|
| Supp. Lemma, exact spectral and symmetry properties of the block map (isospectrality, reality) | `feshbach_isospectral`, `feshbach_symmetric` |
| Supp. Prop., masslessness of the isotropic shear term | `shear_mass_zero` |
| Supp. Cor., local susceptibility version | `susceptibility_reversion`, `susceptibility_residual` |
| Supp. Prop., compact block of the cube, harmonic frequencies `(2,2,2,√6,√6)` | `octLap_apply`, `octLap_const`, `octLap_odd`, `octLap_even` |
| Supp. Lemma, spectral weight of the carrier Green function (i) | `green_weight` |
| Supp. Lemma, static mode of the charged susceptibility (static mode, `χ₋(0) = 1/3`) | `staticP_deriv`, `staticP_second`, `moment_two`, `chi_series`, `chi_zero_integral`, `chi_minus_zero` |
| Supp. Prop., convexity of the full trace–shear potential | `norm_sq_comb`, `srcQ_comb`, `fullV_strictConvex` |
| Supp. Prop., energy density at the onset of saturation | `saturation_onset` |
| Supp. Prop., least-cardinality block (ii): orthogonal Haar map, `|det| = 1` | `haar1_orth`, `haar3_orth` |

## Paper V (fourth block): Supplemental Material, third block

Module `QEG/PaperV/SupplementIII.lean`.

| Paper V | Lean |
|---|---|
| Supp. Thm., one-step trace–shear coupling map (quartic source ray, Schur window bound) | `quartic_source_ray`, `schur_remainder` |
| Supp. Prop., pole conditions fix the cell quadratic coefficients | `flow_closed`, `flow_limit`, `pole_condition`, `compensated_flow_bounds` |
| Supp. Thm., explicit first-block relative-form bound (contractive window, quarter contraction) | `contractive_window`, `quarter_contraction` |
| Supp. Cor., concrete QEG margin `ν < 2.3·10⁻⁵²` | `nu_margin` |
| Supp. Cor., linearized one-step Jacobian (engineering factor) | `engineering_factor` |
| Supp. Prop., collapsed-dimensional covariance of the causal cell | `collapsed_covariance` |
| Supp. Prop., coercivity of the full trace–shear potential | `fullV_coercive` |
| Supp. Thm., uniform iteration and Einstein attraction (i), (v) | `mass_growth`, `irrelevant_recursion`, `mixing_factor` |

## Paper V (fifth block): Supplemental Material, fourth block

Module `QEG/PaperV/SupplementIV.lean`.

| Paper V | Lean |
|---|---|
| Supp. Lemma, exact spectral, symmetry, and nesting properties (iii) gauge preservation, (iv) nested blocking | `feshbach_gauge`, `feshbach_nested` |
| Supp. Prop., exact local Hessian and local admissibility | `radW_partials`, `radial_hessian_floor`, `directional_hessian_floor` |
| Supp. Prop., equilibrium asymmetry ratio: `χ₊(0) = 1/6` | `hasSum_alt_zeta_two`, `chiPlus_series`, `chiPlus_integral`, `chi_plus_zero` |
| Supp. Prop., SI representative of the causal cell (`ℓ_UV`, `ħ_bulk`, `E_*`) | `si_cell_representative` |
| Supp. Cor., shear Hessian and cosmological curvature (`1/(16πGc)`) | `shear_hessian_matching` |
| Supp. Cor., oriented fine-structure amplitude of one primitive record | `oriented_amplitude` |
| Supp. Cor., localized and returned Maxwell triples | `maxwell_triples` |
| Supp. Cor., finite Einstein-pole data (physical gap) | `einstein_pole_gap` |

## Paper V (sixth block): Supplemental Material, fifth block

Module `QEG/PaperV/SupplementV.lean`.

| Paper V | Lean |
|---|---|
| Supp. Thm., exact propagation chart of one symmetric carrier | `propChart`, `propChartInv`, `propChart_isometry`, `propChart_left_inv`, `propChart_right_inv`, `propChart_symm`, `propChart_dims` |
| Supp. Cor., compatibility of the propagation and trace–shear charts | `tt_in_spatial_traceless` |
| Supp. Prop., second-order quartic block beta | `quarticTensor`, `quartic_tensor_potential`, `deltaQuartic`, `quartic_beta`, `quartic_beta_sign` |
| Supp. Thm., unique massless TT representation (mode count, retained trace level) | `tt_mode_count`, `retained_trace_gap` |
| Supp. Lemma, exact spatial–temporal factorization | `spatial_temporal_split`, `temporal_gap` |

## Paper IV (first block): nonlinear carrier and the populated charged plane

Modules `QEG/PaperIV/Carrier.lean`, `QEG/PaperIV/ChargedPlane.lean`, `QEG/PaperIV/Topology.lean`.

| Paper IV | Lean |
|---|---|
| Lemma, congruence invariants of a single positive form are constant | `posDef_factor`, `congruence_invariant_const` |
| Prop., complete isotropic scalar invariants (scaling, reversal) | `inv1`, `inv2`, `inv3`, `tracefree`, `invariants_scaling` |
| Thm., stored quartic of the generated record at finite strain | `strain_record_homogeneous` |
| Prop., the `(9,6,1)` source quartic and its Hessian | `source_ray`, `source_quartic_hessian`, `source_quartic_posdef` |
| Prop., chain rule, Schur complement and mixed vertices (ii), (iii) | `schur_completed_square`, `polarization_vertex` |
| Lemma, the weight-two plane and its exact norm | `wS`, `rotZ`, `weight_two_plane` |
| Lemma, exact quartic storage on the source plane | `plane_storage` |
| Prop., trace coordinate in the affine marked chart | `plane_logdet`, `plane_affine_posdef` |
| Thm., phase moment, charge lattice and flux (i), (ii) | `phase_moment` |
| Prop., Gauss variational principle (radial charge) | `gauss_radial` |
| Thm., prescribed-norm multiplier and completed square | `prescribed_norm`, `prescribed_norm_curvature` |
| Prop., logarithmic cost of an unscreened winding | `unscreened_log` |
| Prop., radial and vector masses; Lemma, critical-coupling criterion | `critical_coupling` |
| Thm., vacuum masses and the global Bogomolny completion | `bogomolny_potential`, `bogomolny_gradient`, `bps_condition` |
| Cor., charge conjugation | `charge_conjugation` |
| Lemma, relative energy on the prescribed-norm shell | `shell_relative_energy` |
| Thm., norm deficit of a critical vortex (scaling) | `norm_deficit_scaling` |
| Prop., the orbit of an unoriented axis | `director_charged_coordinate` |
| Lemma, flat unitary characters of a `ℤ₂` fundamental group | `z2_characters` |

## Paper IV (second block): spin, shear multiplets, flux tubes and the scalar sector

Modules `QEG/PaperIV/Spin.lean`, `QEG/PaperIV/Shear.lean`, `QEG/PaperIV/Scalar.lean`.

| Paper IV | Lean |
|---|---|
| Prop., contractibility of the physical rotation loop (tensor action at `2π`) | `tensor_two_pi` |
| Prop., spinorial matter (`2π` acts by `−1` on the spin lift) | `spinU_two_pi`, `spinU_add`, `spinU_zero` |
| Prop., Clifford square root of the Lorentzian scalar symbol | `pauli_anticomm`, `clifford`, `symbol_square_general`, `symbol_square`, `dirac_factor` |
| Cor., minimal Pauli magnetic moment `g = 2` | `pauli_square`, `gyromagnetic` |
| Prop., vector Ward identity (covariance, invariance, current) | `gauge_covariance`, `gauge_bilinear`, `vector_current` |
| Lemma, exact reconstruction, norm and little-group weights | `recon`, `shear_reconstruction`, `shear_coordinates`, `shear_weights`, `shear_axis_flip` |
| Thm., neutral completion at fixed source record | `neutral_completion` |
| Prop., shell-locked Hessian at the neutral exterior | `shell_locked_hessian`, `shell_locked_kernel` |
| Lemma, generated source quartic in the marked splitting | `trace_shear_norm`, `triplet_quartic_split` |
| Thm., exact little-group multiplicities and the mass pencil | `triplet_equivariant`, `triplet_invariant`, `triplet_pencil_det`, `triplet_spectrum`, `triplet_stability`, `triplet_degeneracy` |
| Lemma, equivariant elimination retains the `1+2` decomposition | `schur_elimination` |
| Thm., spin lifts of the oriented triplet bundle (`Ad U(φ)`, `U(2π) = −1`) | `spinU_adjoint_core`, `spinU_adjoint`, `spinU_two_pi` |
| Prop., virial identity for the three-term functional | `virial`, `virial_two`, `virial_three` |
| Thm., linear tube-energy laws (a) | `tube_energy_bound` |
| Prop., conserved flux on a source-free tube (ii) | `winding_flux` |
| Prop., Yukawa cross-energy | `yukawa_radial`, `source_energy`, `cross_energy`, `yukawa_dominance` |
| Prop., spherical zero-point pressure | `zero_point_pressure`, `dirichlet_first_zero` |
| Lemma, first and second differentials of relative volume | `det_one_add_smul_three`, `relative_volume_factor`, `logdet_differentials`, `logdet_local`, `second_deriv_comp`, `scalar_port_hessian` |
| Prop., the spatial trace channel | `trace_channel`, `invariant_trace_line` |
| Lemma, trace eigenline criterion on the scalar plane | `trace_eigenline` |
| Thm., triplet, scalar-port and gauge squared inverse ranges (iv) | `triplet_gauge_masses` |
| Thm., generalized spectrum of the scalar plane | `two_scalar_spectrum` |
| Prop., inclusion and Schur reduction of the scalar pencil | `scalar_schur_static`, `scalar_quadratic_pencil`, `pencil_transpose` |
| Prop., gauge-invariant vector mass terms | `no_proca`, `higgs_vector_mass` |
| Prop., stationary defect–trace coupling and scalar exchange | `trace_coupling`, `channel_decomposition` |

## Paper IV (third block): generational spectra, gauge structures, thermodynamics and compact objects

Modules `QEG/PaperIV/Generations.lean`, `QEG/PaperIV/Thermo.lean`, `QEG/PaperIV/Compact.lean`.

| Paper IV | Lean |
|---|---|
| Prop., isotropic incidence trace | `incidence_trace`, `transverse_trace` |
| Lemma, continuous positive character on a lifted path | `positive_character` |
| Lemma, rank-one boundary Cayley transfer | `cayley_transfer` |
| Lemma, constitutive polarity | `constitutive_polarity` |
| Lemma, Cayley node transfer (closed form) | `node_transfer` |
| Lemma, frame change of interface comparisons | `face_frame` |
| Prop., composite doublet of a nowhere-vanishing triplet (local) | `hopf_section`, `doublet_norm` |
| Thm., vector mass matrix of the stationary doublet | `ew_mass_form`, `ew_neutral` |
| Thm., hypercharges fixed by Dirac pairings and anomaly freedom | `hypercharges` |
| Prop., defect masses and Yukawa matrices (unitarity of mixing) | `mixing_unitary` |
| Prop., natural-volume trace and temperature source | `natural_volume_covector` |
| Thm., oscillatory memory of a finite eliminated block | `memory_selfadjoint` |
| Thm., telegrapher equation of the absorbing trace channel | `telegrapher_roots`, `telegrapher_decay`, `telegrapher_phase_speed` |
| Thm., Planck, Stefan–Boltzmann and Wien laws | `moment_three`, `bose_series`, `bose_integral`, `stefan_boltzmann`, `wien_condition` |
| Thm., Unruh temperature (zero-point identity) | `unruh_zero_point` |
| Prop., horizon entropy (area law) | `horizon_entropy` |
| Thm., Schwarzschild boundary identities | `schwarzschild_identities` |
| Thm., unique minimum of the fixed-charge radial energy | `cavE`, `cavity_derivs`, `cavity_convex`, `cavity_stationary_exists`, `cavity_minimum` |
| Prop., yield radius and stationary charge scaling | `yield_radius`, `yield_stationary`, `yield_unique_root`, `yield_bounds`, `yield_density_scaling` |
| Thm., two-reservoir compliance law | `compliance_split`, `compliance_ratio`, `compliance_profile` |
| Thm., regular static metric (core, curvature profile, horizons, thermodynamics) | `regular_core`, `regular_curvature_profile`, `horizon_cubic_shift`, `horizons_none`, `horizons_extremal`, `horizons_two`, `regular_surface_gravity`, `regular_horizon_thermo` |
| Cor., first-law residue at fixed shape; Cor., one shape coordinate | `regular_horizon_thermo` |
| Prop., energy conditions | `regular_energy_conditions` |
| Thm., photon sphere (defining equation) | `photon_sphere` |
| Prop., core constitutive characters (rational form) | `core_character` |
| Prop., trace and amplitude weights of the eight-sector representation | `partition_weights` |
| Thm., electroweak couplings from the core masses (bijection) | `ewFwd`, `ewInv`, `ew_matching_left`, `ew_matching_right` |

## Paper IV (fourth block): series in the fine-structure coupling and the Supplemental Material

Modules `QEG/PaperIV/Series.lean`, `QEG/PaperIV/Supplement.lean`.

| Paper IV | Lean |
|---|---|
| Expansion toolkit (`O(α³)` calculus) | `bigO_cube_of_eq`, `sqrt_expansion`, `mul_expansion`, `exp_expansion`, `frac_identity`, `pow_bigO`, `log_expansion`, `log_comp`, `lin_bigO` |
| Lemma, Cayley node transfer (series) | `node_series` |
| Prop., core and Cayley interface characters | `FZ_series`, `FZinv_series`, `interface_characters` |
| Thm., muon/electron return ratio | `muon_ratio_series` |
| Cor., logarithmic form of the charged-family ratios | `muon_log_series`, `tau_log_series` |
| Prop., core constitutive characters | `coreR`, `core_characters_exact` |
| Thm., core weak-boson characters and mixing angle | `zw_dressing`, `core_mixing_angle`, `sw2_series` |
| Thm., scalar-to-`Z` character ratio | `higgs_character`, `higgs_ratio` |
| Supp. Thm., one-mode symplectic frequency | `symplectic_frequency`, `symplectic_energy_ratio` |
| Supp. Prop., stored Riesz energy of an orthonormal source frame | `riesz_frame` |
| Supp. Lemma, projective self-return average on the electron incidence block | `electron_mean` |
| Supp. Lemma, rigidity of a positive Hessian-isometric return | `return_rigidity` |
| Supp. Thm., second-order weight of a rank-one unit return (i) | `unit_return_weights` |
| Supp. Lemma, matrix mass gap at infinity (symbol) | `vortex_symbol` |
| Supp. Prop., scalar-port triplet coefficient | `triplet_scalar_port`, `triplet_port_sign` |
| Supp. Prop., adjoint mass pattern of a triplet expectation | `triplet_gauge_masses`, `shear_plane_no_triplet` |
| Supp. Prop., two-zone surrogate; Cor., radius–tension identity | `tube_surrogate` |
| Supp. Prop., affine compression (expansion) | `affine_compression` |
| Supp. Prop., a convex trace–shear family (i) | `second_deriv_quartic`, `convex_trace_shear` |
| Supp. Prop., stationary value and Hessian as separate data | `stationary_value_shift` |
| Supp. Prop., upper electric-shell trace | `upper_shell_trace` |
| Supp. Lemma, groupoid holonomy of returned edges | `hol`, `hol_frame` |
| Supp. Prop., Haar zero mode of the primitive cell energy | `haar_cell` |
| Supp. Prop., unique lowest-bidegree rational profile | `minimal_rational_profile` |
| Supp. Prop., decomposition of the residual of a truncated character | `truncation_residual` |
| Supp. Lemma, rigidity of the deviatoric projector | `deviatoric_rigidity` |
| Supp. Lemma, exterior fraction of a spherical storage | `exterior_fraction` |

## Paper IV (fifth block): Supplemental Material, second part

Module `QEG/PaperIV/Supplement2.lean`.

| Paper IV | Lean |
|---|---|
| Supp. Thm., stationary-energy curvature after elimination (Schur correction) | `stationary_schur` |
| Supp. Cor., reducing modes and two-mode dynamical elimination | `two_mode_elimination`, `frequency_quotient` |
| Supp. Prop., first-order frequency derivative | `eigen_first_order`, `log_frequency_slope` |
| Supp. Cor., second-order return condition for a canonical muon mode | `inv_expansion`, `sqrt_expansion'`, `muon_second_gate`, `muon_gate_fixed_action` |
| Supp. Thm., longitudinal projector identity (stiffness slope) | `interface_K_derivative` |
| Supp. Cor., aligned bound mode | `aligned_mode`, `interface_characters` |
| Supp. Cor., electron normalization in the relative coefficients | `coeff_unique`, `electron_normalization` |
| Supp. Prop., overlap algebra and spectral index | `overlap_gw` |
| Supp. Cor., affine scalar-port curvature at anisotropic points | `anisotropic_shear_curvature`, `anisotropic_sign` |
| Supp. Prop., source projections for a mixed two-scalar exchange | `channel_decomposition` |
| Supp. Cor., primitive action and the action of a marked mode | `marked_action` |
| Supp. Prop., stationary-state counts as global data | `stationary_counts` |
| Supp. Prop., primitive director and the electric upper shell | `director_weight`, `director_resolvent` |
| Supp. Prop., common centre of the matter representations | `common_centre` |
| Supp. Cor., Legendre, Maxwell and Gibbs–Duhem relations (Euler relation) | `euler_homogeneous` |

## Paper IV (sixth block): shared infrastructure — isotropic averages, matrix functions, certified numbers

Modules `QEG/PaperIV/Isotropy.lean`, `QEG/PaperIV/MatrixFunctions.lean`, `QEG/PaperIV/Numerics.lean`.

| Paper IV | Lean |
|---|---|
| Orientation average on `S²` (moments `⟨nᵢnⱼ⟩ = δᵢⱼ/3`, `⟨nᵢ⁴⟩ = 1/5`) | `sphAvg`, `sph_second`, `sph_fourth`, `sphAvg_sub`, `sphAvg_add`, `sphAvg_const_mul` |
| Lemma, isotropic transverse retention | `transverse_retention`, `retention_trace` |
| Prop., localization weight of the isotropic closure | `localization_weight` |
| Thm., Planck, Stefan–Boltzmann and Wien laws (flux, mode count, Wien's constant) | `hemisphere_flux`, `mode_count`, `wien_root_unique`, `wien_constant` |
| Thm., core weak-boson characters and mixing angle (value) | `sw2_value`, `electroweak_from_substrate` |
| Thm., scalar-to-`Z` character ratio (value) | `higgs_value`, `electroweak_from_substrate` |
| Thm., electroweak couplings from the core masses (values) | `electroweak_values`, `couplings_from_substrate` |
| Supp. Prop., affine compression and the isochoric exponential path | `det_exp_symm`, `exp_path_isochoric`, `affine_strict_compression`, `exp_affine_paths` |
| Supp. Prop., spectral-gap denominators (second-order coefficient) | `second_order_eigenvalue`, `lowest_mode_mixing_sign`, `half_slope` |
| Supp. Prop., primitive director (isotropic mean and extremes) | `director_isotropic_mean`, `director_extremes` |
| Prop., complete isotropic scalar invariants | `tf_invariants`, `power_sums_of_invariants`, `newton_three`, `eigen_multiset`, `symmetric_factor`, `factor_through_invariants`, `reversal_invariants`, `volume_invariant` |
| Supp. Thm., longitudinal projector identity for the frequency slope | `projector_slope` |
| Supp. Cor., affine scalar-port curvature at anisotropic points (positivity) | `affine_port_positive` |
| Thm., photon sphere and shadow of the regular metric (outer root, extremal values) | `photon_outer_root`, `photon_endpoint` |
| Prop., Yukawa cross-energy and the regulated point-source limit | `selfE_scaling`, `tendsto_selfE`, `coulomb_self_pos`, `yukawa_fundamental_solution`, `yukawa_potential_weak`, `yukawa_helmholtz`, `point_source_limit`, `yukawa_point_source`, `yukawa_tail` |
| Prop., stationary defect–trace coupling and scalar exchange (spatial Yukawa kernels) | `yukawa_fundamental_solution_at`, `yukawa_potential_weak`, `yukawa_symbol` |
| Supp. Prop., source projections for a mixed two-scalar exchange (spatial transform) | `yukawa_potential_weak`, `yukawa_symbol` |
| Thm., photon sphere and shadow (series and monotonicity of the root) | `photon_series`, `shadow_series`, `photon_root_anti` |
| Thm., photon sphere and shadow (analytic branch, decreasing `b(u)`, range of `Δ`) | `photon_branch_analytic`, `shadow_anti`, `shadow_b_eq`, `shadow_range` (module `ShadowRange`) |
| Prop., horizon and shadow ranges of the regular metric | `eta_ext_value`, `shadow_range`, `shadow_anti` |
| Prop., values of the muon ratio | `muon_ratio_value`, `exp_cubic`, `rho_half_cubic`, `muon_bracket_cubic`, `muon_closed_value` |
| Prop., value of the tau ratio | `tau_ratio_value` |
| Cor., positive charged potential has the unique vacuum `Y = 0` | `charged_vacuum_unique`, `vacuum_circle` (module `ChargedVacuum`) |
| Prop., prescribed norm as charge of a co-rotating condensate | `corotating`, `charge_strictMono` |
| Lemma, phase charge and amplitude norm (partial: conservation, norm equation, constant-norm rotor) | `phase_moment_conserved`, `norm_second_derivative`, `constant_norm_rotor` |
| Prop., conservation of fine-grained entropy in a closed finite realization | `vnEntropy_eq`, `vnEntropy_unitary_conj`, `entropy_conserved` (module `SpectralCalculus`) |
| Lemma, compact return invariant under volume scaling | `matLog_smul`, `compactReturn_scale`, `logdet_scale` |
| Prop., critical charged defect (`λ_AH = 1` from the static reflexive return) | `Vortex.CriticalData.critical_from_static_return`, `rieszMag_min`, `portRead_min`, `ofStaticReturn` (module `CriticalVortex`) |
| Thm., Bogomolny bound, factorization and spectrum (partial: (i); second variation; intertwining) | `Vortex.CriticalData.bogomolny_bound`, `second_variation`; `QEG.Cited.AHField.bogomolny_identity`, `bogomolny_bound`, `second_variation`, `hessian_form`, `intertwining` |
| Thm., existence and stability of the critical vortex (cited: Taubes, Jaffe–Taubes, Weinberg) | `Vortex.CriticalData.critical_vortex`, `critical_points_bogomolny`, `zero_modes_dim`, `zeroModes_scale` |
| Cor., charge conjugation | `Vortex.CriticalData.charge_conjugation_vortex`, `QEG.Cited.AHField.conj_bogomolny`, `conj_fluxQuantized` |
| Cor., the shape mode lies in the unit-flux class | `Vortex.CriticalData.flux_constant_path`, `QEG.Cited.AHField.flux_constant`; `ShapeMode.amplitude_limit`, `perturbed_lift`, `winding_stable`, `circulation_limit` (module `ShapeModeClass`) |
| Prop., charge-one connection and limiting flux | `LimitingFlux.flux_finite`, `covariant_bound`, `defect_of_covariant`, `flux_limit` (module `LimitingFlux`) |
| Thm., fixed-norm recovery of the critical vortex (partial: total deficit, norm-restoring scale) | `LimitingFlux.deficit_normalized`, `deficit_normalized_minus`, `total_deficit`, `norm_scale_unique` |
| Thm., nonempty conserved charged sectors on the cube ((i); (ii) gap from a simple ground state; (iii)) | `CubeGauss.incidence`, `gauss`, `boundary_boundary`, `gauss_sum_zero`, `gauss_treeFlow`, `sector_nonempty_iff`, `path_norm`, `path_energy`, `real_flux_zero`, `electric_shift`, `charged_bound`, `sector_gap` (module `CubeGauss`), `QEG.Cited.PerronFrobeniusGround` |
| Thm., scalar storage port and marked incidence Gram | `StoragePort.D`, `B`, `DB`, `B_perp_ker`, `min_norm`, `stored_energy`, `gram`, `gram_rank_le_one`, `frame_rank` (module `StoragePort`), `transverse_trace` |
| Prop., primitive one-generation census; Lemma, spinorial block of the lepton charge | `GenerationCensus.pairing_square`, `Census`, `Admissible`, `rank`, `census_minimal`, `lepton_block`, `odd_physical_zero`, `rotation_on_vertex`, `no_mixed_vertex` (module `GenerationCensus`) |
| Prop., weights and characters of the massive transport branch; Remark, weight types of the weak bosons | `MassiveBranch.parity`, `PiW`, `parity_trace`, `PiW_idem`, `etaW`, `neutral_amplitude`, `mass_ratio_sq`, `ratio_values`, `weight_types_selected`, `interchanged`, `scalar_weight` (module `MassiveBranch`) |
| Supp. Prop., first-order electron coefficient; Supp. Thm., second-order electron boundary moment; Supp. Prop., order-zero energy of the ground closure; Supp. Cor., electron–action relation | `ElectronSector.envelope`, `pair_invariant`, `pair_counts`, `second_coefficient`, `electron_envelope`, `shape_factor`, `coulomb_fraction`, `incidence_sum`, `excluded_readings`, `action_relation` (module `ElectronSector`), `Supplement.electron_mean`, `return_rigidity` |
| Supp. Props., mass data of the primitive neutral descendant and unit-character correction | `NeutralDescendant.invariant_projector`, `neutrino_mass`, `neutral_alternatives` (module `NeutralDescendant`) |
| Supp. Prop., orbit, Hamiltonian and exchange data of the nucleonic cavity; Supp. Thm., upper-shell evaluation of the cavity coefficient; Supp. Prop., order-zero cavity scale; Supp. Cor., cavity scale and neutron evaluation | `NucleonCavity.orbit_character`, `mixed_terms`, `cubic_characters`, `shell_pullback`, `q3_expansion`, `gamma_reduction`, `gamma_canonical`, `cavity_dressing`, `cavity_scale`, `haar_mean`, `scale_alternatives`, `nucleon_electron_ratio` (module `NucleonCavity`), `positive_character`, `upper_shell_trace` |
| Supp. Prop., single-mode upper-shell exchange of an axial core; Supp. Prop., returned depth of the localized support | `NucleonCavity.stabilizer_multiplicities`, `q3_single_mode`, `axial_half`, `cubic_invariant`, `cubic_mean_zero`, `cubic_axis_value`, `depth_cancels` |
| Supp. Prop., residual projections of the nucleonic cavity; Supp. Prop., light-flavour expansions; Supp. Props., static isostasy and isostatic size hierarchy; Supp. Cor., electroweak core values on the nucleon scale | `LightFlavour.cell_stiffness`, `cell_dimensions`, `stiffness_amplitude`, `down_mass`, `stiffness_alternatives`, `weight_alternatives`, `leading_ratio`, `impedance_inverse`, `ratio_coefficients`, `core_pressure`, `equal_pressure`, `isostatic_ratio`, `longitudinal_compliance`, `fourth_root_slope`, `uniform_ball_msr`, `proton_core_radius`, `interchanged_ratio`, `nucleon_scale` (module `LightFlavour`), `det_exp_symm`, `exterior_fraction` |
| Prop., mixed metric–phase response of the Maxwell action | `MixedMetric.raise`, `triple`, `raise_deriv`, `christoffel_free`, `conformal_bracket`, `raise_zero` (module `MixedMetric`) |
| Thm., the finite-strain comparison chart; Prop., refinement chart and the finite-strain record; Thm., stored quartic of the generated record at finite strain (log chart) | `LogStrain.refinement_semigroup`, `semigroup_exp`, `homline_conj`, `strain`, `strain_line`, `strain_exp`, `strain_of_exp`, `strain_symm`, `chart_unique`, `Qsrc`, `Qsrc_smul`, `record_line`, `quartic_line` (module `LogStrain`) |
| Prop., marked chart; Thm., reduction (Schur, quartic feedback, pencil slope); Prop., constrained Hessian and moving Riesz port; Thm., common interface (effort matching, mixed response; IFT cited); Cor., asymptotic values and contractibility; Thm., source record, tensorial occupancy and TT amplitude | `EnergyReduction.trace_powers`, `det_cocycle`, `marked_chart`, `port_derivative_sign`, `complete_square`, `quartic_feedback`, `pencil_slope`, `constrained_hessian`, `port_first`, `port_second`, `fixed_port`, `effort_matching`, `mixed_response`, `port_density_pos`, `density_contracts`, `equal_record`, `invariant_scalar`, `no_tensorial_occupancy`, `tt_amplitude` (module `EnergyReduction`) |
| Prop., tangent space and constrained second variation on the prescribed-norm shell ((i) via `constrained_hessian`, (ii)) | `NormShell.shell_multiplier`, `potential_second`, `phase_zero_mode` (module `NormShell`) |
| Lemma, quartic coefficient of the stored energy on the stationary tangent; Thm., charged jet of the stationary reduced energy ((i) parity, independence and sign); Lemma, common cone of the charged plane; Prop., Abelian–Higgs form (storage part) | `ChargedJet.moving_quartic`, `weight_intertwiner`, `even_reduced`, `feedback_sign`, `common_cone`, `plane_storage` (module `ChargedJet`) |
| Thm., characteristic classes and Pin structures of the triplet bundle; Cor., consistency with the charged-plane monodromy | `TripletClasses.triplet_sw`, `pin_minus`, `a_sq_ne_zero`, `pin_count`, `plane_inverse`, `plane_classes` (module `TripletClasses`) |
| Thm., vacuum angle of the carrier; Thm., compact dual of the rank-three comparison algebra; Thm., central cocycle criterion for the weak quotient | `GaugeAlgebra.frame_change_trace`, `rest_energy_trace`, `hypercharge_axial`, `axial_phase_zero`, `ckm_compatible`, `su_decomposition`, `u2_cocycle`, `u2_kernel` (module `GaugeAlgebra`) |
| Prop., retarded Rayleigh coefficient; Prop., absorbing scalar eigenchannel of the trace; Thm., energy dissipation and reservoir entropy production; Cor., thermal and gravitational couplings; Prop., single elimination of the returned cochain | `ThermalChannel.ohmic_coefficient`, `gap_no_friction`, `eigenchannel_range`, `hasDerivAt_dotProduct`, `hasDerivAt_mulVec`, `energy_decay`, `entropy_production`, `gravithermal`, `first_order_check`, `single_elimination` (module `ThermalChannel`) |
| Supp. Thm., dynamical Schur pencil (determinant); Supp. Lemma, disk-core lower bound; Supp. Lemma, gauge neutrality of the volume modulus | `ScalarSector.schur_pencil`, `flux_lower`, `core_energy`, `neutral_covariant` (module `ScalarSector`) |
| Supp. Prop., smooth-wall energy and the stationary radius; Supp. Lemma, a trace jump forces infinite gradient energy; Supp. Prop., equivariant sectors without mixing; Supp. Prop., curvature coefficient of a gapped triplet block | `WallAndSectors.wall_energy`, `wall_radius`, `jump_energy`, `sector_eigenvalues`, `Tgen`, `dynkin_vector`, `induced_coupling` (module `WallAndSectors`) |
| Prop., real-plane monodromy and local phase; Prop., flat characters of the director orbit; Thm., rotation multiplier of the flat characters; Prop., the three-dimensional carrier integer | `DirectorPlane.halfturn_action`, `quarterturn_action`, `monodromy_anticommutes`, `character_square`, `multiplier_null`, `antipodal_degree_three` (module `DirectorPlane`) |
| Supp. Prop., the electron return coefficient on a complete stationary state; Supp. Thm., logarithmic stationary-energy tests for the muon and tau characters; Supp. Thm., relative stationary envelope (slope, normalizations); Supp. Prop., boundary returns of the ground closure (R1) | `LeptonTests.envelope_log`, `electron_coefficient`, `electron_profile`, `muon_gate`, `tau_gate`, `tau_second_order`, `rescaling_invariant`, `relative_slope`, `zeroth_order`, `ground_closure_coefficient` (module `LeptonTests`) |
| Supp. Cor., worldsheet support of a transverse vortex zero mode; Supp. Lemma, spatial deviatoric parallelism of the projected connection (projector) | `FrameAndWorldsheet.worldsheet_mode`, `projector_parallel` (module `FrameAndWorldsheet`) |
| Supp. Lemma, electron incidence resolution and orbit measures; Prop., projected carrier-frame connection (frame change); Lemma, cube Hamiltonian (coupling); Supp. Cor., on-shell mixing angle; Supp. Prop., spectral measure of a retained memory direction (finite realization) | `IncidenceAndFrames.incidence_dim`, `uniform_mean`, `orbit_haar`, `frame_change`, `cube_coupling`, `onshell_angle`, `spectral_moments` (module `IncidenceAndFrames`), `QEG.PaperIV.ChargedFactors.invariant_weight_const` |
| Thm., identification of the polarization and regional phase lines ((ii)); Lemma, criterion for a parallel line identification; Thm., global complex structure on the director charged plane (determinant character); Thm., determinant-one comparison links ((ii) right action) | `LineIdentification.gauge_shift`, `trivializing_gauge`, `holonomy_condition`, `tensor_det_character`, `link_right_action` (module `LineIdentification`) |
| Supp. Thm., self-adjoint compact-link Hamiltonian (plaquette term); Supp. Prop., radial Hessian of the critical vortex ((i)) | `LatticeAndVortex.plaquette_nonneg`, `plaquette_gauge`, `radial_second_order`, `coupling_negative`, `gauss_projection`, `gauss_unique` (module `LatticeAndVortex`); Thm., unique fixed-charge Gauss projection (finite realization) |
| Cor., algebraic quadratic terms on the literal carrier | `Volumetric.invariant_quadratic_volumetric`, `so3_invariant_volumetric`, `orthogonal_of_special`, `fd_expand`, `conj01`, `conj12` (module `Volumetric`); `LiteralCarrier.onsite_forced` |
| Prop., primitive potential of the literal spatial carrier (forced by the principle; trace weight selected) | `LiteralCarrier.OnSite`, `physical_invariant`, `onsite_forced`, `TraceData`, `TraceCandidate`, `trace_weight_selected`, `onsite_weight_forced`, `Vlit`, `pure_trace`, `ray`, `hessian_origin`, `hessian_traceless` (module `LiteralCarrier`) |
| Lemma, sequential and averaged orbit measures; Prop., forced reading of a marked construction (P1–P5); Prop., return factors of the charged constructions (C1–C5) | `MarkedReading.sequential_composition`, `normalized_mean_invariant`, `single_insertion_weight`, `primitive_ladder`, `polarity`, `traversal_selected`, `cayley`, `hasDerivAt_sqrt_cayley`, `node_impedance` (module `MarkedReading`); `ChargedFactors.invariant_weight_const`, `unit_weight_forced`, `unit_incidence_forced`, `self_return_weight`, `no_transported_factor`, `legendre_quadratic`, `localization_weight`, `closed_return`, `terminal_return`, `muon_from_factors`, `tau_from_factors` (module `ChargedFactors`) |
| Thm., norm deficit of a critical vortex; Thm., vacuum masses and global Bogomolny completion (multiplier term) | `LimitingFlux.deficit_normalized`, `total_deficit`; `VortexEnergy.augmented_split`, `multiplier_shift`, `quartic_relative`, `quartic_multiplier`, `quartic_vortex_energy`, `norm_below` (module `VortexEnergy`), `QEG.Cited.JaffeTaubesSubunit` |
| Thm., generalized masses of a reducing block (partial) | `GeneralizedMasses.generalized_det`, `generalized_eigen_iff`, `mass_psd_iff`, `coordinate_invariance` (module `GeneralizedMasses`), `green_lap_Ym` |
| Prop., one energy for all state classes | `OneEnergy.stationary_rescale`, `ratio_rescale` (module `OneEnergy`) |
| Lemma, phase charge and amplitude norm (converse: the rotor by ODE uniqueness) | `autonomous_unique`, `rotorField`, `rotorField_contDiff`, `rotor_of_initial` (module `RotorUniqueness`) |
| Thm., existence and stability: exponential approach and translation modes (`n = 1`) | `Vortex.CriticalData.vortex_decay`, `translation_modes_span`; `QEG.Cited.AHField.transModes_linBogomolny`, `transModes_mem`, `transModes_span` |

## Paper V: certified values from the shared infrastructure

Module `QEG/PaperV/Certified.lean`.

| Paper V | Lean |
|---|---|
| Thm., Planck spectrum and Stefan–Boltzmann flux on the QEG Maxwell state | `planck_nu_sigma`, `QEG.PaperIV.mode_count`, `QEG.PaperIV.hemisphere_flux`, `QEG.PaperIV.wien_constant` |
| Supp. Prop., SI representative of the causal cell (`ħ_loc`, `ħ_ch`) | `log_one_add_sqrt5`, `localized_actions`, `localized_actions_substrate` |
| Prop., cosmological vacuum-density and packing-coordinate checks | `rho_vac_value`, `log_one_add_sqrt5`, `localized_actions` |
| Supp. Cor., shear Hessian and cosmological curvature (`16πGc`) | `b_lambda_value` |
| Supp. Thm., exact Walsh diagonalization and quadratic character gap | `character_gap`, `walsh_shells` |
| Supp. Thm., self-adjoint fixed-connectivity dynamics (finite realization, (iv)) | `direct_sum_hermitian` |
| Supp. Thm., exact Lorentzian finite-resolution evolution (finite realization) | `moves_hermitian`, `evo_add`, `evo_unitary`, `evo_neg`, `duhamel` |
| Thm., uniform causal locality (Lieb–Robinson, cited) | `uniform_causal_locality`, `FiniteRange`, `QEG.Cited.QLS.uniformlyQuasilocal_of_finiteRange` (module `Quasilocality`) |
| Prop., thermodynamic real-time limit; Supp. Lemma, quasilocal thermodynamic-limit input | `thermodynamic_real_time_limit` |
| Supp. Thm., self-adjoint fixed-connectivity dynamics ((i)–(ii), Friedrichs cited) | `fixed_connectivity_selfadjoint`, `QEG.Cited.symmetric_semibounded_of_kinetic` (module `OperatorDynamics`) |
| Supp. Thm., exact Lorentzian evolution ((i)–(iii), Kato–Rellich and Stone cited) | `lorentzian_evolution`, `QEG.Cited.moves_selfAdjoint`, `orientation_reversal` |
| Prop., quasilocality and the generated-operator bound (partial) | `resolvent_series`, `animal_weighted_summable` |
| Supp. Prop., exact kinetic floor and first eliminated gap | `kinetic_floor`, `fast_frequency_floor`, `eliminated_gap` (module `FastGap`), `si_cell_representative` |
| Supp. Cor., finite Einstein-pole data | `einstein_pole_data`, `einstein_pole_gap`, `QEG.TT.finrank_traceless` |
| Supp. Cor., linearized one-step Jacobian (partial: triangular spectrum and Gaussian diagonal) | `triangular_jacobian`, `gaussian_diagonal`, `engineering_factor` |
| Supp. Thm., explicit first-block relative-form bound | `RelativeForm.quartic_decomposition`, `quartic_remainder_bound`, `retained_lower`, `slow_moments`, `relative_form_bound` (module `RelativeForm`), `QEG.Gravity.Mixing.BN` |
| Supp. Cor., first-block spectral closure | `kinetic_floor`, `fast_frequency_floor`, `RelativeForm.relative_form_bound` |
| Supp. Cor., concrete QEG margin (`B₀`, `B₁`, `B_{10⁶}`, window `N ≤ 9·10⁸⁸`) | `WindowMargin.BN_scale`, `B0_sharp`, `window_margin` (module `WindowMargin`), `QEG.Gravity.CarrierInputs.B0_range` |
| Supp. Cor., open fixed-connectivity Einstein basin; Thm., open Einstein basin and shear–curvature matching | `RelativeForm.strict_persist`, `open_einstein_basin`, `floor_gap_continuous`; `QEG.Gravity.Master.master_flow_v3`; `b_lambda_value` |
| Supp. Prop., compact block of the cube ((i)–(iii); Perron–Frobenius cited) | `CubeBlock.boundary_gram`, `closed_surface`, `sixth_face`, `hoppings_generate`, `ground_even`, `ground_state_even` (module `CubeBlock`), `QEG.Gravity.octahedron_spectrum` |
| Supp. Prop., UV validation of the scalar remainder (partial) | `QEG.Gravity.Feshbach.feshbach_higher_order`, `QEG.Gravity.RemainderTransfer.eta3_carrier`, `moment_carrier`, `alpha_remainder_carrier` |
| Supp. Cor., numerical margin at the carrier point (certified bounds); RG closure | `QEG.Gravity.small_cell_margin`, `scale_range_margin`, `QEG.Gravity.Master.master_carrier_point`, `master_flow_v3`, `QEG.Gravity.DirectStability.block_commute` |
| Prop., quasilocality and the generated-operator bound (transition counting, insertion sum) | `TransitionCount.reach_card_le`, `transitions_ge`, `slot_count`, `insertion_sum`, `generated_bound` (module `TransitionCount`) |
| Supp. Thm., exact two-step Gaussian composition (constraint invariance) | `ConstraintInvariance.inv_commute`, `block_step_invariant`, `two_step_invariant` (module `ConstraintInvariance`), `two_step_composition` |
| Supp. Prop., pole conditions (higher-order part `|r_{A,n}| < 3.1·10⁻⁹⁰`) | `WindowMargin.higher_order_part` |
| Prop., strength of the connectivity moves; Prop., connectivity moves of the cogenesis ((i), (iii)) | `MoveStrength.strength`, `strength_selected`, `strength_ne_zero`, `multi_record_suppressed`, `multi_record_small`, `record_value`, `photon_pair`, `record_ne_photon_pair`, `unit_quantum` (module `MoveStrength`), `QEG.PaperIV.ChargedFactors.unit_incidence_forced` |
| Thm., rank of the glued carrier amplitude | `Gluing.rank_mul_injective_left`, `glued_rank` (module `Gluing`) |
| Prop., activation as passive readout; Prop., activated growth (i); Prop., expansion rate of the carrier; Prop., predicted expansion rate; Prop., evaluated memory pole (i) | `Activation.muCoh`, `readout_window`, `negative_excluded`, `unnormalized_excluded`, `growth_coupling`, `expansion_rate`, `matter_term`, `chi_squares`, `memory_pole`, `memory_frequency`, `memory_frequency_value` (module `Activation`) |
| Supp. Prop., scalar port of the saturating channel; Supp. Thm., intrinsic action element and correlated mass descendants | `ActionDescendants.chart_invariance`, `electron_relation`, `cavity_relation`, `descendant_ratio`, `port_norm`, `localized_coupling`, `quartic_coupling` (module `ActionDescendants`), `QEG.PaperIV.ElectronSector.action_relation`, `QEG.PaperIV.NucleonCavity.cavity_scale` |
| Supp. Cor., oriented fine-structure amplitude of one primitive record | `RecordAmplitude.transl`, `delta`, `readout_unique`, `pure_sector`, `endpoint_group_card`, `record_amplitude` (module `RecordAmplitude`) |
| Supp. Thm., fixed principal Hamiltonian and exact homogeneous primitive potential; Supp. Prop., kernel composition and no overcounting; Supp. Prop., structural entanglement and no-signalling | `PrincipalHamiltonian.onsite_term`, `incidence_coefficient`, `homogeneous_potential`, `transfer_semigroup`, `kernel_gluing`, `no_signalling` (module `PrincipalHamiltonian`), `QEG.PaperIV.LiteralCarrier.onsite_weight_forced` |
| Supp. Prop., two-step first-order nonlinear domain; Supp. Prop., resolution check on the exact block-map domain; Prop., transition radius of the flux reading (kernel); Supp. Thm., common resolvent for scale-dependent scalar gravity; Supp. Thm., factorization of the particle and preparation observables ((iii)) | `BlockFlow.two_step`, `pole_invariant`, `shear_scale_vanishes`, `separation_density`, `common_resolvent`, `ratio_invariant` (module `BlockFlow`) |
| Supp. Prop., uniform retained–fast Hessian bound; Supp. Thm., inner Hessian admissibility region; Supp. Prop., relational determinant; Supp. Cor., joint linear-cosmology response (bound); Supp. Thm., dynamically induced retained quotient (Feshbach block) | `Admissibility.two_cell_quartic`, `quadratic_part_bound`, `admissibility`, `relative_determinant`, `passive_bound`, `feshbach_retained` (module `Admissibility`) |
| Thm., spectral form of the finite-cell self-energy | `FiniteSelfEnergy.resolvent_sum`, `selfenergy_spectral`, `residue_symmetric`, `selfenergy_symmetric` (module `FiniteSelfEnergy`) |
| Thm., covariant propagation of the constitutive coordinates; Cor., cubic-order diagnostics (algebraic part) | `ConstitutiveCovariance.cOf`, `epsOf`, `KeOf`, `maxwell_syzygies`, `character_diagonal`, `gravity_from_Ke` (module `ConstitutiveCovariance`) |
| Cor., energetic robustness without a chosen packing potential | `Icosahedron.vert`, `d2`, `three_distances`, `on_sphere`, `golden` (module `Icosahedron`) |
| Supp. Prop., unit comparison weights | `UnitWeights.carrier_weights`, `record_weights`, `kappa_ray`, `kappa_unit_iff`, `volume_term_second`, `record_ne_volume` (module `UnitWeights`), `QEG.PaperIV.LiteralCarrier.onsite_forced` |
| Supp. Thm., single-carrier invariance of the fine-structure return | `QEG.Gravity.Alpha.atlas_multiplicities`, `QEG.Gravity.Alpha.source_ray`, `QEG.Gravity.QuarticBeta.beta_trace`, `tt_in_spatial_traceless`, `QEG.Gravity.Alpha.alpha_from_atlas` |

## Papers IV and V on the one substrate

| Statement | Lean |
|---|---|
| Master theorem of Papers IV and V at every stage of the one substrate | `QEG.Principle.later_papers_master` |
| (P1) unit weights; primitive on-site potential; one-generation census; principal on-site term; unit quantum | `qeg_unit_incidence`, `qeg_onsite_weight`, `qeg_census`, `qeg_onsite_term`, `qeg_unit_quantum` |
| Physical spatial tensors are scalar; no tensorial occupancy; invariant projectors | `Tens3`, `qeg_rotation_stage`, `qeg_tensor_scalar`, `qeg_no_tensorial_occupancy`, `qeg_invariant_projector` |
| Pair grade of the record | `qeg_record_quadratic` |
| Refinement semigroup and logarithmic chart from the selector clause | `refinement_of_selector`, `log_chart_of_selector` |
| Symmetric Hessian supplied by the principle and its consumers | `form_matrix`, `qeg_hessian_matrix`, `qeg_energy_decay`, `qeg_gauss_projection` |
| Hessian on any finite index set; retained–eliminated blocks | `form_matrix_idx`, `qeg_hessian_idx`, `qeg_hessian_blocks`, `symm_inverse` |
| Energy reduction on the principle's Hessian (Schur elimination, quartic feedback, pencil slope, single elimination) | `qeg_energy_reduction` |
| Feedback sign on the stable branch | `qeg_feedback_sign` |
| Determinant factorization and Feshbach reconstruction | `qeg_feshbach` |
| Sourced-energy minimum, two-source interaction, `det exp = exp tr`, symmetric Feshbach complement | `qeg_carrier_responses` |
| Derived α and its window; side conditions | `alphaQEG`, `alphaQEG_window`, `alphaQEG_pos`, `alphaQEG_lt`, `alphaQEG_sq_small`, `alphaQEG_seven`, `record_unit_interval` |
| α-dependent results of Papers IV and V at the derived α | `qeg_charged_factors`, `qeg_terminal_return`, `qeg_electron`, `qeg_nucleon_electron`, `qeg_light_flavour`, `qeg_tau_gate`, `qeg_core_readings`, `qeg_ew_matching`, `qeg_neutral`, `qeg_move_strength`, `qeg_action_descendants`, `qeg_dark_sector` |

| Spectral and stability consumers of the Hessian (generalized masses, `log det exp`, first-order eigenvalue, stationary Schur value, affine port, self-energy residues) | `qeg_hessian_spectral` |
| Completed square and pencil transpose on the blocks of the Hessian | `qeg_hessian_block_square` |
| Spatial Hessian: triplet structure and scalar under two quarter turns | `qeg_spatial_hessian` |
| Riesz frame of the Hessian | `qeg_riesz_frame` |
| Relative form and quartic decomposition | `matForm`, `matForm_symm`, `qeg_relative_form` |
| Constraint invariance of the block step; even ground state | `qeg_block_symmetries` |
| Unitary evolution and conserved entropy generated by the Hessian | `isHermitian_ofReal`, `qeg_hessian_evolution` |
| Lepton ratio windows, core characters and kinetic floor at the derived α | `qeg_lepton_ratio_values`, `qeg_core_characters`, `qeg_kinetic_floor` |
| Quartic coupling and carrier coupling read from α; window margin | `lambdaQEG`, `gammaQEG`, `lambdaQEG_window`, `gammaQEG_window`, `qeg_window_margin` |
| Gravitational unit of the carrier; positivity of `λ`, `γ₄`, `ν` | `nuQEG`, `nuQEG_window`, `nuQEG_pos`, `lambdaQEG_pos`, `gammaQEG_pos` |
| Quartic potential at `λ`: coercivity, shear identifiability, Hessian floors | `qeg_quartic_coupling` |
| Block flow at `γ₄`: limit, pole tuning, compensated bounds; two-step map and shear scale | `qeg_carrier_flow`, `qeg_block_step` |
| Mixing factor from the window margin | `qeg_mixing_from_window` |
| Einstein pole at `ν` | `qeg_einstein_pole` |
| Hypercharges from the one substrate (closure `1`, trivial axial character, `Y_ν = 0`) | `qeg_neutral_hypercharge` |

The module-by-module map of the chains is `CHAINS.md`.

## Paper IV: completed statements (batch 1)

| Statement | Lean |
|---|---|
| Prop. `prop:qegIVfullMarkedHessian`(i): second-order chain rule | `QEG.PaperIV.Partials.second_variation` |
| Lemma `lem:chargedstorage`: affine chart `q = ½|Y|² + (5/32)|Y|⁴ + O(|Y|⁶)`, `W = (c₄/4)|Y|⁴ + (5c₄/32)|Y|⁶ + O(|Y|⁸)` | `qAff`, `qAff_series`, `wAff_series`, `affLog_exp`, `Qsrc_affLog`, `Qsrc_conj` |
| Prop. `prop:qegIVmarkedplanequadratic`: `f(I₁) = f(I₁*) − ¼f'(I₁*)|Y|² + O(|Y|⁴)` | `taylor_two`, `trace_restriction` |
| Prop. `prop:thermalchannel`: scalar isotypic space `ℝ(u*)² ⊕ ℝγ`, natural-volume covector | `scalar_isotypic`, `volume_covector_line` |
| Prop. `prop:qegIVyukawa`: `M_A = (v/√2)Y_A` | `chiral_block_zero`, `yukawa_mass`, `yukawa_mass_basis` |
| Thm. `thm:hypercharges`: neutrality of `ν_R` from the neutral descendant | `closure_axial_fixed`, `neutral_descendant_hypercharge`, `QEG.Principle.qeg_neutral_hypercharge` |
| Supp. Thm. `thm:s10stationaryschur`: `E*'' = E_αα − ⟨E_qα, H⁻¹E_qα⟩` | `second_variation`, `stationary_second` |
| Supp. Thm. `thm:qegIVv26symplecticdet`: action as area, `E = ωJ` | `action_as_area` (cites `QEG.Cited.EllipseArea`) |
| Supp. Thm. `thm:qegIVv28unitenergygate`(ii): gate weight `w_x ∈ [0, 1]` | `gate_weight` |
| Supp. Cor. `cor:qegIVrecordlegendre`: Maxwell, Euler, Gibbs–Duhem | `record_maxwell`, `record_euler`, `record_gibbs_duhem` |
| Supp. Prop. `prop:s13minimalrational`: `deg N = deg D ≥ 3` | `profile_degree` |

## Paper IV: completed statements (batch 2)

| Statement | Lean |
|---|---|
| Thm. `thm:geometricmass`(ii): `−f'(I₁(t))/k₃ = (c₂/k₃)t² tr A² + O(t³)` | `det_one_add_traceless`, `trace_affine_series`, `scalar_port_coefficient` |
| Thm. `thm:telegrapher`: diffusive and fast branches | `telegrapher_branches` |
| Thm. `thm:recoverednoblockfriction`: rational spectral form, PSD residues | `memory_spectral_form` |
| Thm. `thm:massmatrix`: principal part with the carrier null cone; reduced blocks | `null_cone_proportional`, `affine_pencil` |
| Thm. `thm:qegIVv45twoChartMaxwell`(iii): flux `2πn` and `2πħn/q*` | `vortex_flux_charts` |
| Prop. `prop:qegIVv43gaussInterface`: weak form, stationary value, minimizer | `gauss_variational` |
| Prop. `prop:unscreened`: `liminf T/log L ≥ πκv²n²` | `unscreened_liminf` |
| Lemma `lem:qegIVv36TripletDynamicSchur`: equivariant Schur complement, `d₀P₀ + d₁P₁`, `det = d₀d₁²` | `schur_equivariant`, `triplet_commutant` |
| Prop. `prop:tau`: `R_{τ/e} = (8π/α)e^{4α/3}/D_e` | `tau_ratio_assembled` |
| Prop. `prop:doublet`: gluing and `|Φ|² = χ²/2` | `doublet_gluing` |

## Paper IV: completed statements (batch 3)

| Statement | Lean |
|---|---|
| Supp. Prop. `prop:qegIVlegacyHessian`: convexity, coercivity, members, TT Hessian `ρb` | `trace_shear_family` |
| Supp. Thm. `thm:qegIVv39relativeenvelope`: `g_s'` with `A_j` | `relative_curvature` |
| Supp. Lemma `lem:recoveredcolorpath`: uniqueness of the holonomy functor | `holonomy_unique` |
| Prop. `prop:tripletconnection`: curvature `P₃R^{(2)}P₃ + P₃(∇P₃)∧(∇P₃)P₃` | `projected_curvature` |
| Thm. `thm:regularbh`: stresses, bounded curvature invariants | `regular_stresses`, `regular_curvature_bounded` |
| Supp. Prop. `prop:recoveredoverlap`: `ν ∈ ℤ` | `overlap_index_integer` |
| Thm. `thm:qegIVR0CubeGauss`(ii): `ψ₀ ∈ ℋ₀` | `positive_ground_invariant` |

## Paper IV: completed statements (batch 4)

| Statement | Lean |
|---|---|
| Thm. on marked gluing (iii): bordered elimination | `bordered_elimination` |
| Supp. dynamical Schur pencil; charged jet (ii): exact first-order term of a perturbed Schur complement | `schur_perturbation`, `resolvent_shift` |
| Prop. `prop:qegIVv35tensorrotation`: null-homotopy of the rotation loop | `rotation_loop_null` |
| Prop. `hyp:spinorialmatter`: Clifford modules are even-dimensional; spinor module | `clifford_even_dim`, `pauli_clifford` |
| Thm. on the Bogomolny bound (iii): invariant radial sector | `sector_invariant` |
| Thm. `thm:confinement`(b): `𝒯_n L ≤ E_tube ≤ 𝒯_n L + C` | `tube_bounds` |

## Paper V: completed statements (batch 1)

| Statement | Lean |
|---|---|
| Thm. `thm:v64partition`(ii): `𝓕 = 2P_Θ + (4/5)P_sh` | `QEG.PaperV.Partials.six_frame_operator` |
| Thm. `thm:qegmainlowenergydescendants`(i)–(ii): de Broglie, Zeeman splitting | `de_broglie`, `landau_zeeman` |
| Thm. `thm:qeguvfinitekinematics`(i), (iii): `10N₄ + 16N₃°`, finitely many sectors | `ambient_dimension`, `sym4_card`, `finite_sectors` |

## Paper V: completed statements (batch 2)

| Statement | Lean |
|---|---|
| Supp. Prop. `prop:qeguvlocaladmissibility`: `λ_⊥` and `H_∥` in six dimensions | `tangential_eigenvalue`, `radial_block`, `radial_line` |
| Supp. Prop. `prop:qeguvmixingmap`: `η ≤ 3νλC²R²/(2(1 − νb₋))` | `eta_hess_bound` |
| Supp. Thm. `thm:qeguvshearprofile`: uniqueness of the profile | `source_law_injective`, `profile_first_order`, `first_integral_zero`, `profileField_lipschitz`, `profile_unique` |
| Supp. Lemma `lem:qeguvspectralgreen`: `Im G → kN_Δ`, back-to-back form factors | `green_im_limit`, `back_to_back` |
| Prop. `prop:v63darkcharge`: exclusion of the other readings | `light_basis_unique`, `character_relations`, `primitive_readout` |

## Paper V: completed statements (batch 3)

| Statement | Lean |
|---|---|
| Prop. `prop:passive`: general spectral measure | `passive_bounds`, `passive_mono`, `passive_lt_one`, `passive_tendsto_top`, `passive_tendsto_zero` |
| Thm. `thm:memory`: one-pole transfer, realization by passive readout | `static_transfer`, `activation_from_readout` |
| Prop. `prop:v54activationvalue` (ii)–(iii) | `passive_le_linear`, `constant_source_response`, `constant_source_average`, `static_factor_props` |
| Lemma `lem:v64areaport` (ii)–(v) | `diag_blind_dark`, `diag_diff_invariant`, `charge_two_port`, `dark_coupling_size` |

## Paper V: completed statements (batch 4)

| Statement | Lean |
|---|---|
| Thm. `thm:qegtracephaseclosure`: unique rank-one invariant sector | `phase_invariant_zero_charge`, `phase_invariant_rank_one` |
| Prop. `prop:v130vacuumchannel` (iii): no subtraction | `no_subtraction_selected`, `vanishing_channel_contradiction` |
| Thm. `prop:v71retainedSchur` (a), (c), (e) | `ray_readout`, `exterior_energy`, `diagonal_bound`, `diagonal_vanishes`, `exterior_flux` |
| Supp. Prop. `prop:qeguvminimalblockderivation` (i), (iii)–(vi) | `least_cardinality`, `block_constraint_commute`, `collective_retained`, `blocked_symbol`, `aperture_gap_GeV` |

## Paper V: completed statements (batch 5)

| Statement | Lean |
|---|---|
| Prop. `prop:v54lowstrainthreshold`: selection `ν = 1` | `onset_selected`, `onset_value` |
| Supp. Cor. `cor:qeguvattractionmargin`: `n_*` and the threshold `𝔎 < 4.6·10⁹⁶` | `carrier_scale_range` |
| Prop. `prop:v63quantumgravity` (ii): nonzero degree | `nonzero_degree_cell` (degree theorem cited) |

## Paper V: completed statements (batch 6)

| Statement | Lean |
|---|---|
| Thm. `thm:v63protectedquanta` (i), (iv)–(vi) | `edgeLap_walsh`, `factor_commute`, `planeRotation_invariant`, `planeRotation_charge`, `threshold_ladder` |
| Supp. Thm. `thm:qegsuppcanonicalcosmopreparation`: transport and spectrum | `covariance_transport`, `source_spectrum_nonneg` |
| Supp. Cor. `cor:qeguvshearcouplingclosure` | `shear_core_unit` (with `UnitWeights`, `shear_identifiability`) |
| Cor. trace–tensor–static syzygy | `gravithermal` (Paper IV), `longitudinal_reading` |

## Paper V: completed statements (batch 7)

| Statement | Lean |
|---|---|
| Supp. Lemma `lem:qeguvmixedblockdecoupling` | `kronecker_sum_eigen`, `temporal_gap` (with `edgeLap_walsh`) |
| Supp. Thm. `thm:qeguniqueTT` | `tt_two_dim`, `tt_helicity_two`, `no_invariant_tt`, `retained_trace_gap` |

## Paper V: completed statements (batch 8)

| Statement | Lean |
|---|---|
| Thm. `thm:qeguveinsteinuniversality` (ii): central character and two helicity-2 modes | `haar_symplectic`, `haar2_orthogonal`, with `tt_two_dim`, `tt_helicity_two` |
| Thm. `thm:v54realtime` (ii) | `tt_two_dim`, `no_invariant_tt` |
| Prop. `prop:qeguvuniversalitynonempty` (v), (viii) | `block_constraint_commute`, Haar `|det| = 1`, `kappa_unit_iff`, `quartic_drift` |

## Paper V: completed statements (batch 9)

| Statement | Lean |
|---|---|
| Supp. Lemma `lem:qeguvfeshbachproperties` (i): reconstruction of the eigenspaces | `feshbach_lift`, `feshbach_restrict` |
| Supp. Cor. `cor:qeguvjacobian`: triangularity in the degree order | `wickStep_natDegree`, `gaussJacobian_triangular`, `gaussJacobian_charpoly` |

## Paper V: completed statements (batch 10)

| Statement | Lean |
|---|---|
| Thm. `thm:qegsuppTTspectralIRclosure`: pair threshold and energy transfer | `pair_threshold`, `energy_transfer_pos`, `continuum_share` |

## Paper V: three-dimensional kernel series

| Statement | Lean |
|---|---|
| Supp. Prop. `prop:qeguvgaussiankernel`, eq. `eq:qeguvkernelseries` | `kernel3_eq`, `kernelReg_eq`, `kernelReg_bound`, `u_expansion`, `kernel3_expansion` |

## Paper V: Gaussian expectations of the coupling map

| Statement | Lean |
|---|---|
| Supp. eq. `eq:qeguvquarticdecomposition` | `quartic_decomposition` |
| Supp. Thm. `thm:qeguvcouplingmap`: `Θ`, `Ξ`, tadpoles | `gaussian_invariants`, `retained_quadratic`, `tadpoles` |
| Supp. eq. `eq:qeguvfastvariance` | `weight_counts`, `fast_variance` |

## Paper V: quotient measure and blocking atlas

| Statement | Lean |
|---|---|
| Supp. Thm. `thm:qegfixedUVderivation` (ii) | `block_decomposition`, `block_unique`, `block_neighbour`, with `least_cardinality` |
| Supp. Thm. `thm:qegfixedUVderivation` (iv) | `metric_isometry_det`, `quotient_measure_invariant` (Faddeev–Popov density cited) |

## Paper IV: fixed-norm recovery of the critical vortex

| Statement | Lean |
|---|---|
| Thm. `thm:qegIVv44normRecovery`: norm condition and compensator | `norm_condition`, `compensator_root`, `compField_zeros`, `compField_trace` |
| eq. `eq:qegIVv44exactCompensator` | `compensator_asymptotics`, `moment_bound`, `deficit_tendsto` |
| eq. `eq:qegIVv44recoveryCost` | `cost_remainder`, `recovery_cost` |
| eq. `eq:qegIVv44infimumGap` | `infimum_gap` |

## Paper IV: returned depth of the localized support

| Statement | Lean |
|---|---|
| Supp. Prop. `prop:r26returneddepth` | `unweighted_contradiction`, `returned_depth_selected`, `returned_depth_value`, `returned_character`, `depth_cancels` |

## Paper IV: hypotheses replaced by derivations

| Statement | Lean |
|---|---|
| Thm. `thm:qegIVv46oneActionJet` (ii), Supp. Thm. `thm:qegIVv38dynamicScalarSchur` | `resolvent_continuousAt`, `schur_remainder_continuous` |
| Lemma `equivariantreps` | `hq_conjq`, `Gm_equivariant`, `Gm_fixed` |
| Prop. `prop:qegIVv35tensorrotation` | `qloop_unit`, `rotation_loop_null_Gm` |
| Thm. `thm:confinement` (b) | `comparison_energy`, `tube_bounds_derived` |
| Thm. `thm:hypercharges` | `weight_zero_of_trivial`, `neutral_descendant_hypercharge_derived` |

## Hypotheses discharged in v1.87.0

| Statement | Lean |
|---|---|
| Prop. `prop:naturalreading` (P1): transitivity of rotations on unit directions | `sphere_transitive` (no longer a hypothesis of `unit_incidence_forced` or `later_papers_master`) |
| Prop. `prop:chargedfactors` (C2) | `FZinv_hasDerivAt`, `node_impedance_P2` |
| Thm. `thm:hypercharges` (chain) | `Principle.qeg_neutral_hypercharge` (weight of the phase action) |
| Muon bracket | `muon_ratio_closed` |
| Paper III Cor. 6.5 | `gluingMap_complex_line` |

## Hypotheses discharged in v1.88.0

| Statement | Lean |
|---|---|
| Thm. `thm:qegIVv44normRecovery`, eq. `eq:qegIVv44infimumGap` | `fixedNormAdm`, `normInf`, `fixed_norm_gap` |
| Prop. `prop:qegIVR0MixedMetric` | `hasDerivAt_inv_add`, `hasDerivAt_det_add`, `raise_deriv_metric`, `volume_variation` |
| Thm. `thm:shadow`, Prop. horizon and shadow ranges | `photon_endpoint_root`, `shadow_range_roots` |
| Paper V, local quartic coupling | `lambda_from_chart` |

## Hypotheses discharged in v1.89.0

| Statement | Lean |
|---|---|
| Supp. Thm. `thm:qeguvcouplingmap`, eq. `eq:qeguvtraceflow`; Supp. Prop. pole conditions | `vfast`, `tadTrace`, `vfast_bounds`, `tadTrace_bound`, `qeg_carrier_flow_coupling` |

## Paper V: the coupling map from the Gaussian blocking (v1.90.0)

| Statement | Lean |
|---|---|
| Supp. Thm. `thm:qeguvcouplingmap`: fast expectations | `WickMoments`, `expect_D`, `expect_D2`, `expect_B2`, `expect_BD`, `block_expectation` |
| Supp. Thm. `thm:qeguvcouplingmap`: blocked potential, eqs. `eq:qeguvtraceflow`, `eq:qeguvshearflow` | `blockedPotential_eq`, `massCoeff_blocked`, `massCoeffS_blocked`, `engineering_mass` |
| Supp. Prop. pole conditions (flow) | `qeg_carrier_flow_blocked` |

## Paper V: the RG closure with derived flow and drift (v1.91.0)

| Statement | Lean |
|---|---|
| Supp. Cor. fixed-topology RG closure | `quartic_step_derived`, `master_flow_blocked`, `master_flow_full` |

## Paper V: the RG closure at the carrier point (v1.92.0)

| Statement | Lean |
|---|---|
| Supp. Cor. fixed-topology RG closure, at the carrier point | `master_flow_carrier`, `BNrun`, `master_flow_carrier_point` |

## Paper IV: the cube Gauss sectors on `L²(𝕋¹²)` (v1.93.0)

| Statement | Lean |
|---|---|
| Lemma `lem:cubecoupling`, eq. `eq:qegIVR0CubeHamiltonian` (character basis) | `faceVec`, `elec`, `gaussOp`, `gaussOp_eq`, `ham` |
| Thm. `thm:qegIVR0CubeGauss`(ii): gauge translations commute with `H_ph` | `gaugeU`, `gauge_generator`, `ham_gauge_comm` |
| Thm. `thm:qegIVR0CubeGauss`(ii): `Ĝψ₀ = 0`, `E_N > E₀` | `ground_gauge_fixed`, `ground_gauss_zero`, `charged_no_ground`, `qeg_cube_neutral_ground` |
| Proof of (ii): characters of `L²(𝕋¹²)` | `mFourierCoeff_translate`, `mFourier_coe`, `shift`, `translate_eq_gauge`, `positive_coeff` |

## Paper V: the quartic remainder and the trace cell value (v1.93.0)

| Statement | Lean |
|---|---|
| Supp. eqs. `qegfastresolventseries`, `qegfeshbachtermbound`, `qegalphaeta3` | `Gravity.Feshbach.resolvent_series`, `feshbach_higher_order` (tanda 23); at the window of the derived `γ₄`: `eps1`, `eps1_window`, `eta_carrier` |
| Supp. Prop. `prop:qeguvpoleconditions`(ii): trace cell value | `trace_cell_mass` |
| Supp. Thm. `thm:qeguvuniformattraction` at the carrier point | `master_flow_carrier_derived` |

## Paper V: the shell factor from the zero-point energy (v1.94.0)

| Statement | Lean |
|---|---|
| Supp. Prop. `prop:qeguvquarticbeta`, proof: shell factors as second-order energy denominators | `E2`, `zero_point_eq`, `E2'`, `hasDerivAt_E2`, `hasDerivAt_E2'`, `shell_term_second_order` |

## Paper V: the second-order quartic block beta from the zero-point energy (v1.95.0)

| Statement | Lean |
|---|---|
| Supp. Def. `def:qeguvrunningcoordinates`: shell factors as time-integrated propagators with Haar overlap `1/64` | `propagator_integral`, `haar_overlap`, `fast_shift_shell` |
| Supp. Prop. `prop:qeguvquarticbeta`: second Feshbach term in three channels | `zero_point_second`, `chan_form`, `dLam_form`, `block_beta_second_order`, `zero_point_block_beta` |

## Paper V: the block step of the quartic coordinates (v1.96.0)

| Statement | Lean |
|---|---|
| Supp. Prop. `prop:qeguvquarticbeta`, eqs. `qeguvbetatrace`–`qeguvbetashear` (coordinates) | `Sym4`, `dLam_sym4`, `Qf_pt`, `Qf_even`, `zp`, `step_from_zero_point` |
| Supp. eq. `qegalphaeta3` on the pair block | `tail`, `dTail`, `rho`, `rho_bound`, `etaLad`, `etaLad_window` |
| Supp. Thm. `thm:qeguvuniformattraction` at the carrier point | `master_flow_carrier_zero_point`, `master_flow_carrier_ladder` |

## Paper V: Schur corrections and the quartic prefactor (v1.97.0)

| Statement | Lean |
|---|---|
| Supp. Thm. `thm:qeguvuniformattraction`(i), (v): Schur correction and generated source | `ExtractionNorm`, `schur_extraction`, `master_flow_carrier_schur` |
| Supp. Prop. `prop:qeguvpoleconditions`(i): shear cell value; Thm. `thm:qeguvrelativederivation` prefactor | `tadShear`, `tadShear_bound`, `shear_compensation`, `kpShear`, `master_flow_carrier_complete` |

## Paper V: the relative mixing at a running step (v1.98.0)

| Statement | Lean |
|---|---|
| Supp. Def. `def:qeguvrelativenorm`, Thm. `thm:qeguvrelativederivation` at a running step | `rel_from_vertex`, `relative_form_running`, `kpShear_eq`, `master_flow_carrier_vertex` |

## Paper V, fast sector in `L²` (v1.99.0, `QEG/PaperV/FastSector.lean`)

| Paper | Statement | Lean |
|---|---|---|
| Supp. eq. `qeguvpolynomialbound` | envelope `C_*²[\|y\|⁴ + (3/4)\|u\|²\|y\|² + (4/√8)\|u\|\|y\|³]` of the non-retained cell quartic | `Fnr_bound`, `vbound`, `Fnr_vertex_bound` |
| Supp. Thm. `thm:qeguvrelativederivation` (moment step) | weighted `L²` norm of the vertex on the fast vacuum | `L2_triangle3`, `vertex_L2` |
| Supp. Thm. `thm:qeguvrelativederivation` (Cauchy–Schwarz on the fast vacuum) | `\|QV₂Px\| ≤ γC_*²(m₄/4 + 3m₂a₂/16 + m₃a₁/√8)\|x\|` | `bessel`, `Wmix`, `vertex_operator` |
| Supp. eq. `qeguvslowmoments` (state form) | window states: `‖ψ\|u\|²‖ ≤ U₂‖ψ‖`, `‖ψ\|u\|‖ ≤ U₂^{1/2}‖ψ‖` | `window_moments`, `U2_anti` |
| Supp. Thm. `thm:qeguvcouplingmap` (domain) | the trace flow stays at `y_n ≥ 0` | `vfast_lower`, `trace_domain` |
| RG closure | carrier-point closure with the above derived | `master_flow_carrier_L2` |

## Paper V, operator inputs and higher-order parts (v2.00.0)

| Paper | Statement | Lean |
|---|---|---|
| Supp. Prop. `qeguvconcretekineticgap` | fast block on excited occupation states: `H_{0,Q} ≥ Δ`, `H_{0,Q} > 0` | `fast_block_gap` (`OperatorInputs`) |
| Supp. Def. `def:qeguvsmallcell` | finite coefficient-extraction norm `𝔎_N` of a linear reading | `quad_single`, `extraction_norm_sym` |
| Supp. Prop. `prop:qeguvpoleconditions` (pole conditions) | the shear orbit in `[-1/4, 1/4]`; domain and boundedness | `master_flow_carrier_operator` |
| Supp. Prop. `prop:qeguvpoleconditions` (higher-order parts) | first and second derivatives of the cell quartic along a retained direction | `H1`, `H2`, `V0`, `quartic_expansion` (`HigherOrder`) |
| same | `‖H'Ω₀‖`, `‖H''Ω₀‖`, `‖VΩ₀‖` through the envelopes and the fast moments | `H1_bound`, `H2_bound`, `V0_bound`, `L2_le_of_abs_le` |
| same | `\|r_{A,n}\| ≤ γ(162m₃² + (243/4)m₂m₄)/Δ ≤ 6.2·10⁸ γ ≤ 1` | `remainder_bound`, `sCell_half`, `remainder_numeric` |
| RG closure | carrier-point closure with all of the above derived | `master_flow_carrier_final` |

## Paper V, running vertex (v2.01.0, `QEG/PaperV/RunningVertex.lean`)

| Paper | Statement | Lean |
|---|---|---|
| Supp. Thm. `thm:qeguvuniformattraction` (prefactor `g_up`) | the running chart as three pairing channels; quadrilinear norm `≤ 54 g_up` | `T4`, `T4_Lam`, `Ppair`, `pair_le`, `Ppair_le`, `T4_Lam_le` |
| Supp. eq. `qeguvpolynomialbound` (running form) | envelope `(g_up/4)C_*²[\|y\|⁴ + (3/4)\|u\|²\|y\|² + (4/√8)\|u\|\|y\|³]` of the running vertex | `Qf_add`, `Frun`, `Frun_eq`, `Frun_envelope` |
| RG closure | carrier-point closure with the running vertex | `master_flow_carrier_running` |

## Gravity–electromagnetism paper: selected density (v2.04.0)

| Paper | Lean |
|---|---|
| §5: the selected quadratic invariant of `f` is the Maxwell density plus `E·B` | `Joint.selected_phase_density` (`Unification/SelectedDensity`) |
| on a plane wave the selected form is the Maxwell density | `Joint.selected_plane_wave` |
| Theorem 4.3 from the selected action (homogeneity and Maxwell form derived) | `Joint.radiative_joint_selected`; master clause 23 |
| the selected density in coordinates on the flat carrier | `selected_flat_density` (`Unification/TopologicalTerm`) |
| `f f̃` carries no bulk dynamics, on any metric | `vEL_add_top`, `curved_selected_iff` |
| the field equations of the selected density are Maxwell's | `selected_flat_field_iff`; master clause 25 |

## Quantum-gravity paper: derived hypotheses (v2.05.0)

| Paper | Lean |
|---|---|
| S2.2: parity of the block map | `ParityDerived.parity_derived`, `parity_block`, `cellPotential_inv`, `laplacian_comp_isometry`, `spectral_projector_commute` |
| Lemma S-dressed: `E₀ < 36.4` | `EtaDerived.ground_energy_derived`, `storage_expectation`, `frequency_le` |
| `G < 38`, `η_b < 10⁻¹⁹` | `EtaDerived.form_ratio`, `form_ratio_carrier`, `eta_derived` |
| (Sfactors) pointwise bounds | `CoeffDerived.Fu_pointwise`, `Fuu_pointwise`, `Fuv_pointwise` |
| Lemma S-dressed (d), (e) | `CoeffDerived.end_L2`, `end_L2_quad`, `Fu_split`, `form_bound_e` |
| Lemma S-coeff: weights, count, chains, interior factor, bound | `leibniz_weights`, `bell_six`, `term_count`, `chains_product`, `interior_norm`, `GenCoeff.bound` |
| Lemma S-coeff: tadpole `t_n ≥ 0` | `CoeffDerived.tadpole_nonneg` |
| Theorem *Uniform iteration* at the carrier point from the generated coefficients | `carrier_iteration_generated`, `window_params`, `IterationPaper.window_of_step` |
| (inputs): `a₀ ≥ 1 - 10⁻⁴⁰`, `(9, 6, 1) γ₄` | `trace_cell_value`, `initial_quartics` |

## Gravity–electromagnetism paper (v2.05.0)

| Paper | Lean |
|---|---|
| Theorem 4.3 with the Maxwell coefficient nonzero from the common modulus | `Joint.radiative_joint_carrier`, `q33_ne_zero`, `modulus_ne_zero`; master clause 23 |
| the frame density in coordinates | `frame_transport`, `frame_density_coordinates` |

## Gravity–electromagnetism paper (v2.06.0)

| Paper | Lean |
|---|---|
| Theorem 5.1: one modulus, with the bare return derived from the selector clause | `bare_return_identity`, `common_modulus_bare` (`Unification/BareReturn`); master clause 5 |

## Gravity–electromagnetism paper (v2.07.0)

Theorem 4.3 (joint kernel, radiative content): the metric configurations are symmetric tensors
(`QEG.Unification.Joint.SymT`). The metric block is the common modulus times the first variation of
the general quadratic action at the null momentum; its relabelling invariance fixes the coefficients
to Fierz–Pauli (`fp_block_from_gauge`, from Paper I's `fp_unique_null` and `lgen_eq_LFP`), and the
kernel of a nonzero multiple of the Fierz–Pauli polarization is the Fierz–Pauli kernel
(`fp_block_kernel`, via `stationary_iff_euler`). The theorem is `radiative_joint_gauge`, master
clause 23; the kernel of the metric block is no longer an input.

Section 6 (Lorentz force): the coupling in `Z_ph = ħ/(4πα)` is `alphaQEG = 1/alphaInvRet` of the
charged return ruler (`action_lorentz_force_qeg`, master clause 18).

Section 7 (static readings): the Newton coefficient is the compliance of the compressive block and
the Coulomb coefficient the stiffness of the transverse block, from the cross energies of two
stationary force-type sources, `-(1/k)⟨J₁, L⁻¹J₂⟩`, and of two prescribed fluxes, `k⟨D₁, D₂⟩`
([III] Lemma on unit-source interactions, Theorem 10.29; `QEG/Unification/UnitSource`,
`static_readings_derived`, master clause 20).

## v2.08.0

Gravity–electromagnetism paper, Theorem 4.3: the metric block is the common modulus times the
second variation of the Einstein–Hilbert density (`radiative_joint_einstein`, master clause 23).
Section 7: Newton and Coulomb coefficients against the same Green pairing, the flux fixed by Gauss
(`flux_coefficient_gauss`, `static_readings_derived`, master clause 20).

Quantum-gravity paper, supplement after Lemma S-dressed: the vertex is a sum of six degree-one and
twenty-one degree-two tensor terms (`VertexForm`); on the retained window of at most four quanta
the compressed coordinates have norms at most `3 U₂^{1/2}` and the degree-two monomials at most
`12 U₂` (`RetainedWindow`); with Lemma S-dressed (e) this gives the relative bound and
`η_b < 10⁻¹⁹` (`eta_window`, `eta_carrier_window`).

## v2.09.0

Quantum-gravity supplement, Lemma S-dressed (e) and the bound on `η_b`: the fast form bounds are
derived from the Schrödinger form of `H_f'` (`fast_forms_derived`), with the quartic potential of
step `n` bounding `κ_n⁻F₀` (`FastPotential`, `quartic_lower_window`); the form ratio uses the
gapped operator `T = Q(H_f' - E₀)Q` on the range of `Q` (`eta_window_gap`) and the ground energy of
the variational bound (`eta_carrier_fast`).

## v2.10.0

Gravity–electromagnetism paper, Theorem 4.3: the metric block is read off the metric action
`S₀ = c₀ + κ·einsteinQuad` by its second variation (`radiative_joint_action`, master clause 23).

Quantum-gravity supplement, Lemma S-dressed (b): the gap of the dressed fast operator from
Brascamp–Lieb in the ground-state representation (`FastGapBL.fast_gap`), composed into the bound on
`η_b` (`eta_carrier_BL`).

## v2.11.0

Quantum-gravity supplement, Lemma S-dressed (a): the quartic fast potential is convex on the whole
scale window (`H4_convex_window`), by the Hessian form along lines (`hess_nonneg`), which needs only
`λ₂² ≤ 24λ₁λ₃`. Lemma (b) uses one measure `ψ₀²` and one Hessian `W + ∇²v`, with `W` the diagonal of
the fast frequencies of the harmonic part. Gravity–electromagnetism paper, Theorem 4.3: the metric
action is expanded about the background, `S₀(G + h) = c₀ + κ·E(h)`.

## v2.12.0

Quantum-gravity supplement, eq. (Svertex) and Lemma S-dressed (a), (e): the purely fast quartic is
Paper V's running cell quartic, `¼Σ_c(λ₁τ_c⁴ + λ₂τ_c²|S_c|² + λ₃|S_c|⁴)`, equal to `κF₀` on the ray
(`FastPotential.H4V`, `H4V_eq`, `H4V_ray`); the text of (a) is corrected to this normalization. The
vertices of degree one and two are its Taylor coefficients in `u` (`RunningVertexForms`), and the
storage expectation in the variational bound of `E₀` follows from the Wick moments of the Gaussian
fast vacuum, eq. (SY) (`storage_from_vacuum`, `eta_carrier_vacuum`).

Gravity–electromagnetism paper, Section 7: the static readings use Paper III's closure lemmas
directly (`PaperIII.force_energy`, `flux_energy`, `interaction_energies`; `static_readings_closure`,
master clause 20).

## v2.13.0

Quantum-gravity supplement, eq. (Sfactors): the running vertices reduce on the ray to the printed
factors (`vertex1_ray`, `vertex2_ray_diag`, `vertex2_ray_off`), and the degree-two vertices are the
pair coefficients of the second variation (`vertex2_taylor_pairs`). Lemma S-dressed: the storage
expectation is that of the step-`n` quartic (`eta_carrier_vacuum`). Gravity–electromagnetism paper,
Section 7: the minima of the force and flux readings and their attainment (`static_readings_closure`).

## Paper I, third round (v2.14.0 in preparation)

| Paper I | Lean | Status |
|---|---|---|
| 1640 `R_resp` regular locus | `CarrierModel.Reg`, `Reg_open`, `Reg_cone`, `resp_cont` (on `Reg`) | reading of `R_resp` on the regular locus (l. 989, 1002, 1642) |
| 1742 Thm. Closed returns make the response reciprocal | `CarrierModel.reciprocal_response` (local history action and reciprocity at regular points) | from the model |
| 2224 Lemma Refinement dilation | `CarrierModel.dil` (on `Reg`), `D_dilation`, `D_scale` | from the postulate (`CarrierModel.single`) and `R_resp` |
| 2288, 2339, 2431, 2486 tensor pole, one-pole tangent, scale-free Hessian | `PrimitiveRealization.tensor_pole_master` (`degree_two`, `block_power_frame`, `K_const_kills`, `block_degree_le_one`, `fp_coefficient_ne`, `exponent_eq`) | general nondegenerate `G`; `𝕂₀ = 0` by gauge; `U(0) ≠ 0`; `p = D − 2`; pole-preserving dressing `z_E q F_E(q)`: `dressing_keeps_pole`; D = 3: `tt_block_zero`; Taylor form (odd terms vanish, each term relabelling-annihilating and equivariant): `Taylor.taylor_terms`; Schur reduction `𝕂_E(k) = φ(k) I_E` and `φ = Φ(q)` (definite case): `SchurPole.block_scalar`, `SchurPole.invariant_scalar_of_norm`; `S[σ_λ G] = c(λ) S[G] + const`: `ScaledRealization.action_dilation` |
| 2648 Thm. Lorentzian signature | `HistoryRealization.lorentzian` (`ModeData.history`, `ModeData.retained`, `tt_block_form`) | history equation of each mode derived from the Fierz–Pauli symbol; sheet exchange by reversal: `HistoryRealization.sheets_exchanged` |
| 3047 Thm. Joint selection, D = 4 | `JointRealization.dimension_four` (`TTModeData.gen_sq`, `tt_block_form_gen`) | `A² = c/a` derived from the symbol, sign from 2648; direction «⇐» on the TT block: `tt_return_exists_two` (`PaperI/JointConverse`) |
| 4043 Cor. One central character, two helicities | `Helicity.one_character_two_helicities` | stated |
| 4504 Prop. Represented field state is the Fock vacuum | `FieldFock.FieldState` (generating functional, return invariance, Weyl state, postulate for the contents), `FieldState.T_inv`, `ℓ_inv`, `ℓ_eq_zero`, `no_additional_data`, `FieldState.quasiFree`, `invariant_state_occupation`, `FieldState.is_vacuum`, `FieldState.is_fock`; chained to the TT block of the joint realization: `JointRealization.field_block_vacuum` | quasi-free positivity criterion cited; finite families of modes; the implementer of the GNS representation is not part of these statements |

### Paper I, compositions after the inventory of partial rows (21/12/2026)

| Paper | Lean | Note |
|---|---|---|
| 1943 Prop. Persistence supplies a variational representative | `persistence_multiplier_of_bounded` | multiplier from boundedness of histories via `persistence_equivalence` |
| 2031 Prop. Finite-jet action representative | `finite_jet_representative_of_returns` | Helmholtz from vanishing plane circulations (`helmholtz_of_planes`) |
| 2779 Thm. Newton–Hooke normal form (i) | `newton_hooke_scalars` | Schur on the irreducible block; the decomposition-hypothesis versions removed |
| 3229 Prop. Universal infrared static Green tail | `universal_green_tail_relab` | conservation of the static stress from relabelling invariance (`staticStress_of_relabelling`) |
| 3414 Lemma Single-carrier normalization (comparison of strains) | `PrimitiveRealization.dewitt_on_realization` | the dimensionless Hessian is the realization symbol normalized by its Fierz–Pauli coefficient (`tensor_pole_master`) |
| 3566 Lemma Propagation of the mechanical degree (no mass term) | `ScaledRealization.no_mass_term` | `hscale` from the realization (`cplx_scale`) |
| S17 Cor. Three-dimensional census | `JointRealization.census` | dimensions of the pole block and its complement on the joint realization (`D = 4` from master theorem 6) |
| 4346 Thm. Full TT Fock representation | `Fock.schrodinger_ccr`, `Fock.schrodinger_tt_fock` | canonical relations computed for the Schrödinger generators `x_r`, `−iħ∂_r` on the polynomial (Hermite) domain; ladder and helicity relations without assumed CCR |
| 824 Thm. Minimal physical closure (i), 1157 Lemma Moduli rigidity (ii), on the comparison | `ComparisonOperation.degree_two`, `grade_uncountable_orbits` (`Cited.RosenlichtCoupling`, dense Zariski-open locus) | clause (f) read once on the comparison realization; non-isolated congruence classes at every degree `r ≥ 4` derived; degree two; the discrete label is `CarrierModel.comparison_rigid` |
| 2254 Cor. Unmarked stationary carrier is flat (flat chart) | `Connection.flat_chart` (`Cited.FlatCoordinates`, `stationary_flat_field'`) | existence of the flat chart in which `FlatRealization.G` is read |
| 743 Cor. Every primitive extension is recorded data | `Carrier.extension_excluded_or_redundant` | both branches: redundant (quotiented) or excluded |
| 962 Thm. Primitive faithful character (orientation) | `faithful_character_oriented` | `n = 1` in the orientation in which the return is read |
| 1640 Lemma Configuration space (i) | `tangent_same_signature` | same signature along tangent lines (`Cited.InertiaOpen`) |
| 1472 Thm. Bilinear reconstruction | `CarrierModel.bilinear_reconstruction` | polarization of the model comparison |
| S4 Lemma Closed return on a plane | `return_plane_closed`, `return_plane_spectrum`, `return_no_real_eigenvalue`, `return_exp_rotation`, `return_periodic` | quadratic comparison and `A² = −ω²`, `ω ≠ 0` (no real eigenvalue) |
| S5 Prop. Pair neutrality from plane-wise reflexivity (generators) | `generator_orthogonal`, composed with the quadratic representative: `pair_neutral_generators` | every generator preserving the comparison lies in its orthogonal algebra |
| 2734 Cor. Local Lorentz and spatial frame groups (stabilizer) | `spatial_stabilizer` | the stabilizer of `u` preserves `u^⊥` and the positive spatial metric (`O(d)`) |
| 2779 Thm. Newton–Hooke normal form (k/m > 0) | `JointRealization.stiffness_ratio_pos` | `k/m = ω² = −c/a > 0` on the realization |
| 1157 Lemma Moduli rigidity (i) | `nondegenerate_orbit_open` | nondegenerate congruence classes are open (`Cited.InertiaOpen`) |

## Gravity–electromagnetism paper: one chain from the postulate of Paper I (23/12/2026)

`QEG.Unification.Chain.gravity_electromagnetism` (`Unification/Chain/Master`). There is one world `W`, the postulate
`W.SingleSubstrate` is stated once for it, and the chain of Paper I is taken in it (`OneChain`). Each module of
`QEG/Unification/Chain` starts from the conclusion of an earlier one, named at its head. Lemma 4.1 (ii), (iii) and Proposition 4.2 are in the separate theorem
`phase_descent`, the one `ħ` of Theorem 6.1 (iv) in `carrier_quantum` and `alpha_quantum`, and the properties of the carrier form in `carrier_form_properties` (consequences of clause 7), with the comparisons `carrierSym_strain`, `carrierSym_phase` and `current_mean`; the other rows are
clauses of the master theorem or feed it.

| Paper | Lean (`QEG/Unification/Chain/`) | Starts from |
|---|---|---|
| Lemma 4.1 (i): the return of the strain polarization is a circle, `AddCircle (2π)`; the rotation about the ray is the element `2θ`; the return on the ray `e₃` | `return_circle`, `returnOp_circle`, `rotation_double`, `return_on_ray` (`ReturnCircle`) | `JointRealization` of Paper I |
| Lemma 4.1 (ii): no phase origin is recorded | `origin_unread`, `no_origin_recorded` (`PhaseOrigin`) | the postulate |
| Lemma 4.1 (iii): the phase bundle is a product | `frame_equivariant`, `bundle_trivial` (`PhaseOrigin`) | the postulate |
| Proposition 4.2: every connection is admissible | `adm_all`, `every_connection` (`PhaseOrigin`) | the postulate |
| Theorem 4.3: radiative content `2 + 2` at every null momentum, weights two and one, no equivariant map | `null_frame` (`NullFrame`), `radiative_content`, `readings_independent` (`Radiative`) | `tensor_pole_master`, `einstein_maxwell` |
| Section 5.1: relabelling, change of phase origin and refinement of the joint response; one refinement character | `dens_natural`, `dens_phase`, `dens_character` (`JointDensity`) | the postulate |
| Section 5.1: the character is `t²`; only two derivatives | `refine_sq` (`Selection`), `grade_two` (`GradeTwo`) | `tensor_pole_master` (`p = D − 2`) |
| Section 5.1: the invariants of two derivatives are `R`, `f²`, `f f̃`; no term linear in `f` or `∇f`, no cosmological term | `flat_form`, `no_DF` (`Invariants`), `joint_form` (`JointForm`) | `grade_two`, `weyl_rank_four` (`WeylFour`) |
| Signature of the comparison | `exists_sheet` (`Signature`) | `HistoryRealization.lorentzian` |
| Theorem 5.1: one functional for the metric and the phase, `c R + z f²`, `c ≠ 0` | `one_functional`, `einstein_maxwell` (`EinsteinMaxwell`) | the previous rows |
| Theorem 5.1: vanishing mixed Hessian | `phase_quadratic` (`Radiative`) | `einstein_maxwell` |
| Equation (5.1), `Z = ħ/(4πα)`, the ratio `ħG_N/(αc³)`, invariance of `α` under a change of unit | `joint_action_constants`, `stiffness`, `ratio`, `alpha_unit` (`Constants`) | `einstein_maxwell` |
| Theorem 5.1: the Einstein equations, nonlinear, with the phase stress as source | `palatini` (`Palatini`), `hilbert_variation` (`HilbertVariation`), `einstein_iff` (`Einstein`), `einstein_constants` (`Constants`) | `einstein_maxwell`, `phase_source` |
| Theorem 5.1: Maxwell's equations on every metric | `maxwell_iff`, `maxwell_free` (`FieldEquations`) | `einstein_maxwell` |
| Theorem 6.1 (i): one coupling, sum of the sources | `one_coupling` (`SourceQuantum`) | `phase_source` |
| Theorem 6.1 (ii): the Hilbert source, the Lorentz force | `phase_source`, `lorentz_force` (`FieldEquations`) | `einstein_maxwell` |
| Theorem 6.1 (iii): conservation of the current | `current_conserved` (`FieldEquations`) | `maxwell_iff` |
| Theorem 6.1 (iv): the form of the carrier, computed from the joint action: `−√|G| (k·m) c (⟨T₂x,T₂y⟩ + ℓ²⟨T₁x,T₁y⟩)`, one coefficient for the two sectors, `ℓ` the unit of the phase | `carrierSym_strain`, `carrierSym_phase`, `flux_joint`, `carrier_form`, `weights_one` (`CarrierFlux`) | `radiative_content`, `modulus`, `calibration` |
| Theorem 6.1 (iv): it does not see relabellings nor phase origins, the rotations about the ray preserve it, it is the sum of its restrictions to the two sectors, and it is nondegenerate on their quotient | `carrier_form_properties`, `current_mean`, `carrierOmega_nondeg` (`CarrierFlux`) | `carrier_form` |
| Theorem 6.1 (iv): one `ħ` for every momentum and for the two sectors, whose operators commute | `carrier_quantum`, `one_quantum` (`SourceQuantum`) | the postulate, `internal_return_of_world`; the form enters only by being antisymmetric, nondegenerate and without pairing of the sectors |
| Regularity of the joint response at the vacuum (equivalent to the reading of its orders) | `order_regular` (`Order`), `JointCarrier.regular` (`Selection`) | the postulate on the orders of the response |
| The strain symbol in the constant of the density | `symbol_on_line` (`SymbolLine`), `modulus` (`Modulus`) | `Selected`, `JointCarrier.metric` |
| `G_N` and `α` have one sign, positive in one orientation of the action; `z ≠ 0`; the square of the unit of the phase is `8ħG_N/(αc³)` | `calibration`, `constants_positive` (`Calibration`) | the postulate on the two static blocks, `modulus` |
| Section 7, the seed `z = (1/16π)√(5/12π)` (Paper III, Section 6) | `gluing_number`, `green_number`, `storage_ball`, `storage_enclosed`, `storage_number` (`PhaseSeed`), `PhaseCarrier.z_eq` | the postulate |
| Section 7, the load `4π²(1 − e^{−z})` | `history_unique`, `survival_limit`, `quarter_response`, `loop_trace`, `history_load` (`PhaseHistory`) | the postulate, `bare_stiffness` |
| Section 7, the stiffness of the line before any return, `4πZ₀ = 1/z` (Paper III, Theorem 6.20), which is also the coefficient `1/Z₀ = 4πz` of the loop | `PhaseCarrier.bare_stiffness` (`PhaseFast`) | the postulate (one bearer), `green_number` |
| Section 7, the stiffness after the return, `1/α_ret = 4πZ₀ − u` with `u` the first return (Paper III, Theorems 6.23 and 7.22), and the same for the stiffness of the joint action | `PhaseCarrier.returned_sum`, `PhaseCarrier.dressed_stiffness` (`PhaseFast`), `action_stiffness` (`StaticConstants`) | `bare_stiffness`, `em_identification` |
| Section 7, `q(ε) = 1 + (86/9) R(ε)` and `α⁻¹ = z⁻¹ − 1 + 2z/(1 + z q)` | `freq_eq`, `pair_state`, `least_storage`, `stored_quartic`, `vertex_eq`, `cayley_eq`, `fast_gram`, `PhaseCarrier.phase_return`, `PhaseCarrier.return_window` (`PhaseFast`) | the postulate, the load |
| Section 7, the static field of the joint action for a charge `q` is `q/(4πZ) · 1/r` | `static_equation`, `static_response` (`StaticField`), `coulomb_energy` (`MetricHandoff`) | `maxwell_iff` |
| Section 7, the constant of the joint action is the return (Paper III, dressed electromagnetic identification) | `em_identification`, `response_iff`, `response_two`, `unit_source`, `alpha_value` (`StaticConstants`), `alpha_quantum` (`Master`) | the postulate (one bearer), `static_response`, `phase_return` |
| Section 7, one static modulus and `𝒢 K_e = 3/5` | `static_modulus`, `static_product` (`StaticConstants`) | the postulate, `static_readings_closure` |
| Section 7, `𝒟_G = 1 − (21/5) α² + …` and `𝒢 K_e = (3/5) 𝒟_G` (Paper III, Theorems 10.37 and 10.42) | `mixed_leg`, `handoff_exchange`, `record_return`, `gram_mean`, `static_laws`, `metric_contact` (`MetricHandoff`) | `phase_return`, `static_modulus`, `tt_projector` |
| Not in the paper, which states that one reference length is needed: that length is `L² = (5/24) α² ℓ²/𝒟_G` when `𝒢 K_e` is read as `(G_N/c⁴)(αħc)/L²` | `reference_length` (`MetricHandoff`) | `constants_positive` |

**Not vacuous.** `Example.example_exists` (`Example`): with the cited theorems there are one world that satisfies the postulate and one `ħ > 0` with: a chain of Paper I; a phase
carrier; a homogeneous cell; for every numbering of the coordinates, a joint response (density `R + z f²`, on the Einstein–Hilbert carrier of Paper I) with its two static blocks and, in every
orientation with `Z > 0`, the response of the phase line to the source `ħ` (`LineResponse`); for every finite family of momenta, a representation of the waves of the carrier with the character
`exp(iA/ħ)`; and the readings of `phase_descent`, in a trivial instance (one phase for all frames, every connection admissible).

**Premises besides the postulate.** What is a premise is that a quantity of the carrier is read in the world `W`, and which data are recorded of
it; the postulate then gives the equality. The readings, each a `World.Part` of `W`:

* the joint response (`JointCarrier.read`), a density of the metric, the connection and the covariant jets of `f` and of the curvature of any
  finite order (`JPt N`), and its orders (`JointCarrier.order`). `JointCarrier.metric` defines whose response it is: its second variation along
  the metric is the response `R.D` of Paper I;
* the phase origins, the induced frames and the admissible comparisons (`originWorld`, `frameWorld`, `admWorld`), and the representations
  (`formWorld`);
* the two static blocks (`StaticPorts`), with a real unit `ell` of the phase: a datum is read on the state that its bare source prepares, and the ratio of the bare source of a
  datum to its comparison is read without the block being recorded;
* the phase line (`PhaseCarrier`): the closed cell, the weight and the support of the storage, the two halves of the history interval, the
  coefficient of the loop, the three incidences and the eight sites; the null directions of the homogeneous cell (`StaticCell`), whose energy is
  by definition the integral of the square of its null record;
* the response of the phase line to its source, as a function of the bearer of the line. Before any return (`PhaseCarrier.once`): the bearer of the stiffness `Z₀` answers with its static field, the bearer of the pass with
  the chain gluing, propagation, storage. After all the returns (`LineResponse.resp`): the bearer of the phase of the joint action (`JointCarrier.bA`) answers with the static field of the action, the bearer of the passes
  with the field of all of them. None of these clauses states an equality of the two answers; it is the uniqueness of the bearer in the postulate that gives it.

Definitions that follow the text of Paper III and are not consequences of the postulate: the one-pass amplitude `z` is the product of the three
passes; the storage amplitude is the one that stores one unit `κ/R` of work (`unitStore`); the coefficient of the loop is the inverse of the stiffness of the line before any return; a subcell of
depth `δ` retains the fraction `(1 + δz)⁻¹`; the record of the source is `(tr E)² + |S|²`, with `tr E` the differential of the coupling; the
normalization of the fast image is that of one unit of the source `tr E`; the enlarged generator is `|b + w⟩⟨b + w|`; the first return is the
retained element of its Cayley transform; the response of the loop is that of `y″ + y = 0` on the interval that ends at the first quarter turn
(`QuarterTurn`); the return is the sum of the renewal series; the passes are propagated by the static field `Φ` normalized at the unit distance (`PhaseCarrier.field`). In `MetricHandoff`: the energy of the phase
datum on a strain (`datumE`); the comparison of the TT block as the Gram of the two records of the strain, in the mean over the origins of the phase of the datum (`directTT`; `gram_mean` proves that no cross term is left);
the amplitude `α` of the returned datum; and the place of the two forms, the TT form in the stiffness of Newton's law and the scalar form in its source, as in Theorem 10.42. The remainder `O(α³)` of Paper III includes the
orders of the handoff beyond the quadratic one, which are not modelled; `metric_contact` bounds the quotient of the two quadratic forms.

**What is not proved.** (a) That the constant of the joint action is the return follows from the uniqueness of the bearer, as the unity of the functional of the metric and the phase does (`one_functional`). What the clauses of
`LineResponse` say is whose response each field is: the static field of the action is the response of the line borne by the bearer of its phase, and the field of the passes that of the line borne by the bearer of the passes.
They do not fix the constant: with two bearers they hold for every value of it (`response_two`); with one bearer they hold exactly when it is the return (`response_iff`), which excludes every other factor between the two
responses, discrete or continuous. They cannot be omitted: for every `α₀ > 0` there is a world with the postulate and all the other readings in which the constant of the joint action is `α₀` (`Example.alpha_free`). That
the chain of the three passes is a response of the phase line is the content of Paper III, Theorems 6.16, 6.17 and 6.20, and enters as the definition of the pass. In
`alpha_quantum` the waves carry the symplectic form of the same action (`actionOmega`), so that the character and the charge are measured in the unit of that action, and the `ħ` of the unit source is that of the character
(`unit_source`). Which numbers the weights are does not enter the proof; it is what gives that `ħ` its unit.
(b) That a charge is read by the shear and a rest energy by the volume is the content of `static_product` as a reading of the two unit strains, as in Lemma 10.28 of Paper III; the Newtonian limit of the Einstein
equations is not derived from `einstein_constants`. In the units of the joint action the static product is no relation between `G_N` and `α`: it fixes the unit of length (`reference_length`).
(c) The symplectic form is half the derivative of the joint symbol along the conormal, which up to the sign of the conormal is the mean current of a quadratic action (`current_mean`, for a general quadratic density;
the momenta of the joint action are not written out), on plane waves of a finite family of null momenta. That waves of
different momenta do not pair, and the volume that normalizes them, are in the definition (`carrierOmega`, `actionOmega`); the field-theoretic phase space is not built.
(d) The Coulomb energy of two charges is not derived from the action: `coulomb_energy` is the product of a charge and the static field of the other.

**Cited.** The theorems cited by the chain of Paper I. The first variation of the Einstein–Hilbert action (`hilbert_variation`) and Weyl's
theorem in rank four (`weyl_rank_four`) are proved.
