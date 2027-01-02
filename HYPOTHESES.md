# Audit of remaining hypotheses

This file records the systematic audit of the hypotheses that the formal statements still take.
It is regenerated as hypotheses are discharged.

Clauses of the principle that enter as fields of the realization structures are listed in
`CHAINS.md`, «Clauses of the principle that enter as fields of the realization».

## Method

A Lean metaprogram enumerates every theorem in the `QEG` namespace together with its
propositional binders (hypotheses). A theorem is *terminal* when no other declaration of the
repository uses it (comments excluded); a hypothesis of a non-terminal theorem is discharged by its
callers, so only the hypotheses of terminal theorems remain assumed. After removing auto-generated
declarations, instance arguments, cited propositions (`QEG.Cited.*`) and one-variable side
conditions (`0 < x`, `x ≠ 0`, …), 545 terminal theorems keep at least one hypothesis
(1197 hypotheses, audit of v1.86.0). They fall in four classes.

| Class | Meaning | Action |
|---|---|---|
| Chain | Theorems of `QEG.Principle.*Chains`: hypotheses are the physicality of the datum at a stage of the one substrate, or the generality of the storage form | none |
| Cited | Hypotheses that are classical theorems, listed in `CITED.md` | none |
| Domain | Hypotheses of a general mathematical statement (regularity, invertibility, symmetry, positivity, a definitional binding of a quantity derived elsewhere) | instantiate when the statement is a paper row |
| Input | A QEG-specific value, identification or estimate taken as a hypothesis instead of being derived | derive |

## Audit of 2 January 2027 (v2.19.0)

The metaprogram `scripts/hypothesis_audit.lean` now takes every theorem named in an F row of the
paper audits (`AUDIT_*.md`: 3 280 names, 3 228 theorems resolved) and lists its propositional
binders after removing instance arguments, cited propositions (`*.Cited.*`) and one-variable side
conditions. A theorem is terminal when its name occurs nowhere else in the sources (comments
excluded). 863 terminal theorems keep 2 029 hypotheses. Those whose statement carries a QEG value
or a decimal constant (34 hypotheses in 21 theorems) were read one by one:

| Class | Theorems | Status |
|---|---|---|
| Cited (documented in `CITED.md`) | `RGClosure.rg_closure` (`PoleRealization`, `FeshbachFamily`, `FeshbachFamilyP`) | none |
| Domain: boundary or defining condition of the object | `EinsteinBasin.basin_flow`, `FastPoleCited.pole_resolution`, `PoleFinite.cell_digits_N` (pole condition at the last step of the orbit); `ExpansionRateN.expansion_rate_chain` (the Friedmann constraint that defines `h`); `ExpansionRateN.rate_cmb` (the observed `ω_m = 0.1430`, a comparison value); `PaperI.free_fall_on`; `LiteralVacuum.trace_weight_newton` | none |
| Instantiated by another F row | `UVValidation.q_shift_bound`, `UVValidation.alpha_shift_bound` (remainder bound of Lemma S1.44, `EtaRemainderN`); `EtaRemainder.feshbach_contraction` (`a ≤ 3·10³γ₄`, `EtaRemainderN`); `PoleRunning.factorWin_of_window` (`carrier_window_nstar`); `PoleFinite.pole_finite`, `PoleRunning.pole_running`, `pole_running_Q`, `PoleCells.pole_orbit_running` (window of the quartic, `window_margin`); `PoleFinite.free_shear_N`, `PoleCells.free_shear_limit` (orbit bounds of `pole_coupled`) | the chain is stated in the audit rows |
| Composed in Lean (this audit) | `MemoryVolN.trace_curvature_digits` (window of `1/4 − μ_τ,0/(3ν)` and `16πGc`) | `TraceCurvatureQEG.trace_curvature_qeg`: window from `pole_coupled`, `16πGc` from CODATA (`b_lambda_value`) |
| Old layer, superseded rows | `Principle.carrier_iteration_generated` (CJP row 459), `PoleCells.cell_digits`, `PoleCells.free_shear_limit` | kept for the history of the CJP audit; the Paper V rows use the new modules |

No terminal theorem of an F row takes a QEG value or identification as an Input hypothesis.

## Discharged

| Version | Hypothesis | Where | Now |
|---|---|---|---|
| 2.14.0 | `hdec` (decomposition of the bare source) | `PaperI.bare_source_scalar` | Schur on the irreducible block (`bare_source_scalar_irreducible`) |
| 2.14.0 | `hread` (static reflexive identity on the block) | `PaperI.self_calibration` | derived from bareness (`self_calibration_from_bareness`) |
| 2.14.0 | `htrans : b ≠ −1` | `PaperI.dewitt_selected` | transversality of the complement (`dewitt_from_calibration`, `minus_one_degenerate_matrix`) |
| 2.14.0 | simplicity and positivity built into the candidate type | `PaperI.minimal_spectral_closure` | all real symbols as candidates (`minimal_spectral_closure_general`) |
| 2.14.0 | `Cited.Weinless` (false as stated) | `PaperI.Constructions` | removed; finite-dimensional uniqueness proved (`FieldFock.J_unique`) |
| 2.14.0 | `hO` (O(G)-naturality of the quadratic symbol) | `PaperI.Hann.tensor_pole_from_relabelling` | isometry invariance of the Hessian (`O_natural_from_invariance`), itself from clause (a) (`FlatRealization.D_iso_invariant`) |
| 2.14.0 | `hann` (Hessian annihilates relabellings, complex test fields) | `PaperI.Hann.tensor_pole_from_relabelling` | `FlatRealization.D_relab_annihilates` + `cplx_relab_annihilates` |
| 2.14.0 | `hKs` (symmetric symbol) | `PaperI.FlatRealization.tensor_pole_model` | reciprocity (`symbol_hermitian`) |
| 2.14.0 | `hscale` (scale exponent of the Hessian) | `PaperI.symbol_dilation` | `ScaledRealization.D_scale` (clause (f) on the response line) |
| Paper I round 7 | `hΩ` of `dilation_covariance_flow` (matrix identity σᵀΩ'σ = λ²Ω) | `PaperI.FieldDilation` | derived from the field identity `omega_dilation` on regular Cauchy data (`omegaB`, `dilL`) and the energy-frame Gram matrices (`dilation_covariance_field`) |
| Paper I round 7 | field `ModeData.irr` (irreducible TT block, ≡ σ_A = σ_B) | `PaperI.HistoryRealization`, `PaperI.PoleContent` | replaced by `ModeData.prim` (minimal spectral closure read on the completely reduced block, as `block_prim` for scalars); `σ_AB` derived: an indefinite transverse plane splits into its two null lines (`indefinite_complete_reduction`), pole content two, excluded by `block_minimal_closure` |
| Paper I round 7 | field `Gbar_flat` (Ḡ constant in the chart), `pullAff`, `flow` of `FlatRealization` | `PaperI.SectionRealization`, `PaperI.FlatFromModel`, `paperI_master_sections` | derived: `UnmarkedSection` (configuration = section, relabellings act by pullback, Lie derivative in any chart, the definition of an unmarked state, clause (f) on the selected state) gives Riemann = 0 (`riemann_zero`, via `stationary_flat_field'`), a global flat chart (`globalFlatChart`, cited Killing–Hopf) and the flat realization (`toFlatRealization`) |
| Paper I round 6 | fields `iso`, `trans` (`FlatRealization`), `dilRelab` (`ScaledRealization`) | `PaperI.FlatRealization`, `PaperI.ScaledRealization` | now theorems: from `Gbar_flat` (Ḡ is the constant field G of the flat chart, Lemma «Configuration space» (i)) and `pullAff` (affine relabellings are congruences acting by pullback, Lemma «Configuration space» (ii)) |
| 2.14.0 | Lorentzian frame `Gm n` (signature presupposed) | `PaperI.FlatRealization`, `PrimitiveRealization.degree_two` | arbitrary nondegenerate symmetric `G` (`FPGeneral.fp_unique_general`, `GenMetric.tensor_pole_natural_gen`); block read in a sign frame that always exists (`Block.exists_sign_frame`), rotations or boosts on the plane (`block_power`) |
| 2.14.0 | `NoCouplingSupplied` | `PaperI.rigid_level_selected` | kept as the literal reading of clause (f) («no coupling exists», with the paper's definition of coupling); the stronger single-orbit reading tried in this round was withdrawn after audit (it fails on rigid levels with several orbits) |
| 2.14.0 | global continuity of the response (`resp_cont : Continuous resp`) | `CarrierModel` | made the chain inconsistent in D = 4 (audit round 3); replaced by continuity on the regular locus `Reg` (open dilation cone), with local history action and reciprocity at regular points; dilation of the response only on `Reg` |
| 2.14.0 | `block_hist` (nontrivial history of the block) | `PrimitiveRealization` | removed: `𝕂₀ = 0` from the annihilation of relabellings (`K_relab`, `K_const_kills`, `block_zero_of_const`); `block_unmarked` remains as the reading of clause (f) «no unrecorded response coordinate» on the Cauchy data of the block |
| 2.14.0 | translation invariance inside `K_symbol` | `PaperI.AnalyticRealization` | translations of flat coordinates fix `Ḡ` (`FlatRealization.trans`), `D_trans_invariant`; `R_resp` reading weakened to `K_symbol_of_trans` |
| 2.15.0 | `hmin` (least occupation energy) | `FieldFock.field_state_is_vacuum` | equivalent to `T = 1` and not the paper's argument (audit round 4); replaced by `FieldState` (quasi-free form, return invariance, purity: the reading of (a)/(f) «the uniform substrate records no difference before it has been generated»), linear term derived (`FieldState.ℓ_eq_zero`), `T = 1` from the cited purity criterion (`FieldState.is_vacuum`) |
| 2.15.0 | free `X`, `ρ`, `𝒢`, `Mf` in `ModeData` | `HistoryRealization.lorentzian` | the concrete helicity rotations `rotW` (irreducible, `rotW_irr`), the recorded inertia read on the block form at `ds`; `σ_tr` removed from `TTModeData` and derived from master theorem 5 inside `dimension_four` |
| 2.15.0 | `block_unmarked` | `PrimitiveRealization.block_degree_le_one` | replaced by `block_prim`: the symbol is a primitive unmarked candidate of the pole-content grading; `deg ≤ 1` from `minimal_spectral_closure_general` |
| 2.15.0 | global closed-history record and naturality | `CarrierModel.circ_recorded`, master theorem 3 | localized to the regular locus (`carrier_circulation_zero_on`, `relabelling_naturality_on`) |
| 22/12 | `circ_recorded` read on triangles only | `CarrierModel.circ_recorded` | read on every closed polygonal history of regular configurations (the paper's «closed regular history»); triangles are the case `[a, b, c, a]` (`triangle_recorded`); gives the vanishing periods and the single-valued action (`single_valued_action`) |
| 2.15.0 | `hpair` (data after the composite = data after the preparation) | `static_return_from_bareness`, `self_calibration_from_bareness` | split into the two bareness conditions of the paper: the bare preparation adds only the prepared datum (`hprep`), the bare reading adds no mark of its own, so the datum read is a datum of the state read (`hread`) |
| 2.15.0 | `hcal` (self-calibration on the strain block) | `dewitt_from_calibration` | derived from bareness and the prepared-state duality (`dewitt_from_bareness`); `htransv` stays as the reading «the retained block is a chart transverse to the relabellings» |
| 2.15.0 | `Reg` could contain `0` | `CarrierModel` | `zero_not_reg`: the configuration `0` carries no comparison and is not regular; the trivial witness now uses `Reg = {0}ᶜ` |
| 2.15.0 | `NoCouplingSupplied` (hypothesis equal to part (i) of the conclusion) | `rigid_level_selected` | removed; clause (f) enters once as the field `PrimitiveOperation.no_supplied_choice` (no supplied continuous choice at the realization), and «the realization lies in a level without a coupling» is derived from it and the non-isolated orbits of the other levels, as in the paper's proof |
| 2.15.0 | `ModeData.σ_AB` (equal transverse signs; with `n = 2` half of the signature) | `HistoryRealization.lorentzian` | replaced by the reading «the pole content of the mode is one irreducible block under the stabilizer of `ds`, `ξ`» (`ModeData.irr`); `σ_AB` derived (`ModeData.σ_AB`): on an indefinite transverse plane the null line `v vᵀ` is invariant under every unit Lorentz map (`boost_form`, `indefinite_tt_reducible`) |
| 2.15.0 | bareness (`hprep`, `hread`) as free hypotheses over arbitrary data types | `static_return_from_bareness`, `dewitt_on_realization` | read once as the structure `BarePort` over the carrier's recorded distinctions `Carrier.Dist` (`BarePort.static_return`); the realization DeWitt theorem takes a `BarePort` of `M.toCarrier` |
| 2.14.0 | `p = D − 2`, `U(0) ≠ 0` not stated | Corollary «scale-free primitive Hessian» | `PrimitiveRealization.exponent_eq`, `fp_coefficient_ne` |
| 2.14.0 | `hK` as polynomial symbol | `PaperI.FlatRealization.tensor_pole_model` | `R_resp` germ + homogeneity (`AnalyticRealization.K_poly`); degree two from the primitive block (`PrimitiveRealization.degree_two`) |
| 1.86.0 | `hYw : Y_ν = c w` | `neutral_descendant_hypercharge` | `Y_ν` is the weight of the phase action on the closure datum (`neutral_descendant_hypercharge_derived`) |
| 1.86.0 | `hfix`, path `γ` | `rotation_loop_null` | quaternion equivariance of `G_m` and path-component membership (`rotation_loop_null_Gm`) |
| 1.86.0 | `hcmp : E_cmp L = 𝒯L + C` | `tube_bounds` | `comparison_energy`, `tube_bounds_derived` |
| 1.86.0 | continuity of inversion (cited) | `schur_perturbation` | `schur_remainder_continuous` |
| 1.87.0 | `SphereTransitive` (transitivity of `SO(3)` on unit directions) | `unit_incidence_forced`, `qeg_unit_incidence`, `qeg_unit_quantum`, `later_papers_master`, `MoveStrength.unit_quantum` | proved (`sphere_transitive`, two Householder reflections); the hypothesis is removed from the master theorem |
| 1.87.0 | `hw`, `hYw` | `Principle.qeg_neutral_hypercharge` | weight of the phase action on the physical closure `T.A = 1` |
| 1.87.0 | first-order value `-1/5` | `node_impedance` | derived from the core characters (`FZinv_hasDerivAt`); `node_impedance_P2` uses only the reading rule (P2) |
| 1.87.0 | `Γ P_w = I/4`, `Γ P_{iw} = I/4` | `gluing_complex_line` | instantiated with the constructed gluing (`gluingMap_complex_line`) |
| 1.87.0 | remainder `ε = O(α³)` | `muon_ratio_series` | instantiated with the closed return `1 + α²/(1+3α)` (`muon_ratio_closed`) |
| 1.88.0 | `hlow`, `hup`, `hlim` (infimum bounds and limit) | `Recovery.infimum_gap` | `fixed_norm_gap`: fixed-norm infimum defined, competitor admissible, `recovery_cost`; only the Bogomolny bound (cited) remains |
| 1.88.0 | localized action, packing relation | `LambdaChain.lambda_identity` | derived from the carrier-ruler chart and the returned depth (`lambda_from_chart`) |
| 1.88.0 | the endpoint as a given root | `photon_endpoint`, `shadow_range` | roots supplied by `photon_outer_root` (`photon_endpoint_root`, `shadow_range_roots`) |
| 1.88.0 | `δ(G⁻¹) = -G⁻¹hG⁻¹`, Jacobi's formula (standard, assumed) | `raise_deriv` | proved (`hasDerivAt_inv_add`, `hasDerivAt_det_add`, `volume_variation`) |
| 1.89.0 | bounded source `|f_n| ≤ F` | `qeg_carrier_flow` | the source is the trace tadpole `3Θ + 18v_τ` of the coupling map plus the remainder; its bound follows from the fast variance on the window (`qeg_carrier_flow_coupling`) |
| 1.89.0 | fast Gaussian moments `Y_k` | `RelativeForm.relative_form_bound` | chi-square moments, cited (`CITED.md`) |
| 1.90.0 | the step equation of the coupling map | `qeg_carrier_flow_coupling` | derived from the Gaussian blocking: the fast expectation of the block quartic (Wick moments, cited) gives the blocked potential in closed form; the trace mass is its second derivative times the engineering factor `4` (`qeg_carrier_flow_blocked`) |
| 1.91.0 | `hflow`, `ht` (trace flow, tadpole sign) | `Gravity.Master.master_flow_v3` | from the Gaussian blocking (`master_flow_blocked`) |
| 1.91.0 | `hustep` (quartic drift) | `Gravity.Master.master_flow_v3` | from the second-order block beta and the shell majorant `7/512`, with `δ = 27(4M/m)(2M)(7/512)` (`quartic_step_derived`, `master_flow_full`) |
| 1.92.0 | window conditions `hN`, `hζη`, `hζ2`; contraction `|J_k| ≤ 1/4`; small-cell conditions `10B₀ < 1`, `4𝔎B₀² < (1-B₀)μ₀` | `master_flow_full` | at the carrier point: `carrier_window` (`U₀ = 9γ₄`), `engineering_factor`, `window_margin` (`B₀ ≤ 6.64·10⁻⁴⁶`), for `𝔎 ≤ 10³⁰`, `μ₀ ≥ 6.5·10⁻⁵²`, `η ≤ 10⁻¹²⁰` (`master_flow_carrier_point`) |
| 1.93.0 | `G_v ψ₀ = 0` (cube) | `CubeGauss.sector_gap` | on `L²(𝕋¹²)` in the character basis: gauge translations commute with the Kogut–Susskind Hamiltonian (`d₁d₀ = 0`), fix the simple positive ground state (its constant mode `∫ψ₀ > 0` carries no phase), and their generator gives `Ĝ_vψ₀ = 0` (`qeg_cube_neutral_ground`); Perron–Frobenius cited |
| 1.93.0 | relative bound `η ≤ 10⁻¹²⁰` of the higher-order quartic remainder | `master_flow_carrier_point` | the remainder is the tail of the Feshbach resolvent series (`Gravity.Feshbach.feshbach_higher_order`); `η = 18𝔎ε₁²/(1-ε₁)` with `ε₁ < 2.82·10⁻⁹³` (`eta_carrier`, `master_flow_carrier_derived`) |
| 1.93.0 | initial trace mass `μ₀ ≥ 6.5·10⁻⁵²` | `master_flow_carrier_point` | trace cell value fixed by the pole condition `4^{-n}μ_{τ,n} → 3ν` (`trace_cell_mass`) |
| 1.95.0 | form of the quartic block beta `δΛ = -(S + S' + S'')` with shell factors `𝒥_ab = (1/256) Σ_σ 1/(ω_aω_b(ω_a+ω_b))` | `Gravity.QuarticBeta`, `quartic_step_derived` | derived as the second-order shift of the zero-point energy of the fast modes at frozen retained field: Taylor coefficients of `√(D² + tG)` (`zero_point_second`), Walsh couplings with Haar overlap `1/8` (`haar_overlap`), two-propagator integral (`propagator_integral`), channel form (`block_beta_second_order`); zero-point energy `½ tr √K` and the analytic expansion of the square root are standard |
| 1.96.0 | step equation `hqstep` of the quartic coordinates | `master_flow_carrier_point` | extracted from the quartic form of the zero-point shift on the trace–shear plane (`step_from_zero_point`) |
| 1.96.0 | Feshbach norms `‖gv‖ ≤ ε₁`, `‖b‖‖gc‖ ≤ ε₁U₀`, identification of the remainder | `master_flow_carrier_derived` | the remainder is the chain of three or more insertions on the pair block; its bound follows from `ladder_remainder` with quartics in the window and the shell majorant (`rho_bound`, `etaLad_window`, `master_flow_carrier_ladder`) |
| 1.97.0 | Schur corrections `\|s_n\| ≤ 𝔎B_N²`, generated source `‖G_n‖ ≤ C B_N²` | `master_flow_carrier_ladder` | extracted Schur term of the retained–fast vertex with `A ≥ A₀ = H_{0,Q}` and relative mixing `B_N` (`schur_extraction`, `master_flow_carrier_schur`) |
| 1.97.0 | prefactor `C_*²/(1-νb₋)^{3/2} ≤ 9.0001` of `B_N` | `window_margin` | shear cell value of the bounded shear orbit `\|νb₀\| ≤ 10⁻⁹⁰` (`shear_compensation`, `master_flow_carrier_complete`) |
| 1.98.0 | operator-level relative mixing `(Wx)ᵀH_{0,Q}⁻¹(Wx) ≤ Δ B_N²\|x\|²` | `master_flow_carrier_complete` | fast gap `H_{0,Q} ≥ Δ ≥ s²`, vertex norm `\|Wx\| ≤ X\|x\|`, `X` bounded by the running quartic prefactor and the moments (`rel_from_vertex`, `relative_form_running`, `master_flow_carrier_vertex`) |
| 1.99.0 | vertex norm `\|Wx\| ≤ g_up C_*²(m₄/4 + 3m₂a₂/16 + m₃a₁/√8)\|x\|`; slow window moments `a₂ ≤ U₂`, `a₁ ≤ U₂^{1/2}`; trace-flow domain `y_n ≥ 0` | `master_flow_carrier_vertex` | `L²(P_r ⊗ P_f)` model of the fast sector: `W_{ij} = ⟨f_i, V(g_j ⊗ 1)⟩`, Bessel plus the weighted `L²` envelope bound (`vertex_operator`, `vertex_L2`), window states of retained energy `≤ N + 1/2` (`window_moments`), tadpole lower bound (`trace_domain`); in `master_flow_carrier_L2` |
| 2.00.0 | fast gap `H_{0,Q} ≥ Δ`, `H_{0,Q} > 0` | `master_flow_carrier_L2` | occupation basis of the fast oscillators, frequencies `≥ Δ` (`fast_block_gap`, through `eliminated_gap`) |
| 2.00.0 | extraction norms `ExtractionNorm (L_s) 𝔎`, `ExtractionNorm (L_g) C` | `master_flow_carrier_L2` | linear readings of the symmetric part with coefficient sums `≤ 𝔎`, `≤ C` (`extraction_norm_sym`) |
| 2.00.0 | shear domain `y^S_n ≥ -1/2` and boundedness | `master_flow_carrier_L2` | the bounded orbit in `[-1/4, 1/4]` of the pole conditions (Supp. Prop. `prop:qeguvpoleconditions`) |
| 2.00.0 | higher-order parts `\|r_n\|, \|r^S_n\| ≤ 1` | `master_flow_carrier_operator` | second-order estimate of the gapped fast ground state (cited, Kato) with the vacuum vectors bounded by the envelopes and the chi-square moments: `\|r_n\| ≤ 6.2·10⁸ γ` (`remainder_bound`, `remainder_numeric`, `master_flow_carrier_final`) |
| 2.01.0 | envelope of the running vertex by `g_up` | `master_flow_carrier_final` | positivity of the running quartics `u_i(n) ≥ 0`: quadrilinear norm of the running chart `≤ 54 g_up` (`T4_Lam_le`) and the binomial expansion of the running cell quartic (`Frun_eq`, `Frun_envelope`); in `master_flow_carrier_running` |
| 2.02.0 | cocycle `g`, `g_self`, `g_comp` as data | `PhaseCocycle` | built from regional frames of the torsors (`RegionalFrames.cocycle`); trivial in Lorentzian frames (`phase_bundle_trivial`) |
| 2.02.0 | weights `2`, `1` as the definition `rot` | `no_equivariant_two_one` | derived from the action of the rotation on `Sym²₀(ℝ²)` and on `ℋ_ph(k₀)` (`strain_weight_two`, `phase_weight_one`, `no_equivariant_TT_ph`) |
| 2.02.0 | `finrank W = 2`, `finrank H = 2` | `radiative_content` | `radiative_content_dim` on `sym0 × Hph` |
| 2.02.0 | homogeneity of the total action in `f` | `mixed_hessian_zero` | action `S₀(G) + S₂(G, a)` |
| 2.02.0 | `κ₂ = κ` | `one_relative_parameter` | no mixed block and a unique ratio from rotation invariance |
| 2.02.0 | readings `K_e = κ C(S_ph)`, `𝒢 = (κ C(S_E))⁻¹` written in the statement | `static_reciprocity` | stiffness of the prescribed datum and its inverse (`stiffness_reading`, `static_readings`) |
| 2.02.0 | mixed symplectic pairing `= 0`; agreement of characters | `symplectic_split`, `hbar_unique` | `mixed_pairing_zero` from the weights; `sector_central_character` from the restriction of the carrier representation |
| 2.02.0 | homomorphism `χ` of the frame dependence | `phase_bundle_trivial` | derived from the naturality of the induced phase frame (`frameChar`, `phase_frame_natural`, `phase_bundle_trivial_natural`) |
| 2.02.0 | invariance of admissibility under `a ↦ a + dθ` | `every_connection_admissible` | admissible values physical at a stage realizing the changes of frame (`every_connection_admissible_physical`) |
| 2.02.0 | uniqueness and transport of the quarter-turn, transitivity on rays | `circle_identification` | instantiated on `SO(3)` with Rodrigues rotations (`rod_equivariant`, `circle_identified_indep`, `one_circle_rays` with `sphere_transitive`) |
| 2.02.0 | closed grade `2` as a parameter | `derivClosure` | intrinsic first closed grade at the frame substrate (`firstAdmissible_two`, `derivClosureFrame`) |
| 2.02.0 | `ℋ_rad` defined as a product | `radiative_content_dim` | kernel of the joint operator with vanishing mixed blocks (`joint_kernel`, `radiative_joint`, `ttEquiv`) |
| 2.03.0 | mixed blocks `Y = 0`, `Z = 0` of the joint operator | `radiative_joint` | the joint operator is the second variation of `S₀(G) + S₂(G, a)` at the phase vacuum; its mixed blocks vanish by the homogeneity of `S₂` (`hessian_ker_split`, `radiative_joint_hessian`) |
| 2.03.0 | phase block equal to the Maxwell symbol | `radiative_joint_hessian` | computed from the Maxwell density on a plane wave (`maxL_secondVar`, `radiative_joint_maxwell`) |
| 2.03.0 | the normalizations `S_ph`, `S_E` as the strains of the readings | `static_readings` | any unit shear and any unit volume change give the same readings (`static_readings_intrinsic`) |
| 2.03.0 | common modulus of the blocks as a data `K = κ K̂` | `block_modulus_unique` | `K = κ K̂` from the bare return of a previous manuscript (`common_modulus_from_return`) |
| 2.03.0 | Hilbert source and divergence-free stress as two objects | `phase_field_variation`, `stress_covariant_divergence` | one tensor (`hilbert_source_eq_stress`, `Td_eq_TdM`) |
| 2.03.0 | small-cell condition and window at the carrier point (`h5`, `hsmall`, `hN`, `hζ`) | `master_flow_v3` | derived from the derived couplings (`carrier_iteration`); the one-step relations of the block map remain the hypotheses of the paper's theorem |
| 2.03.0 | constant `16/3` of Theorem *Uniform iteration* (iv) only for `r₀ = 0` | `canonical_size` | general `r₀` (`irrelevant_floor_beta`, `uniform_iteration`) |
| 2.04.0 | homogeneity `hS` of the phase action and its Maxwell form `S₂ G = maxL Z k₀ 0` | `radiative_joint_maxwell` | derived from the selected Lorentz-invariant quadratic form in `f` (`selected_phase_density`, `selected_plane_wave`, `radiative_joint_selected`) |
| 2.04.0 | the Maxwell density of the field equations as a datum of the selected action | `curved_maxwell_iff` | the selected density is the Maxwell density of modulus `Z = -2 q₃₃` plus a Levi-Civita term (`selected_flat_density`), which leaves the field equations unchanged on any metric (`vEL_add_top`, `curved_selected_iff`, `selected_flat_field_iff`) |
| 2.05.0 | `hH`, `hP` (the inversion commutes with the Hamiltonian and the slow projector) | `parity_chain` | the inversion about the centre of the `2³` block permutes the cells and leaves the retained coordinates unchanged; the Laplacians, the cube-graph Laplacian form and the storage `(κ/4)Σ_c(ξ_cᵀCξ_c)²`, `ξ_c = u/√8 + y_c`, are invariant; the block projector is the spectral projector of `H_f' ⊗ 1` at its ground energy (`parity_block`, `blockPot_inv`, `fastPot_inv`, `cubeLap_inv`, `spectral_projector_commute`) |
| 2.05.0 | `G < 38`, `E₀ < 37`, the reduction of `η_b` | `eta_carrier`, `generated_coeff_carrier` | variational bound with the 42 fast frequencies and the storage expectation, `E₀ < 36.4`; form ratio on the range of `Q` (`ground_energy_derived`, `storage_expectation`, `form_ratio_carrier`, `eta_derived`) |
| 2.05.0 | `hw`, `hT`, `hu`, `hv`, `hh` of Lemma S-coeff | `generated_coeff_carrier` | Leibniz weights, structured index set with `Bell(6) = 203`, ends from the pointwise factor bounds and the moments, products of chains with the interior factor from the form bound (e) (`leibniz_weights`, `term_count`, `end_L2`, `end_L2_quad`, `end_vector`, `chains_product`, `form_bound_e`, `interior_norm`, `GenCoeff.bound`) |
| 2.05.0 | `hcq`, `hcs`, `hgk`, `ht` | `carrier_iteration_coeff` | values of generated coefficients bounded under the scale window; tadpole from a pointwise nonnegative factor (`carrier_iteration_generated`, `tadpole_nonneg`, `window_of_step`) |
| 2.05.0 | `μ₀ = 3ν a₀` with `a₀ ≥ 1 - 10⁻⁴⁰`; `λ_{i,0} = (9, 6, 1) γ₄` | `carrier_iteration` | trace cell value from the pole condition (`trace_cell_value`); source ray of the closed return (`initial_quartics`) |
| 2.05.0 | `q₃₃ ≠ 0` | `radiative_joint_selected` | the phase block is the carrier form with `κ ≠ 0` (`q33_ne_zero`, `phase_block_ne_zero`, `modulus_ne_zero`, `radiative_joint_carrier`, master clause 23) |
| 2.05.0 | frame density versus coordinate density | `curved_selected_iff` | `f̂_{ab}f̂^{ab} = W^{μα}W^{νβ}f_{μν}f_{αβ}` for `W = eηeᵀ` (`frame_transport`, `frame_density_coordinates`) |

## Queue (inputs still to derive)

| Item | Statement | Hypotheses |
|---|---|---|
| Carrier and gravity flows | `master_flow_carrier_running` | standard results, cited with their applicability: the fast chi-square moments `‖\|y\|^k‖ ≤ Y_k/s^k` and the second-order perturbation estimate of the gapped fast ground state; model inputs of the paper: positivity of the running quartics, the window states (retained energy `≤ 1/2`, `γ₄ ≥ g_lo > 0`), the occupation form of the fast block, the bounded shear orbit in `[-1/4, 1/4]`; the numeric condition `𝔎Δ ≤ 10³⁰` on the finite extraction norm (the paper needs `𝔎_N < 4.6·10⁹⁶`) |
| Move strengths | `MoveStrength.strength_selected` | the four primitive values (characterization; values read elsewhere) |

## Consolidation (v1.94.0)

A structural comparison of every theorem statement of the library (`Expr` equality up to binder
names) found 20 statements proved twice. In each pair the later module now imports the earlier one
and reuses its proof: Paper V `bose_series`, `bose_integral`, `moment_three`,
`moment_three_integrable` (from Paper IV `Thermo`), `prod_zpow_sum` (Paper II `ScalingGluing`),
`descendant_ratio` (Paper IV `OneEnergy`), `character_relations` (`DarkSector`); Paper III
`symm_quad`, `posDef_symm` (`SchurSandwich`); `act4_act4`, `act4_one` (`FlatField`);
`action_unit_overlap` (Paper II); `bordered_elimination` (`EnergyReduction`); `row_pow_bound`
(`LiebRobinson`); `dd_neg'` (Paper II `Currents`); `invariant_scalar` (`Gravity.Consequences`);
`Gravity.Atlas.walsh_orthogonal` (Paper III `CubeCochain`); `three_fifths` (Paper III
`ExchangeGram`). Jacobi's formula and `δ(G⁻¹)` in `PaperIV.MixedMetricDerived` are now those of
`PaperII.Jacobi`, and the Feshbach series of `PaperV.RGInputs` is that of `Gravity.FeshbachSeries`.
In v1.95.0 `Gravity.Sandwich.pair_symm` reuses `FPGeneral.dot_sym`, the last statement of the list that was still proved twice.

| 2.06.0 | `hret` (`𝕂 = κ 𝕂̂`, the bare return reads the same datum) | `common_modulus_from_return` | selector clause: no physical observable distinguishes the returned reading from the recorded datum, so they are equal (`same_reading`, `bare_return_identity`, `common_modulus_bare`, master clause 5) |
| 2.07.0 | `hFP` (`ker blk₁ B = KerFP`, on all matrices) | `radiative_joint_carrier` | metric configurations restricted to symmetric tensors (`SymT`); the metric block is `κ` times the first variation of a nonzero quadratic action invariant under relabellings, so its coefficients are Fierz–Pauli (`fp_unique_null`, `lgen_eq_LFP`) and its kernel the Fierz–Pauli kernel (`fp_block_from_gauge`, `fp_block_kernel`, `radiative_joint_gauge`, master clause 23) |
| 2.07.0 | `hα` (`α ≠ 0`, free coupling) | `action_lorentz_force` | `α` is the charged-return coupling `alphaQEG` of Paper IV (`action_lorentz_force_qeg`, master clause 18) |
| 2.07.0 | `hG` (`𝒢 K_E = 1`, the Newton reading of [III] Thm 10.29) | `static_readings_intrinsic` | Paper III unit-source lemma: a force-type source reads the compliance `1/k` of its block, a prescribed flux the stiffness `k` (`force_cross_term`, `force_coefficient`, `flux_cross_term`, `flux_coefficient`); the energy monopole is a force and the charge a prescribed flux (`static_readings_derived`, master clause 20) |
| 2.08.0 | metric block `κ L_a` with relabelling invariance `hgauge` (v2.07) | `radiative_joint_gauge` | the metric block is `κ` times the second variation of the Einstein–Hilbert density of clause 15 (`einstein_quadratic_eq_fp`), whose relabelling invariance is proved (`fp_invariant_general`) (`radiative_joint_einstein`, master clause 23) |
| 2.08.0 | Coulomb coefficient read against an unrelated flux pairing (v2.07, audit) | `static_readings_derived` | the flux of a source is fixed by Gauss, `D = Gr w`, `⟨Gr x, Gr y⟩ = ⟨x, L y⟩`, so Newton and Coulomb are read against the same Green pairing (`flux_coefficient_gauss`, master clause 20) |
| 2.08.0 | `hv` (vertex form bound relative to `H_f'`) | `eta_derived` | tensor form bound through the spectral theorem (`tform_spectral`, `vertex_form_bound`); window bounds `3U₂^{1/2}`, `12U₂` of the compressed retained coordinates on the window of at most four quanta, by weighted AM–GM on the occupation edges (`RetainedWindow.ladK_bound`, `sqK_bound`, `mixK_bound`, `coord_eig`, `pair_eig`); carrier point (`eta_window`, `eta_carrier_window`) |
| 2.09.0 | `t`, `m` free reals in `eta_window` (audit v2.08: quasi-vacuous `hh`, `hgap`) | `eta_window` | fast forms `H`, `T`, `N` with `H = T + E₀N` and `T ≥ ΔN` on the range of `Q`; `t = ⟨x,(1⊗T)x⟩`, `m = ⟨x,(1⊗N)x⟩` (`eta_window_gap`) |
| 2.09.0 | `hE` (`E₀ < 36.4`) in the window chain | `eta_carrier_window` | chained from `ground_energy_derived` |
| 2.09.0 | `hF₁`, `hF₂` (fast form bounds, Lemma S-dressed (e)) | `eta_carrier_window` | derived from the Schrödinger form of `H_f'` (kinetic part plus expectations of the harmonic and quartic potentials): `form_bound_e`, `quartic_lower_window`, `harmonic_lower`, `Fpair_pointwise` (`fast_forms_derived`, `eta_carrier_fast`) |
| 2.10.0 | `hmetric` (metric block = κ × polarization of the Einstein action, imposed on the Hessian) | `radiative_joint_einstein` | read off the metric action: `S₀ = c₀ + κ·einsteinQuad`, whose second variation is computed (`quad_action_secondVar`, `radiative_joint_action`, master clause 23) |
| 2.10.0 | `hgapz` (gap of `H_f' - E₀` on the complement of `ψ₀`, Lemma S-dressed (b)) | `eta_carrier_fast` | Brascamp–Lieb (cited) in the ground-state representation, Hessian `W + ∇²v ≥ W ≥ 1` (`inv_quad_le`, `poincare_from_bl`, `hessian_lower`, `diag_lower`, `fast_gap`, `eta_carrier_BL`) |
| 2.11.0 | convexity of `v` behind `hHv`: its QEG input, the convexity of `H₄⁽⁰⁾` | `eta_carrier_BL` | derived on the whole scale window from `λ₂² ≤ 24λ₁λ₃` by the Hessian form along every line (`hess_nonneg`, `line_convex`, `cellQ_convex`, `H4_convex`, `H4_convex_window`); Feynman–Kac and Prékopa stay cited |
| 2.11.0 | audit v2.10: metric action centred at `0`, not at the background; state-dependent `μ`, `Hv`; duplicated frequencies `ω`, `wf` | `radiative_joint_action`, `fast_gap`, `eta_carrier_BL` | `S₀(G + h) = c₀ + κ·E(h)`; fixed `μ = ψ₀²` and `∇²v`; one frequency field `ω` for the harmonic part and the Hessian `W` |
| 2.11.0 | normalization of `H₄⁽⁰⁾` (×4 between eq. (Svertex) and l.166 of the CJP supplement) | `quartic_lower` | `quartic_lower_strong`: `κ⁻F₀ ≤ ¼H₄`, so the bound holds for both readings |
| 2.12.0 | normalization of `H₄⁽⁰⁾` (×4, v2.11) | `fast_forms_derived`, `eta_carrier_BL` | settled by Paper V: the running cell quartic is `(1/24)Q(Λ(u))` (`PaperV.QuarticStep`), equal to `¼Σ_c(λ₁τ⁴ + λ₂τ²s² + λ₃s⁴)` and to `κF₀` on the ray (`H4V`, `H4V_eq`, `H4V_ray`); the chain now uses `H4V`; CJP supplement l.166 corrected to this normalization |
| 2.12.0 | `hF₁`, `hF₂` were ray vertices (`κ⁺·Fu`, `κ⁺·Fpair`) | `fast_forms_derived`, `eta_carrier_fast`, `eta_carrier_BL` | the vertices are the Taylor coefficients in `u` of Paper V's running quartic (`vertex1_taylor`, `vertex2_taylor`), with `|vertex₁| ≤ κ⁺·FuAbs`, `FuAbs ≤ θF₀ + 9/(8θ)|y|²`, `|vertex₂| ≤ (27/16)κ⁺|y|²` and the form bound (e) (`grad1_bound`, `vertex1_bound`, `FuAbs_split`, `vertex2_bound`, `form_bound_running`); the couplings lie in the envelope by the window (`env_window`) |
| 2.12.0 | `hs4` (storage expectation `< 10⁻⁹⁰`) | `eta_carrier_vacuum` | derived from the Wick moments of the Gaussian fast vacuum in the character basis (`PaperV.Blocking.WickMoments`, `expect_D2`), covariance `1/(2ω_j)`, `ω_j ≥ 1`, so `⟨|y|⁴⟩ ≤ 462 ≤ Y₂²`, and `H4V ≤ (9γ₄/4)|y|⁴` (`H4V_upper`, `storage_from_vacuum`); Wick–Isserlis stays cited, as in Paper V |
| 2.12.0 | duplicate static readings (`UnitSource` beside Paper III's closure) | master clause 20 | rebased on Paper III, Lemma 10.28: force minimum `-(1/2K_E)⟨J, L⁻¹J⟩`, flux minimum under `BᵀD = J`, cross terms `-γ/K_E`, `K_eγ` (`PaperIII.force_energy`, `flux_energy`, `interaction_energies`, `static_readings_closure`); `UnitSource` removed |
| 2.13.0 | audit v2.12: `hs4def` used the ray couplings `λ(0)` while `H` carries `λ(n)` | `eta_carrier_vacuum` | storage of the step-`n` quartic, couplings in the envelope `κ⁺ₙ ≤ (11/10)γ₄` (`storage_from_vacuum` with `env_window`, `window_params`); the Rayleigh–Ritz bound `hvar` with the Gaussian trial state stays the variational input |
| 2.13.0 | audit v2.12: `vertex2` tied to the second variation only in prose | `vertex2_taylor` | `vertex2_taylor_pairs`: `½∂²H₄ = Σ_{i≤j} u_iu_j vertex₂(i,j)` over the 21 unordered pairs (`pair_sum`, `hess2_symm`, `card_pairs`); on the ray the vertices are the factors of eq. (Sfactors) (`vertex1_ray`, `vertex2_ray_diag`, `vertex2_ray_off`); off-diagonal bound `(3/8)κ⁺|y|² ≤ (C_*²/8)κ⁺|y|²` (`vertex2_bound_off`) |
| 2.13.0 | audit v2.12: static minima exported only as lower bounds; master clause dropped them | `static_readings_closure`, master clause 20 | attainment at `u = K_E⁻¹L⁻¹J` and at `D = BL⁻¹J` with `BᵀD = J` exported, and the clause keeps all conjuncts; dead `Fpair` removed |

## Correction (v2.05.0): invariance on the field strengths

In v2.03.0–v2.04.0 the hypothesis of `lorentz_phase_quadratic` (and of the theorems built on it in
`Unification.SelectedDensity`, `Unification.TopologicalTerm` and master clauses 16, 23, 25) asked
for Lorentz invariance of `quad q (coords A)` on every `4 × 4` matrix `A`. On non-antisymmetric
matrices this forces `q₃₃ = q₀₃ = 0`, so the clause on the selected density was vacuous. From
v2.05.0 the hypothesis is `LorentzStageInv2`, invariance on the antisymmetric two-tensors only, as
in the paper; `maxwell_form_inv2` shows that it holds for the Maxwell form, with `q₃₃ ≠ 0`.
| 22/12 | `pullAff`/`pullDiff`/`flow` asserted that every chart diffeomorphism is an automorphism of the stage (conclusion of Lemma «Configuration space» (ii)) | `FlatRealization`, `SectionRealization` | the fields now only say that relabellings act on configurations by pullback; the realization is the unmarked carrier (`unmarked : M.n = 0`, «points carry no label»), and membership in `Aut` is derived by `aut_zero` (`FlatRealization.mem_aut`, `pullAff_aut`) |
| 22/12 | `F_recorded`, `χ_pos`, `resp_recorded`, `circ_recorded`, `dil` (twice) and the action of the symmetries on increments entered as fields | `CarrierModel`, `ScaledRealization`, `UnmarkedSection` | replaced by the single postulate `CarrierModel.single`; all are theorems (`FirstCause.lean`, `Model.lean`) |
| 22/12 | `unmarked_state`, `selector` entered as fields | `UnmarkedSection` | replaced by `single_frames` and `single_scale`, the postulate assumed for the frames and the scale of the state; still conditions. `F_grade` remains a field, as the definition of the primitive comparison |
| 22/12 | the staged structures (`StagedOperation`, `StagedBlock`, `StagedOccupation`) and the grading by the rank of the occupation were not in the text | `ModeData`, `FieldState` | removed; the block enters as «unmarked primitive propagating block», the state by return invariance and the postulate for its contents |
| 22/12 | the exclusion of supplied coordinates was a clause of the definition of «primitive unmarked» | `Graded.PrimitiveUnmarked` | the definition is that of the text (complete data = those of the generated class); the exclusion is the theorem `Graded.supplied` |
| 22/12 | `stat` entered as a field | `FlatRealization`, `SectionRealization` | theorem, from the unforced law (`ResponseLaw`) |
| 22/12 | composite law, `htrans`, `hinv`, exact naturality `nat_R` and `pres_R` entered as fields | `BlockReturn`, `ReturnData` | the composite law is derived from the junction sentence, `hinv` from the definition of `𝒯`, `htrans` and `pres_R` from the postulate for the positions and for the recorded form, and exact naturality from naturality up to the orientation of the history and the connectedness of the rotations. `junction`, `single`, `cont`, `lin`, `single_form` and `nat_R` up to orientation remain fields |
| 22/12 | the return of the TT block was one of all tensors preserving the block (`pres`), and every orbit was a history (`hhist`) | `TTReturnData`, `TTModeData` | the return is one of the block; one returned datum is a history, and the rest follows by irreducibility (`tt_irr`, `tt_all_of_one`) |
| 22/12 | the derivative of the relabelling flow entered as a field (`flow`), with a clause on every configuration that is not in the text | `SectionRealization`, `FlatRealization` | theorem on sections, from the calculus of the configuration space; the extra clause is removed |
| 22/12 | `FieldReturn.block_nat` did not state that the return of `W_ξ` is the restriction of that of the field block, only its naturality | `FieldReturn` | stated and proved (`FieldReturn.retBlock_mode`) |
| 22/12 | the return of each mode block and that of the TT block were separate fields | `ChainData` | one return, that of the field block; the others are its restrictions (`FieldReturn.retBlock`, `ChainData.exists_tt`) |
| 22/12 | `pullDiff`: relabellings act by pullback | `ChartCarrier`, `ChartSection` | definition of the relabelling group; what remains is the continuity of the pullback (`cont`, `R_resp`) |
| 22/12 | `no_supplied_choice`: near the realization all candidates of its level are equivalent | `PrimitiveOperation`, `ComparisonOperation` | removed; from the postulate for the candidates of the level (`candidateWorld`) the level carries no coupling (`PrimitiveOperation.no_coupling`) |
| 22/12 | a nontrivial return implemented in the represented algebra | `internal_return_nontrivial` | removed; the form is recorded by the represented relations, from the postulate (`formWorld`) |
| 22/12 | **error in the commits `cda3c45`–`8995340` of this day**: `pullAff`, `pullDiff` asked the relabellings to act continuously by pullback on *every* function of the chart; no carrier satisfies this (the polynomial fields are eigenvectors of a dilation with unbounded eigenvalues), so `FlatRealization` had no instances and the theorems on it were vacuous | `FlatRealization`, `SectionRealization` | corrected to the regular sections of the text (l. 1646-1649, 1675-1680): `ChartField`, `RegularSections`; the proofs use only these fields; an instance is constructed (`Witness.flatSection`, `Witness.section_nonempty`, `Witness.flat_nonempty`) |
