# Paper III and its Supplement, statement by statement

Text: `III_v20261217_born_isotropia/QEG_Paper_III.tex` and `QEG_Paper_III_Supplement.tex` (the author's latest own version of Paper III; numbering of that file).

* **F**: the Lean statement is the one of the text, it is proved, and its starting point has been checked (each hypothesis is an earlier theorem, standard theory cited in `CITED.md`, a definition or realization, or a declared exclusion), down to `World.SingleSubstrate`;
* **S**: a Lean statement is there and proved (`CORRESPONDENCE.md`, section Paper III), but neither its match with the text nor its starting point has been checked yet. It must not be read as complete;
* **P**: partial, with the missing sentence named; **H**: something the text derives enters as a field, a hypothesis or a separate postulate; **N**: absent; **T**: definition or convention.

Results from a previous manuscript (environment `previous`) are rows: they are F once the row they cite is F and the wording matches.

## Citations of the long Paper II

By the author's decision (26/12/2026), `[QEGtwo, …]` in Paper III refers to the long Paper II
(`00_VIGENTE_alineado_20261031/II/QEG_Paper_II.tex`, numbering of that file). Its results are taken
from the AFLB audit (`AUDIT_PAPER_II.md`) when the content is the same; otherwise a module is
needed.

| Long II | Title | Audited counterpart |
|---|---|---|
| 6.4 | Natural return bundle over characteristic data | AFLB S309 (F) |
| 6.7 | Spacetime phase-frame torsor from carrier descent | AFLB 765 (F) |
| 6.8 | Transition cocycle and integral character lattice | AFLB 795 (F) |
| 6.10 | First-order regional phase comparisons are connections | AFLB 823 (T) |
| 6.13 | Reference connections are affine coordinates | AFLB 876 (T) |
| 6.14 | Independent tangent of the regional phase descendant | AFLB 906 (F) |
| 6.15 | Stagewise phase provenance | AFLB 971 (F) |
| 6.18 | Minimal phase-response closure | AFLB 1080 (F) |
| 6.21 | Maxwell seed from minimal physical closure | AFLB 1106 (F) |
| 6.22 | Integer character source and conserved current | AFLB 1137 (F) |
| 6.23 | The phase stiffness is measured in the action unit | AFLB 1160 (F) |
| 6.24 | Maxwell infrared classification | AFLB 1184 (F) |
| 6.25 | Common-cone electromagnetic constitutive reduction | AFLB S142 (F) |
| 6.26 | Static phase-response Green law | AFLB S189 (F) |
| 7.2 | The Maxwell infrared seed has one coefficient | AFLB S436 (F) |
| 8.2 | Derived tensor projection and its universal infrared residue | AFLB 1383 (F) |
| 8.3 | Einstein–Hilbert kinetic action from minimal physical closure | AFLB 1455 (F) |
| 8.4 | Generated vacuum-density extension | AFLB 1502 (F) |
| 8.6 | Einstein second variation reproduces the Fierz–Pauli seed | AFLB 1580 (F) |
| 8.11 | One carrier, one total Hilbert source | AFLB 1622 (F) |
| 8.12 | Reference-source normal form | AFLB S1201 (F) |
| 8.13 | Quadratic phase-energy–Hilbert naturality | AFLB 1654 (F) |
| 9.4 | Coefficient-level closure of the Einstein recursion | AFLB S1095 (F) |
| 10.3 | Restriction of the unique carrier action character | AFLB 2044 (F) |
| 10.4 | Gravitational Weyl representation of the same carrier | AFLB 2076 (F) |
| 10.5 | QEG quantum–Einstein bridge | AFLB 2184 (F) |
| 13.2 | Static same-datum primitive return from reflexivity | AFLB 2498 (F) |
| 13.3 | Exact datum-covariant Riesz storage law | AFLB 2540 (F) |
| 13.5 | Exact quartic closure of the primitive single extension | AFLB 2636 (F) |
| 15.2 | The isotropic shear block is massless | none: module needed |
| 15.3 | Carrier-response provenance of downstream coefficients | none: module needed |
| 15.7 | Representation hierarchy for carrier descendants | none: module needed |
| Eqs. (8.25), (12.6), Def. 15.4 | equations and definition | read at the citing row |

Total: F 90, S 56, P 22, H 0, N 54, T 0 (222 statements). Main paper: F 72, S 56, P 21. Supplement: F 18, P 1, N 54, T 0.


## Main paper

| l. | Statement | Lean | Verdict | Missing, or to check | Nonvacuity |
|---|---|---|---|---|---|
| 708 | Proposition 3.3: Constitutive necessity inherited from primitive congruence | Paper I rows 708, 729, 743, 824 (F): `internality_of_postulate`, `weight_of_postulate`, `extension_of_postulate`, `rigid_level_of_postulate`; `no_sectoral_factor` | P | Unrecorded weights, selectors, moduli and silent extensions are excluded by the Paper I rows (F). Missing: the exhaustion of the origins of a local bulk coefficient, cited as `[QEGtwo, Theorem 15.3]` (numbering of the long Paper II, not the audited AFLB text) |  |
| 759 | Proposition 3.5: Coordinate invariance of normalized residues | `residue_invariant`, `residue_chain_invariant`, `adjoint_convention_trivial` (`PaperIII/ActionResponse`); Paper I row 2054 (F, cotangent source pairing) | F | Passive rescaling `a ≠ 0` is the supposition of the statement; the dual pairing is Paper I row 2054 |  |
| 824 | Theorem 4.1: Degree ledger | `lab_quotient`, `degree_table` (`PaperIII/LabQuotient`); `degree_ledger`; Paper I row 3645 (F) | P | Mechanical degrees from Paper I row 3645 (`hmech`); charge degree one as the transported carrier coordinate (definition); temperature from `F_T` of degree zero (`hFT`), which rests on the thermal-determinant theorem (`k_tr = (μ/c²)F_T`, row of Thm `qegmainthermaldeterminant`, still S). F once that row is F |  |
| 865 | Theorem 4.2: Laboratory-dimension quotient behind the rank-one grading | `lab_quotient`, `degree_table` (`PaperIII/LabQuotient`); Paper I row 3645 (F) | P | `π_QEG` on all five generators and the table of examples are proved (`lab_quotient`, `degree_table`); `φ(Θ) = 1` rests on `hFT` as in row 824 |  |
| 950 | Theorem 4.4: Intrinsic/SI separation and typed-section covariance | `chart_rescaling` (`PaperIII/DegreeLedger`), `degree_zero_invariant` (`PaperII/ScalingGluing`), `no_sectoral_factor`; Paper I row 729 (F) | P | Steps 2–3 are carried by the cited pieces; step 1 (the degrees) depends on row 824 |  |
| 1118 | Proposition 4.5: Joint descent of state-dependent data | `no_sectoral_factor` (`PaperIII/DegreeLedger`); Paper I row 729 (F, `weight_of_postulate`) | F | A sectoral factor on one row of one returned invariant is an unrecorded weight, excluded by Paper I row 729; `no_sectoral_factor` gives `c = 1` on a nonzero descendant |  |
| 1172 | Proposition 4.6: Universal torsional carrier response | `TorsionalPort.K_eq`, `κ_universal`, `mode_independent` (`PaperIII/TorsionalChain`); Paper I `self_calibration_from_bareness`, row 3414 (`pullback_modulus`), row 1943 (F) | F | On the carrier torsional block with its bare port (Paper I static clause), in an orthonormal chart of the return plane (`g_J = 1`, definition), the response is `K_tor = h_T = κ • 1` with `κ` the carrier modulus (`K_eq`, by `self_calibration_from_bareness`; `κ > 0`, Paper I row 1943); universality: the block Hessian is the pullback of the carrier Hessian `κ_c K` (one modulus inherited by blocks, Paper I row 3414), so `κ_tor = κ_c` (`κ_universal`). Mode independence: moduli on modes related by an isometry carry one description (reading), and the postulate with the transitivity of isometries on unit vectors (`Submodule.reflection_sub`) makes `κ` one number (`mode_independent`). The degree `−1` waits for row 824; the torsional modulus is the unique carrier modulus: `permeability_chain` (row 5874) joins `T.κ` with the G&E modulus of `calibration` (Paper I row 3414), so there are not two unrelated `κ` |  |
| 1238 | Lemma 4.7: Primitive integral-character source is fixed by winding | `circulation`, `circulation_fixes_source` (`PaperIII/ActionResponse`), `primitive_source_unique` (`PaperIII/TorsionalScalar`) | F | `‖j₁‖ = 1` and `∮ j₁ = 2π`; uniqueness: the general equivariant degree-zero unit source of the plane is `α·radial + β·angular` (definition), and unit norm with unit winding give `β = 1`, `α = 0` |  |
| 1313 | Proposition 4.8: Carrier-distinguished primitive response circle | `TorsionalPort.resp_eq`, `response_norm` (`PaperIII/TorsionalChain`); rows 1172, 1238 | F | `a₁ = K_tor⁻¹ (J e)` is `κ⁻¹ J e`, of squared norm `ℓ_ap² = κ⁻²` for every unit `e`, with `κ` the carrier modulus of row 1172 |  |
| 1370 | Theorem 4.10: Hessian--canonical bridge and primitive action period | `TorsionalPort.action_period` (`PaperIII/TorsionalChain`); `canonical_action`, `action_ge_area`, `action_eq_area_iff` (`PaperIII/ActionResponse`); Paper I `self_calibration_from_bareness` (F); row 1313 | F | Canonical action `½[g(a,a)+g(b,b)] ≥ ω_⊥(a,b)`, equality on the circular orbit (`ActionResponse`); on the primitive circle of the carrier, `J_* = ℓ_ap²` (`action_period`) |  |
| 1461 | Corollary 4.11: Primitive action character and metrological covariance | `action_ratio_covariant` (`PaperIII/ActionResponse`); Paper I row 962 (F, `phase_faithful`); row 1370 | F | Compact quotient and unit winding from Paper I row 962; passive rescaling leaves `ħ/ℓ_ap²` and dimensionless outputs unchanged; `ħ = ℓ_ap²` is row 1370 on the carrier |  |
| 1518 | Proposition 5.1: Completeness of the resolved Weyl event algebra | `selfAdjoint_scalar`, `commutant_eq_scalars`, `bicommutant_eq_univ`, `spectral_plus_one` (`PaperIII/WeylCompleteness`, `RecordsBorn`); Paper I row 4143 (F, `weyl_system_unique`) | F | Irreducibility of the regular Weyl representation is Paper I row 4143; bicommutant of an irreducible `*`-set is everything |  |
| 1560 | Proposition 5.2: Prepared-ray stabilizer of the resolved event algebra | `conj_hom`, `conj_orthogonal`, `conj_selfAdjoint`, `conj_prepared`, `pair_unitary`, `phase_align`, `stabilizer_transitive` (`PaperIII/RecordsBorn`) | F | Mathematical content; the unitary `U` is the supposition |  |
| 1666 | Lemma 5.3: A resolved record is determined by its projector | `record_frame_independent`, `spectral_plus_one` (`PaperIII/RecordsBorn`) | F | `A_P = 2P − I` depends on `P` alone |  |
| 1692 | Lemma 5.4: Prepared-record quotient and its scalar consequences | `rankOne_absorb`, `prepared_record_laws` (`PaperIII/RecordsBorn`) | F | The hypotheses are the definition of an outcome weight of a preparation |  |
| 1770 | Theorem 5.5: Unique positive scalarization: the Born rule | `born_chain`, `PreparedRecord.stabilizer_natural` (`PaperIII/BornChain`); `born_from_isotropy` (`PaperIII/BornIsotropy`) | F | Outcome weight of a preparation (definition, Lemma 5.4) and the reading that presentations related by a unitary fixing the prepared ray carry one description of the record (Prop 5.2); the postulate of the chain (`pair_eq`) gives the stabilizer naturality and `born_from_isotropy` the rule, on a three-dimensional resolved sector as in the statement. No use of `QEG/Principle` |  |
| 1909 | Corollary 5.6: Density-operator representation of prepared mixtures | `trace_mul_rankOne`, `prepared_mixture` (`PaperIII/BornIsotropy`); row 1770 | F |  |  |
| 1960 | Corollary 5.7: Local irreversibility of an exported record | `exported_record`, `local_commutes` (`PaperIII/RecordsBorn`) | F | An operator localized in `c` commutes with `P_E` (`local_commutes`), whence the vanishing matrix element |  |
| 2036 | Lemma 6.1: Ordered-index Maxwell coefficient and Euler--Lagrange operator | `ordered_index_coefficient`, `action_variation`, `stationary_iff` (`PaperIII/ResidueChain`) | F | Mathematical content: ordered-index sum and Euler–Lagrange operator of `−(c/2)‖F a‖² + ⟨j,a⟩` |  |
| 2097 | Corollary 6.2: Location of the carrier-to-phase factor | `stationary_iff` (`PaperIII/ResidueChain`) | F | The factor `c` enters only as `c⁻¹ j` |  |
| 2120 | Theorem 6.3: Closed-cell boundary-pair Hilbert structure | `cross_term_chain` (`PaperIII/SectionSixChain`), `cross_term_vanishes` | F | The cross term read on every phase presentation of the leg pair is one number by the postulate (reading: nothing recorded fixes the relative phase), so it vanishes |  |
| 2174 | Lemma 6.4: Exact gluing induces the Haar conditional expectation | `gluingMap`, `gluingMap_invariant`, `gluingMap_fix`, `gluingMap_idem`, `gluingMap_quarter` (`PaperIII/PhaseCell`); `gluing_number`, `cellWorld`, `unmarkedWorld` (`Unification/Chain/PhaseSeed`); G&E row 306 (F) | F | Invariance of the gluing map under `U(2)` and identity on what carries no presentation come from the readings `cellWorld`, `unmarkedWorld` and the postulate (`gluing_number`); the Haar average is then forced |  |
| 2332 | Corollary 6.5: Complex-line and phase-generator projectors | `complex_line_projector`, `gluing_complex_line` (`PaperIII/ResidueChain`) | F | Mathematical content |  |
| 2373 | Theorem 6.6: Carrier-to-phase quarter response; identity $\mathsf G_{1/4}$ | `gluing_number` (`Unification/Chain/PhaseSeed`), `carrier_quarter` (`PaperIII/PhaseCell`); G&E row 306 (F) | F | `G_{1/4}`: matrix element `1/4` of a phase generator, from the postulate |  |
| 2403 | Lemma 6.7: Coherent-frame contraction of the compact phase cell | `frame_contraction`, `fubiniStudy*` (`PaperIII/FubiniStudy`) | F | Haar (unitarily invariant) measure on the frame sphere with the Fubini–Study mass `π` (definition of the measure) |  |
| 2496 | Proposition 6.9: Unit-flux residue | `green_number` (`Unification/Chain/PhaseSeed`); `fundamental_solution`; G&E row 306 (F) | F | `N_Δ = 1/(4π)` from the unit-flux field |  |
| 2535 | Proposition 6.10: One-boundary character of the primitive localized storage channel | `no_scale_free_weight` (`PaperIII/ResidueChain`) | F | A scale-free radial weight is not integrable; the localized channel carries one boundary |  |
| 2577 | Lemma 6.11: Isotropy fixes the primitive storage domain | `storage_ball` (`Unification/Chain/PhaseSeed`), `storage_domain_ball`, `rotation_transitive` (`PaperIII/ReturnBlock`) | F | Support is a ball, from the readings `supportWorld` and the postulate |  |
| 2600 | Lemma 6.12: Classification of the unmarked order-zero storage functional | `ultralocal_chain`, `storage_refinement_neutral` (`PaperIII/SectionSixChain`) | F | Order zero: no coupling of distinct cells (definition); one coefficient by the postulate on the reading of the self-storage coefficients (`factorWorld`); refinement invariance `storage_refinement_neutral`. Nothing from `QEG/Gravity` or the older layer is used |  |
| 2627 | Lemma 6.13: Unique homogeneous order-zero storage profile | `storage_profile` (`Unification/Chain/PhaseSeed`) | F | Uniform profile of least storage |  |
| 2650 | Corollary 6.14: Bulk domain of the primitive storage residue | `shell_norm_bound_neutral` (`PaperIII/SectionSixChain`) | F | Mathematical bound of the surface shell |  |
| 2712 | Proposition 6.15: Spherical capacitance residue | `storage_enclosed`, `storage_number` (`Unification/Chain/PhaseSeed`); G&E row 306 (F) | F | `N_C = 12π/5`, `σ_C = 3/5`, from the postulate |  |
| 2781 | Theorem 6.16: Complete residue factorization of the primitive one-pass phase response | `PhaseCarrier.z_product`, `z_eq` (`Unification/Chain/PhaseFast`), `seed_value` (`PhaseSeed`); G&E row 306 (F) | F | `z = N_g N_Δ N_C^{-1/2} = (1/16π)√(5/12π)` |  |
| 2878 | Theorem 6.17: Derived conservative and amplitude-level invariants | `conservative_capacity`, `amplitude_square` (`PaperIII/ResidueChain`); row 2781 | F | Arithmetic on the derived residues |  |
| 2951 | Theorem 6.18: Primitive intrinsic charge-lattice generator | `faithful_character_iff` (`PaperIII/ResidueChain`); Paper I `phase_descends`, `character_integer` (F) | F | Unit winding of the faithful character |  |
| 3001 | Corollary 6.19: Normalization invariance of the fine-structure seed | `residue_chain_invariant` (`PaperIII/ActionResponse`) | F | Contragredient rescaling along the chain |  |
| 3020 | Theorem 6.20: Primitive transverse phase-response coefficient | `PhaseCarrier.bare_stiffness`, `pass_flux` (`Unification/Chain/PhaseFast`); G&E row 330 (F) | F | `4πZ⁽⁰⁾/ħ = 1/z` |  |
| 3073 | Corollary 6.21: Primitive return clock | `return_clock` (`PaperIII/ResidueChain`) | P | `ω = c/ℓ_ap` is arithmetic; it must be stated on the torsional port (`TorsionalChain`, `ℓ_ap = κ_tor⁻¹`) with the orbit speed equal to the cone slope (declared exclusion `oneCone` of CJP's `ActionCell`), once `ActionCell.κ` is tied to `TorsionalPort.κ` |  |
| 3233 | Theorem 6.23: Operator first-return identity and scalar renewal | `PhaseCarrier.returned_sum`, `dressed_stiffness` (`Unification/Chain/PhaseFast`); G&E row 331 (F) | F | Renewal `α_ret = z/(1 − z u)` and `1/α_ret = 1/z − u` |  |
| 3363 | Lemma 6.24: Gram-normalized rank-one spectral residue | `gram_normalized_isometry` (`PaperIII/ResidueChain`) | F | Mathematical content |  |
| 3389 | Lemma 6.25: The Schur excursion is the one-pass chain | `schur_excursion`, `schur_excursion_nonneg` (`PaperIII/ResidueChain`) | F | Mathematical content (self-adjoint blocks are the supposition) |  |
| 3471 | Proposition 6.26: Primitive Cayley transfer forced by the carrier boundary pair | `transfer_cayley`, `incoming_eq`, `transfer_directed`, `cayley_eq` (`Unification/Chain/PhaseFast`) | F | The boundary pair forces the Cayley transfer, from the reading `BoundaryTransfer` and the postulate |  |
| 3593 | Theorem 6.27: Uniqueness of the primitive passive reciprocal return | `DirectedAmplitude.scalar`, `transfer_directed`, `transfer_cayley` (`Unification/Chain/PhaseFast`); `cayley_return_properties` | F | Uniqueness: a directed linear amplitude is scalar and the reciprocal passive one is the Cayley transfer |  |
| 3644 | Theorem 6.29: Cayley--Feshbach closure of the primitive return | `PhaseCarrier.first_cayley`, `fast_gram`, `gen_moments` (`Unification/Chain/PhaseFast`) | F | Cayley–Feshbach closure: first return `⟨b, C b⟩` with the Gram moment of the fast image |  |
| 3734 | Corollary 6.30: Primitive fine-structure return | `PhaseCarrier.return_window` (`Unification/Chain/PhaseFast`); G&E row 363 (F) | F | `137.035998 ≤ α_ret⁻¹ ≤ 137.036` |  |
| 3789 | Proposition 6.32: Primitive residue identities | `residue_identities` (`PaperIII/ResidueChain`); rows 2712, 2781 | F | Arithmetic on the derived residues |  |
| 3857 | Theorem 7.1: Trace channel from the natural carrier volume | `det_one_add_smul_deriv`, `jacobi_log_det` (`PaperIII/TraceShear`); Paper I `density_of_natural` (row 1590, F), `invariant_contra_scalar` (F) | F | `δ log μ_G = ½ tr(G⁻¹h)` (`jacobi_log_det`); the natural density is Paper I row 1590; a frame-natural linear scalar of `h` from `G` alone is a multiple of `tr(G⁻¹h)` (`invariant_contra_scalar`) |  |
| 3895 | Lemma 7.2: Frame record of the homogeneous trace | `trace_line_weight` (`PaperIII/TraceShear`) | F | `δΓ = h` for a fixed frame and the Hilbert–Schmidt comparison of the record block are definitions; the trace line has weight `d` |  |
| 3964 | Corollary 7.3: Typing of the thermal record | `dewitt_trace` (`PaperIII/TraceShear`) | P | Arithmetic only (`−3/2`); the exclusions by contradiction (null record, scalar record, cross weight) rest on Supp lemma «thermal baseline Hessian», `thm:traceschur` and `prop:tracefactor` (Section 8), not yet audited |  |
| 4005 | Lemma 7.4: Hessian trace source--record contact | `trace_contact` (`PaperIII/TraceShear`); `trace_source` (`Unification/Chain/PhaseFast`) | F | `g_Θ = D_Θ*1 = (√3/2) b_Θ` and the source–record pairing; mathematical content with the definitions of `B_Θ`, `D_Θ` |  |
| 4080 | Theorem 7.5: Trace--shear source record | `trace_source`, `recordQ_eq`, `comp_shear`, `CellStorage.oneShear` (`Unification/Chain/PhaseFast`); `trace_shear_split`, `source_family_norm` (`PaperIII/TraceShear`) | F | (i) by Schur's lemma (cited) an equivariant record is `ρ τ² + w |S|²`; the trace slot is the differential of the coupling, `tr E = √3 τ`, so `ρ = 3` (`trace_source`, `recordQ_eq`); the shear weight `w = 1` is the declared exclusion `oneShear` (Riesz map of the comparison on `𝟓`) |  |
| 4260 | Corollary 7.6: Spatial dimension of the closed return | `return_dimension` (`PaperIII/TraceShear`) | P | `return_dimension` takes `ρ = d` and `2ρ² = 18` as hypotheses: the first is the trace-slot coupling in `d` dimensions (generalization of `trace_source`), the second the second-depth coefficient; both must be derived |  |
| 4312 | Proposition 7.7: Generated trace--shear Riesz storage and the $(9,6,1)$ ray | `stored_quartic`, `CellStorage.coeff`, `leastE_eq`, `least_storage` (`Unification/Chain/PhaseFast`); `source_ray` (`PaperIV/Carrier`); row 4080 | F | Same-datum least storage of `Q₂ = 3τ² + |S|²` gives `c₄ Q₂²`, the ray `(9, 6, 1)` |  |
| 4432 | Lemma 7.10: One primitive relation per direction | `endpoint_characters`, `network_blocking`, `relation_blocking`, `netL_psd`, `netL_const` (`PaperIII/RelationBlocking`); `series_elimination`, `chain_elimination`, `parallel_relations` (`PaperIII/TraceShear`); Paper I rows 2141, 2176, 743 | F | (i) `endpoint_characters`; (ii) `network_blocking`: the network is a finite set of relations, each `κ_e(u_a − u_b)²` with `κ_e > 0` (relation coefficient; its sign is the declared exclusion `Incidence.positive`, see the list below), so `L ≥ 0` and `L·1 = 0` are proved (`netL_psd`, `netL_const`), not assumed; the two endpoints joined by the network (connectivity, supposition of the statement) give `κ_eff > 0` (a zero-energy extension of the odd boundary vector would be constant along the network); the interior block definite: declared exclusion of a further zero of the reduced static Hessian (Paper I rows 2141, 2176); (iii) Paper I row 743 (`extension_recorded`) |  |
| 4531 | Theorem 7.12: Exact two-endpoint Schur reduction and endpoint algebra | `endpoint_form_neutral` (`PaperIII/SectionSevenChain`); Paper I row on the Newton–Hooke normal form (F) | F | Exchange-symmetric endpoint form vanishing on constants is `K_∂ = κ(I − T)`; mathematical content |  |
| 4618 | Theorem 7.13: Primitive additivity of the Haar-compressed incidence Hessian | `atlas_spectrum` (`Unification/Chain/PhaseFast`) | F | From the reading `Incidence.directions` and the postulate the three relation coefficients are equal and the generator is `2κ|σ|` on Walsh characters |  |
| 4669 | Theorem 7.14: Exact normalization of the first-Haar insertion | `vertex_spectrum`, `walshEig` (`PaperIII/CubeSpectra`), `atlas_spectrum` (`PhaseFast`), `PhaseCarrier.z_eq`; row 2781 (`z = α_prim`) | F | `A = Σ P_{−,i}` has eigenvalue `|σ|`; the excursion through the phase line is `N_g N_Δ N_C^{−1/2} = α_prim` |  |
| 4735 | Lemma 7.15: Cubic orbit classification | `cubic_classification`, `primitive_locality` (`PaperIII/CubeOrbits`); `incidence_orbit_form` (`PaperIII/CubeOrbitsChain`); `orbit_eigenvalues`; `Incidence`, `atlas_spectrum` (row 4618) | F | Translation invariance ⇒ convolution `M x y = m(x + y)`; axis permutations transitive on each Hamming weight (`perm_orbit`, decided) ⇒ `m` depends on the weight; the mean condition fixes the diagonal; `M = Σ a_r A_r`. Eigenvalues by `orbit_eigenvalues`; with the generator `2κ|σ|` of row 4618, `primitive_locality` gives `a₁ = κ`, `a₂ = a₃ = 0`; final statement on the chain: `incidence_orbit_form`, the incidence operator of the world's cell (`Incidence`, equal coefficients by the postulate) is `κA₁` and its orbit coefficients are unique, `a₁ = κ`, `a₂ = a₃ = 0` |  |
| 4793 | Theorem 7.16: Generation of the primitive homogeneous extension | `homogeneous_chain` (`PaperIII/SectionSevenChain`); `SameDatumPort.storage`, `PrimitiveExtension.exact_quartic` (`PaperII/SameDatum`, AFLB rows 2540, 2636 = long II 13.3, 13.5); `exact_quartic_closure` (`PaperII/Quartic`) | F | Bare storage `c₄Q²` from the same-datum chain; homogeneity: a position-dependent coefficient read where no origin is recorded is one number (`originWorld`, postulate) |  |
| 4821 | Theorem 7.17: Canonical homogeneous scale-free finite representative of the derived primitive extension | `incidence_multiplicities`, `orbit_eigenvalues` (`PaperIII/ReturnBlock`) | P | The canonical block (one even and one odd coordinate per incidence, tensor composition) depends on rows 4432 and 4735 |  |
| 4862 | Theorem 7.18: Canonical three-direction incidence atlas | `incidence_multiplicities` (`PaperIII/ReturnBlock`), `freq_eq` (`Unification/Chain/PhaseFast`) | P | Counting and frequencies `√|σ|` are proved; unitary equivalence of every canonical representative to `{0,1}³` depends on row 4821 |  |
| 4924 | Theorem 7.19: Restriction of the unreduced carrier to the alpha fast block | `diagonal_commutes_projector` (`PaperIII/ReturnBlock`); `pair_state`, `freq_eq` (`PhaseFast`) | P | The restriction `⊕[−½Δ_σ + (|σ|/2)|X_σ|²]` is not stated; depends on the relational carrier of the Supplement (N) |  |
| 4987 | Theorem 7.20: Fine-structure operator closure of the canonical homogeneous vacuum | `PhaseCarrier.return_window`, `fast_gram`, `gen_moments` (`Unification/Chain/PhaseFast`); G&E row 363 (F) | P | The closed return and its window are derived on the cube atlas; the canonicity of that atlas is row 4862 (P) |  |
| 5172 | Theorem 7.22: Dressed electromagnetic identification of the scalar return | `em_identification`, `action_renewal`, `rest_iff` (`Unification/Chain/StaticConstants`), `PhaseCarrier.dressed_stiffness` (`PhaseFast`); G&E rows 331, 334 (F) | F | Exact elimination of the positive complement and identification `α = α_ret` |  |
| 5337 | Corollary 7.23: Dressed damping character of the scalar return | `dressed_damping` (`PaperIII/RecordsBorn`); `survival_limit`, `survives_eq` (`Unification/Chain/PhaseHistory`); `PhaseCarrier.returned_sum` (`PhaseFast`, row 3233) | F | The dressed local update `I − δα_ret I` gives by the Chernoff product the semigroup `exp(−α_ret t)` (`survival_limit`, `dressed_damping`), decay per traversal `ζ_ret = α_ret`, with `α_ret` the return of row 3233 |  |
| 5371 | Theorem 7.24: Rigidity of the scalar-return data | `incidence_multiplicities`, `trace_shear_split` (`PaperIII/ReturnBlock`) | P | Composite of rows 4080 (F), 4862 (P), 4260 (P) and the history and Cayley rows |  |
| 5423 | Proposition 7.25: Discrete data of the return | `moment_normalization`, `second_depth_moment` (`Gravity`) | P | Composite; inherits rows 4260 and 4862 |  |
| 5461 | Theorem 7.26: Unitary universality of the canonical homogeneous return | `resolvent_trace_unitary` (`PaperIII/ReturnBlock`) | P | Unitary invariance of traces is proved; inherits row 4821 |  |
| 5542 | Proposition 8.1: Order-zero Maxwell impedance identities | `maxwell_impedance` (`PaperIII/CubeCochain`); long II 6.25 = AFLB S142 (F, common-cone constitutive reduction) | F | Response identities of one quadratic phase Hessian with common cone; algebra |  |
| 5615 | Theorem 8.3: Directional dual response of the returned scalar character | `directional_dual_response`, `isotropic_compliance` (`PaperIII/DualResponse`); rows 4669, 5874 | F | `D_i K_i J_i = α_prim` (row 4669); the constitutive map exchanges the charts and inverts the coefficient (row 5874); `C_i = α⁻¹ I_{L_i}`, `C_sp = α⁻¹ I₃` (`isotropic_compliance`) |  |
| 5683 | Lemma 8.4: Natural-volume factorization of the spatial compliance | `volume_pullback`, `bulk_compliance` (`PaperIII/CubeCochain`) | F | Determinant of the pullback of the natural volume; mathematical content |  |
| 5741 | Theorem 8.5: Unique volumetric torsional exponent | `volumetric_exponent`, `bulk_compliance` (`PaperIII/CubeCochain`); rows 5615, 5683, 5874 | F | `C_bulk = det C_sp = α⁻³` (rows 5615, 5683); torsional modulus = permeability (row 5874); normalization `K_μ` (row 5812): `μ⁽⁰⁾ = K_μ α³` |  |
| 5776 | Lemma 8.6: Primitive angular period of the torsional character | `angular_period` (`PaperIII/CubeCochain`); Paper I `phase_faithful` (row 962, F) | F | Maurer–Cartan form of the faithful character and its period |  |
| 5812 | Theorem 8.7: Azimuthal torsional normalization | `Kmu_chain` (`PaperIII/SectionEightChain`); `quarter_response` (`Unification/Chain/PhaseHistory`); `transverse_projector`; row 5741 | F | `K_μ = tr((π/2)P_T) = π` (`Kmu_chain`, quarter-turn response, AFLB 1184); with row 5741, `μ⁽⁰⁾ = πα³` |  |
| 5874 | Proposition 8.9: Torsional potential and Maxwell magnetic energy | `permeability_chain` (`PaperIII/SectionEightChain`); `calibration` (`Unification/Chain/Calibration`, G&E rows 90, 209); `TorsionalPort.K_eq` (row 1172) | F | Maxwell side: the magnetic coefficient of the joint action, the stiffness of the G&E transverse phase block in the chart of its static ports (datum prepared by its bare source, the prescribed current, and read), `μ |k|²|ℓa|² = μ|∇×A_T|²` with `A_T = ℓa`, so `½μ|H|² = ½μ⁻¹|B|²` with `B = μH`; torsional side `T.κ` from row 1172; one static transverse datum, two determinations, read as one quantity (`factorWorld`) ⇒ `T.κ = μ`; phase data exist (`Nonempty`), not vacuous |  |
| 5953 | Theorem 8.11: Derived electromagnetic master representation | `schur_scaling`, `completed_core_ratios`, `torsional_normalization` | P | Inherits rows 5741, 6574, 6956 |  |
| 6008 | Theorem 8.12: Exact electromagnetic rank-two pullback and storage coordinate | `pullback_identities` (`PaperIII/CubeCochain`) | P | Algebra from the two masters; inherits row 5953 |  |
| 6078 | Lemma 8.13: Polarity of the static Schur responses | `direct_response`, `modulus_response`, `direct_root_term`, `push_through`, `root_coupling`, `modulus_schur` (`PaperIII/SchurPolarity`); `legendre_dual` (row S 4718); Paper I row 2054 (`source_pairing`) | F | Both formulas derived as the Legendre-dual responses of their block structures: direct (no cross term, source on `x` and through `D` on the fast block) `½J²(1 + α⟨s,(I+αA)⁻¹s⟩)` (`direct_response`), with `s = A^{1/2}τ` giving `τ[A(I+αA)⁻¹]` (`direct_root_term`, `root_coupling`; push-through equivalent, `push_through`); modulus (cross term, source on the retained coordinate) `½J²/(1 − α⟨v,(I+αA)⁻¹v⟩)` (`modulus_response`, `c > 0` the positivity of the block operator); which structure applies: the source cotangent (Paper I row 2054). Existence of `A^{1/2}`: Mathlib square root of a positive semidefinite matrix |  |
| 6173 | Lemma 8.14: Directed labels of the source and returned contractions | `labels_chain` (`PaperIII/LabelsChain`); `directed_labels`, `transverse_cayley_product` (`PaperIII/DualResponse`); `BoundaryTransfer`, `incoming_eq` (row 3471); `adjoint_composite` (`PaperIII/CouplingVector`) | F | The source datum on the incoming amplitude and the returned datum on the outgoing one (`carries`); incoming `a(x + y)`, outgoing `a(x − y)`, `a² = 1/2` (`incoming_eq`): labels `(a, a)`, `(a, −a)` unit, orthogonal, exchanged by the reversal (`labels_chain`, `directed_labels`); trace and momentum orthogonal in the boundary metric `g ⊕ g⁻¹` (`oneWeight`); `C_{P₁}C_{P₂} = C_P` (`transverse_cayley_product`); (ii) second clause: the determination is the adjoint leg of the pair (Paper I row 2054), so the returned contraction is `ΠᵀΠ = Π²` (`adjoint_composite`) |  |
| 6272 | Lemma 8.16: Torsional coupling vector | `TorsionalCoupling`, `TorsionalCoupling.weights`, `TorsionalCoupling.coupling_vector_norm`, `torsional_coupling_nonvacuous`, `source_weight`, `leg_weights`, `adjoint_composite`, `coupling_norm` (`PaperIII/CouplingVector`); `labels_chain` (row 6173); `vertex_spectrum`; Paper I row 2054 | F | `TorsionalCoupling`: transverse projector, source leg of weight `a` (derivative `aL` of the source functional), returned leg the adjoint composite `PᵀP` of weight `a'`, the two legs read as one quantity (field `legs`, congruent under the reversal that exchanges the labels); `a = 1` (`source_weight`), `a' = a` (`leg_weights`); `V_μ` in the orthonormal label basis, `‖V_μ‖² = a²‖P‖² + a'²‖PᵀP‖² = 4` (`coupling_vector_norm`); nonvacuous; eigenvalue `3` on `w₁₁₁` (`upper_character`, `PaperIII/EdgeHaar`) |  |
| 6322 | Lemma 8.17: Trace-complete transverse coupling norm | `transverse_projector` (`PaperIII/CubeCochain`) | F | `P² = P`, `tr P = 2`, Gram norm `4`; mathematical content |  |
| 6401 | Proposition 8.18: Exact cube spectra and source census | `cochain_complex`, `vertex_spectrum`, `face_spectrum`, `coexact_spectrum` (`PaperIII/CubeSpectra`) | F | Spectra of the oriented cube complex; mathematical content |  |
| 6471 | Theorem 8.19: Single elimination of the returned phase invariant | `schur_pullback` (`PaperIII/SchurPolarity`); rows S 3803, 5172 (7.22), 4669 (7.14) | F | The downstream `E, B, μ` blocks are pullbacks of the reduced phase Hessian (row S 3803), so the returned invariant is eliminated once; its scalar character is `α` (row 5172) and the first-Haar self-energy is that scalar times `P_{−,i}` (row 4669) |  |
| 6532 | Corollary 8.20: First-Haar Schur block of the cochain responses | `edge_haar`, `vertex_haar`, `reflection_compatible` (`PaperIII/EdgeHaar`); `coexact_spectrum`, `electric_generator` (`CubeSpectra`); rows 6471, 6078 | F | Oriented reflections on vertices and edges, `d₀R_i = T_i d₀`; `Σ(I − R_i)/2 = ½d₀ᵀd₀` on vertex functions, `Σ(I − T_i)/2 = ½d₁ᵀd₁` on the coexact edges (decided); completed self-energy `αA` from row 6471, polarity from row 6078; invertibility by positivity |  |
| 6574 | Theorem 8.21: Exact cube--cochain core closure on the primitive cube | `core_closure`, `direct_electric_factor`, `direct_magnetic_factor`, `torsional_modulus_factor` (`PaperIII/CubeCochain`, `DualResponse`); `TorsionalCoupling.torsional_factor` (`PaperIII/CouplingVector`) | F | The rational functions from the spectra (row 6401) with the response forms of row 6078; the torsional factor with `‖V_μ‖² = 4` derived (`torsional_factor` discharges `hV` of `torsional_modulus_factor`); block of row 6532 |  |
| 6717 | Corollary 8.22: Second-order coefficients of the cube--cochain core | `core_expansions`, `impedance_square_expansion` (`PaperIII/CubeCochain`) | F | Taylor coefficients of the rational functions; mathematical content |  |
| 6769 | Theorem 8.23: Unitary and subdivision universality | `resolvent_trace_orthogonal`, `iso_dot`, `intertwiner_invariance` (`PaperIII/DualResponse`) | F | Unitary invariance of the traces; mathematical content |  |
| 6798 | Proposition 8.25: First-order constitutive slopes | `first_order_slopes` (`PaperIII/CubeCochain`) | P | Algebra; inherits rows 6574 and 6008 |  |
| 6897 | Proposition 8.27: Exact retained-core cubic identity | `storage_core_identity` (`PaperIII/CubeCochain`) | F | Rational identity and its expansion; mathematical content |  |
| 6956 | Theorem 8.28: Second-order electromagnetic constitutive closure | `completed_masters`, `Uf_isometry`, `Udip_isometry`, `Pdip_projector`, `endpoint_green` | P | The second-depth completion inherits rows 6574 and Section 7 (P rows) |  |
| 7078 | Corollary 8.29: Passive response length | `pullback_identities` (`PaperIII/CubeCochain`) | P | Inherits row 6008 |  |
| 7122 | Corollary 8.30: Rank-one constitutive dependence of the Maxwell multiplet | `rank_one_constitutive` (`PaperIII/ClosureAssembly`) | P | Inherits rows 5953, 6008 |  |
| 7134 | Corollary 8.31: Exact permeability--permittivity square law | `pullback_identities` (`PaperIII/CubeCochain`) | P | Inherits row 6008 |  |
| 7232 | Lemma 9.1: Exact scalarization of the trace compliance | `schur_scalarization` (`PaperIII/ThermalTrace`) | S |  |  |
| 7272 | Theorem 9.2: Absolute thermal trace response | `thermal_trace_ratio` (`PaperIII/ThermalTrace`) | S |  |  |
| 7326 | Theorem 9.3: Prepared trace contact and thermal trace factor | `prepared_trace_contact` (`PaperIII/ThermalTrace`) | S |  |  |
| 7393 | Theorem 9.4: Canonical normalized trace-source coordinate | `unit_generator_unique` (`PaperIII/ThermalTrace`) | S |  |  |
| 7453 | Lemma 9.5: Carrier record measure and record entropy | `invariant_counting_form`, `record_entropy` (`PaperIII/RecordsBorn`) | S |  |  |
| 7513 | Theorem 9.6: Gibbs variational bridge for the carrier record measure | `gibbs_variational`, `uniform_record_entropy` (`PaperIII/ThermalTrace`) | S |  |  |
| 7622 | Lemma 9.7: Trace pairing of energy and record entropy | `jacobi_log_det` (`PaperIII/TraceShear`) | S |  |  |
| 7680 | Theorem 9.8: Carrier records, KMS temperature and trace-energy conversion | `kms_condition` (`PaperIII/ThermalTrace`) | S |  |  |
| 7758 | Lemma 9.9: Finite trace record | `det_exp_spectral`, `trace_record_entropy`, `record_composition` (`PaperIII/ThermalTrace`) | S |  |  |
| 7842 | Lemma 9.10: Finite trace exchange at a fixed reservoir source | `trace_record_entropy` (`PaperIII/ThermalTrace`) | S |  |  |
| 7873 | Theorem 9.11: Unit realization of an elementary trace record | `unit_trace_record` (`PaperIII/ThermalTrace`) | S |  |  |
| 8035 | Theorem 10.2: Unique local gravitational coupling across the metric readouts | `feshbach_quadratic`, `residue_unique`, `einstein_hilbert_coefficient` (`PaperIII/ClosureAssembly`) | S |  |  |
| 8096 | Theorem 10.4: Conserved-source Fierz--Pauli exchange | `gauge_terms_vanish`, `dust_numerator`, `dust_cross_term`, `newton_potential`, `fundamental_solution` (`PaperIII/GravityExchange`) | S |  |  |
| 8192 | Lemma 10.5: Static interaction of isolated bodies | `integral_fderiv_eq_zero`, `von_laue`, `dust_numerator`, `newton_potential`, `exists_cutoff`, `cutoff_parts`, `von_laue_decay` (`PaperIII/GravityExchange`, `PaperIII/VonLaueDecay`) | S |  |  |
| 8310 | Theorem 10.7: Quotient comparison and stage-stability of the calibration | `quotient_lift`, `schur_phase_elimination`, `schur_scalarization`, `iterated_least`, `symm_eq_of_quad` (`PaperIII/StoragePort`, `PaperIII/PartialCompletions`) | S |  |  |
| 8364 | Corollary 10.8: Canonical tensor comparison | `canonical_chart` (`PaperIII/GravityExchange`) | S |  |  |
| 8413 | Theorem 10.9: Boundary-channel derivation of the transport--static identity | `boundary_susceptibility` (`PaperIII/StoragePort`) | S |  |  |
| 8474 | Theorem 10.11: The storage port and its undressed normalization | `rank_one_port`, `storage_residue`, `shape_moment` (`PaperIII/StoragePort`) | S |  |  |
| 8565 | Lemma 10.12: Normalized storage compliance and the unwhitened source Gram | `source_gram` (`PaperIII/StoragePort`) | S |  |  |
| 8622 | Lemma 10.13: Completed phase-line boundary determination | `boundary_susceptibility` (`PaperIII/StoragePort`) | S |  |  |
| 8676 | Theorem 10.14: Exact homogeneous longitudinal compliance | `longitudinal_average`, `longitudinal_compliance` (`PaperIII/ExchangeGram`) | S |  |  |
| 8736 | Theorem 10.15: One pre-addressing residue in four channel readings | `storage_readings`, `primitive_storage`, `four_readings` (`PaperIII/GravityExchange`) | S |  |  |
| 8804 | Corollary 10.16: Dressing ledger and channel series | `dressing_ledger`, `dressing_series`, `completed_masters` (`PaperIII/ClosureAssembly`) | S |  |  |
| 8903 | Lemma 10.17: Typed separation of the direct metric contact and the exchange calibration | `tt_projector`, `no_scalar_contact` (`PaperIII/MetricContact`) | S |  |  |
| 8986 | Lemma 10.18: Exact isotropic Hilbert-source exchange | `isotropic_exchange` (`PaperIII/ExchangeGram`) | S |  |  |
| 9131 | Lemma 10.19: Record--source splitting of the stationary contact | `record_source_splitting`, `stationary_blocks`, `inverse_neumann`, `clock_square_expansion`, `clock_expansion` (`PaperIII/MetricContact`, `PaperIII/ReturnClock`) | S |  |  |
| 9180 | Lemma 10.20: Two origins of the shape moment $3/5$ | `exchange_quadratic_form`, `shape_moment` (`PaperIII/ExchangeGram`) | S |  |  |
| 9238 | Lemma 10.22: Directional record comparison of a spatial strain | `directional_comparison`, `exchange_quadratic_form`, `uniform_isotropic`, `uniform_moments` (`PaperIII/ExchangeGram`, `PaperIII/SphereMoments`, `PaperIII/UniformDirections`) | S |  |  |
| 9326 | Lemma 10.23: The unit phase is the unit shear angle | `unit_shear` (`PaperIII/ExchangeGram`) | S |  |  |
| 9429 | Lemma 10.24: Rest energy is a trace source | `virial_zero`, `virial_first` () | S |  |  |
| 9476 | Lemma 10.25: The unit energy is the unit relative volume change | `unit_volume` (`PaperIII/ExchangeGram`) | S |  |  |
| 9577 | Lemma 10.26: Universal static Hooke law of the carrier | `static_hooke`, `block_stiffness` (`PaperIII/ClosureAssembly`) | S |  |  |
| 9631 | Lemma 10.28: Unit-source interaction coefficients in the comparison measure | `normalized_green`, `coulomb_newton_blocks`, `force_energy`, `flux_energy`, `interaction_energies`, `interaction_coefficients` (`PaperIII/StoragePort`, `PaperIII/ClosureAssembly`) | S |  |  |
| 9745 | Theorem 10.29: Static modal reciprocity | `modal_reciprocity` (`PaperIII/ExchangeGram`) | S |  |  |
| 9860 | Corollary 10.30: Agreement with the constitutive storage residue | `primitive_storage` (`PaperIII/ClosureAssembly`) | S |  |  |
| 9915 | Corollary 10.32: Static value of the carrier modulus | `primitive_storage`, `modal_reciprocity` (`PaperIII/ClosureAssembly`) | S |  |  |
| 9954 | Lemma 10.33: Exact stationary-graph Hessian | `stationary_hessian_invariant`, `schur_phase_elimination` (`PaperIII/ExchangeGram`, `PaperIII/ReturnBlock`) | S |  |  |
| 9985 | Lemma 10.34: Record contribution of the returned datum to the comparison | `quarter_turn_variation`, `record_gram` (`PaperIII/GravityExchange`) | S |  |  |
| 10159 | Corollary 10.35: Comparison contacts are Hessian contacts | `comparison_contact` (`PaperIII/GravityExchange`) | S |  |  |
| 10180 | Lemma 10.36: Unit mixed vertex in the strain chart | `mixed_vertex`, `clock_expansion` (`PaperIII/MetricContact`, `PaperIII/ReturnClock`) | S |  |  |
| 10210 | Theorem 10.37: Second metric contact: normalized scalar/TT dressing quotient | `contact_quotient`, `tt_projector`, `clock_expansion`, `isotropic_exchange`, `stationary_hessian_invariant`, `schur_phase_elimination` (`PaperIII/ConstitutiveClosure`, `PaperIII/MetricContact`, `PaperIII/ReturnClock`, `PaperIII/ExchangeGram`, `PaperIII/ReturnBlock`) | S |  |  |
| 10340 | Proposition 10.38: Global tensor action character and rigidity of the TT comparison | `squeeze_rigidity` (`PaperIII/GravityExchange`) | S |  |  |
| 10397 | Lemma 10.39: Primitive metric coefficient | `primitive_metric_coefficient` (`PaperIII/GravityExchange`) | S |  |  |
| 10423 | Proposition 10.40: Torsional cell length and bulk action cell | `cell_length_ratio` (`PaperIII/GravityExchange`) | S |  |  |
| 10467 | Lemma 10.41: Torsional cell length | `segment_stiffness`, `cell_length` (`PaperIII/MetricContact`) | S |  |  |
| 10553 | Theorem 10.42: Absolute kinematic--Hilbert calibration and completed metric coupling | `absolute_calibration`, `storage_readings` (`PaperIII/MetricContact`) | S |  |  |
| 10613 | Corollary 11.1: Intrinsic Boltzmann response through second order | `boltzmann_prefactor`, `trace_factor`, `metric_thermal_rows` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 10639 | Theorem 11.2: Complete second-order linear constitutive closure | `em_second_order_table`, `metric_thermal_rows` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 10719 | Proposition 11.3: Electromagnetic cubic coefficient and storage-reciprocal bookkeeping | `storage_cubic_bookkeeping` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 10768 | Proposition 11.4: Six-channel spatial response product | `contractive_evolution`, `coherent_isometric`, `nsd_kernel`, `strict_decay`, `coherent_dissipative_split` (`PaperIII/ConstitutiveClosure`, `PaperIII/PartialCompletions`) | S |  |  |
| 10858 | Lemma 11.5: Scalar form of the unmarked compliance | `scalar_compliance` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 10905 | Theorem 11.6: Ten-incidence baseline on the unmarked carrier | `symmetric_fibre_dimension`, `ten_channel_determinant` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 10970 | Corollary 11.7: Ten-channel comparison determinant dressing | `ten_channel_determinant` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 10991 | Corollary 11.8: Comparison-chart determinant--energy diagnostic | `determinant_energy`, `determinant_energy_primitive` (`PaperIII/ClosureAssembly`) | S |  |  |
| 11066 | Proposition 11.9: Exact electromagnetic--thermal--gravity ladder | `em_thermal_ladder`, `metric_thermal_rows`, `storage_readings` (`PaperIII/ConstitutiveClosure`) | S |  |  |
| 11123 | Theorem 11.11: Complete linear universal-constant closure | `universal_closure`, `em_thermal_ladder`, `born_from_isotropy` (`PaperIII/ClosureAssembly`) | S |  |  |

## Supplement

| l. | Statement | Lean | Verdict | Missing, or to check | Nonvacuity |
|---|---|---|---|---|---|
| S 122 | Theorem S1.1: Fixed topology on a regular globally hyperbolic Cauchy component | — | N |  |  |
| S 210 | Lemma S1.3: Isospectrality, reality, symmetry covariance and nested transitivity | Finite-dimensional: `feshbach_isospectral`, `feshbach_symmetric` (`PaperV/SupplementII`), `feshbach_nested`, `feshbach_gauge` (`PaperV/SupplementIV`), `feshbach_quadratic` (`PaperIII/ClosureAssembly`); general case cited (`CITED.md`, Feshbach–Schur map) | F | Standard (non-QEG) theory of the isospectral Feshbach–Schur map: isospectrality and resolvent formula, reality, unitary covariance, nested transitivity, cited (Bach–Fröhlich–Sigal 1998; Griesemer–Hasler 2008); the finite-dimensional blocks used in this paper are proved in Lean |  |
| S 392 | Lemma S2.1: Torsional inertia as the structural inductive coefficient | — | N |  |  |
| S 545 | Corollary S2.2: Channel-wise invariance of the canonical residues | — | N |  |  |
| S 718 | Lemma S3.2: Haar zero-character projection of the cell energy | — | N |  |  |
| S 784 | Proposition S3.3: Vacuum action-cell relations | — | N |  |  |
| S 867 | Lemma S3.4: Boost temperature of the vacuum wedge | — | N |  |  |
| S 913 | Lemma S4.1: Invariant Hermitian forms on the boundary pair | — | N |  |  |
| S 1123 | Lemma S5.3: Primitive provenance of the unit edge weight | — | N |  |  |
| S 1203 | Theorem S5.4: Walsh diagonalization and quadratic character gap | `walsh_tensor`, `tensor_gap`, `tensorOp` (`PaperIII/WalshTensor`); `atlas_spectrum`, `freq_eq`, `freq_pos` (`PhaseFast`) | F | The incidence operator of the world's cell tensored with the carrier stiffness `𝖠` has `w_σ ⊗ v` as eigenvectors with eigenvalue `2κ|σ|` on `𝖠v` (`walsh_tensor`, from `atlas_spectrum`); on nonzero characters `|σ|𝖠 ⪰ λ_min(𝖠)` (`tensor_gap`); normalized chart `𝖠 = I`: frequencies `√|σ|`, gap `1` (`freq_eq`, `freq_pos`); multiplicities row 4862; global `K_f ⪰ λ_min I₇₀` by Walsh orthogonality (`walsh_parseval`); `𝖠 = I` in the rows below rests on S5.3 (row S 1123); pending: move `wt`, `walsh` from `QEG.Gravity.AlphaStructure` to a neutral module |  |
| S 1296 | Corollary S5.5: Gap without homogeneous shear mass | — | N |  |  |
| S 1413 | Theorem S5.7: Complete second-depth scalar contraction | — | N |  |  |
| S 1493 | Corollary S5.8: Block and basis invariance of the pair coefficients | — | N |  |  |
| S 1543 | Lemma S5.9: Canonical unit-source trace vertex and direct-sum shear norm | — | N |  |  |
| S 1632 | Lemma S5.10: Explicit Gram normalization of the energy-dependent scalar return | — | N |  |  |
| S 1856 | Corollary S5.11: Second-depth--Cayley moment correspondence | — | N |  |  |
| S 1924 | Theorem S5.12: Positive third-moment bound | — | N |  |  |
| S 2037 | Lemma S5.14: Quarter-orbit Jacobi response | `QuarterTurn.solution`, `QuarterTurn.sol1`, `QuarterTurn.responseAt_eq`, `marked_iff` (`Unification/Chain/PhaseHistory`); `quarter_orbit_jacobi` (`PaperIII/ClosureAssembly`) | F | The Jacobi equation `y'' + y = 0` of the rotation and the response `x/sin x`; the first carry of the configuration axis to the momentum axis is at `π/2` (`marked_iff`); `Υ(π/2) = π/2` and the Wallis product; the Dirichlet determinant ratio is the Euler product of `sin x/x` (standard); `dim V_φ = 2` from AFLB 1184; Euler product: `Real.tendsto_euler_sin_prod` (Mathlib) |  |
| S 2116 | Proposition S5.15: Phase-loop coefficient and Jacobi response | `PhaseLoop`, `quarter_x`, `quarter_response`, `loop_trace` (`PhaseHistory`); `PhaseCarrier.g_eq` (`PhaseFast`) | F | One loop coefficient in every physical direction and in the line (postulate), quarter orbit `x = π/2`, `g = 4πz` (`g_eq`); trace `π g`; wording: `x = π/2` follows from the reading `PhaseLoop.endpoint` (Paper I Cor. 3.6) and `noConj`; `dim V_φ = 2` from AFLB 1184 (`MaxwellReduction.transverse_dim`) |  |
| S 2204 | Lemma S5.16: Canonical closed-channel trace from Riesz--Gram reconstruction | `closed_channel_trace`, `closure_unique` (`PaperIII/ChannelTrace`) | F | Resolution, projectors, `Σ tr(KP_j) = tr K` for any orthonormal basis; uniqueness: a closure with unit residue and additive under direct sums is `n λ`, excluding `tr/r` |  |
| S 2311 | Theorem S5.17: Instantaneous joint trace--phase load | `loop_trace` (`PhaseHistory`), `g_eq` (`PhaseFast`) | F | `tr(K_φΥ_φ) = π g = 4π² z` (choice of the trace: `closure_unique`, row S 2204) |  |
| S 2378 | Proposition S5.19: Subdivision law from homogeneous gluing | `HistoryReading`, `history_unique` (`PhaseHistory`), `dyadic_law` | F | The two congruent halves carry one share (`factorWorld`, postulate); `P 1 = 1` gives share `1/2`, the dyadic law; iteration in the proof of `history_unique`; the subdivision law stated as `dyadic_law`; `HistoryReading.one` is a declared exclusion (Def. S5.18, Cor. 3.5) |  |
| S 2433 | Theorem S5.20: Uniqueness of the primitive homogeneous history measure | `history_unique`, `meanP` (`PhaseHistory`) | F | Continuous normalized determination with the dyadic law is the Lebesgue integral (uniform continuity and dyadic refinement) |  |
| S 2465 | Theorem S5.21: One-sided Schur tangent of the primitive history channel | `subcellLeak`, `subcellLeak_of_meanP`, `subcellLeak_subcell`, `leakWorld`, `retain_eq`, `leak_single` (`PhaseFast`); `ramp`, `subcellDet`, `subcellDet_eq`, `tendsto_meanP_ramp` (`PhaseHistory`); `z_eq` | F | Repaired (review of 938827b): the leak of a subcell is the limit of the determinations of continuous profiles decreasing to `z y` times its indicator (`ramp`); for the world's determination it is `δ z y`, derived from `history_unique` (`subcellLeak_subcell`); `retain_eq` now uses `history_unique`; consistency `leak_single` |  |
| S 2561 | Theorem S5.22: Primitive history generator from the Schur tangent | `retain_eq` (`PhaseFast`), `survival_limit`, `survives_eq` (`PhaseHistory`), `survival_retained` (`PhaseFast`) | F | `S_z(δ) = (1 + δz)⁻¹ = 1 − δz + o(δ)`; composition of equal subcells tends to `e^{−zt}` (Chernoff) |  |
| S 2599 | Theorem S5.23: Generator transfer density induced by the Schur tangent | `transfer_density` (`PhaseFast`) | F | The weight transferred on a subcell per unit retained amplitude is `∫₀^δ z = zδ`, from the subcell determination of the world |  |
| S 2632 | Lemma S5.24: History character generated by the unique leakage invariant | `survives_eq`, `survival_retained` | F | The survival character is the limit of composed subcells, `e^{−zt}`; it is multiplicative with derivative `−z` at `0` |  |
| S 2665 | Lemma S5.25: Reparametrization invariance and amplitude balance of the unit history rate | `rate_unique`, `retain_eq` (`PhaseFast`) | F | (ii) `rate_unique`: a survival `e^{−λzt}` equal to that of the composed subcells has `λ = 1` (`z ≠ 0`); (i) change of variables, standard |  |
| S 2717 | Theorem S5.26: Unique finite-history spectral load | `profile`, `profile_eq`, `load_eq` (`PhaseFast`); `history_load`, `survival_mean` (`PhaseHistory`) | F | Repaired: `PhaseCarrier.load` is the determination of the profile of the physical retained fractions `P.retain` (`profile`); `profile_eq` identifies it with `e^{−zt}` from `survival_retained`; `load_eq` gives `4π²(1 − e^{−z})` |  |
| S 2774 | Lemma S5.27: Common-energy homogeneity of the joint Schur problem | `schur_homogeneous` (`PaperIII/ChannelTrace`) | F | `(E𝔸) − (E𝔹)(E𝔻)⁻¹(E ℂ) = E(𝔸 − 𝔹𝔻⁻¹ℂ)` for `E ≠ 0` |  |
| S 2808 | Theorem S5.28: Nested Schur composition of phase and trace--shear returns | `feshbach_nested` (`PaperV/SupplementIV`); `load_eq` | P | Nested Schur identity proved in finite dimension; the commutation of the phase action with the Walsh transform (joint fibre `Q_f ⊗ V_φ`, completed loop `I ⊗ K_φΥ_φ`) is not stated in Lean |  |
| S 2895 | Proposition S6.1: Multiplicity one of the unmarked homogeneous scalar source | — | N |  |  |
| S 2965 | Theorem S6.3: Refinement invariance of the classified scalar return | — | N |  |  |
| S 3005 | Corollary S6.4: Multiplicity one of the primitive homogeneous scalar channel | — | N |  |  |
| S 3051 | Theorem S6.6: Global-topology blindness of the fine-structure return | — | N |  |  |
| S 3125 | Theorem S6.8: Resolved-observable invariance under sub-aperture refinement | — | N |  |  |
| S 3207 | Proposition S7.1: Exact Fock-space diagonalization | — | N |  |  |
| S 3297 | Theorem S8.2: Exact formation--exterior phase-seed endpoint | — | N |  |  |
| S 3360 | Corollary S8.3: Dressed exterior phase endpoint | — | N |  |  |
| S 3415 | Proposition S8.4: Monotonicity and absence of endpoint overshoot | — | N |  |  |
| S 3485 | Lemma S9.1: Orientation-character sector-to-cell reconstruction | — | N |  |  |
| S 3540 | Lemma S9.2: Physical states carry an oriented readout | — | N |  |  |
| S 3680 | Lemma S9.3: Line-of-sight readout of an oriented record | — | N |  |  |
| S 3718 | Corollary S9.4: Forced octant coefficient of the oriented fine-structure readout | — | N |  |  |
| S 3803 | Lemma S9.6: Schur restriction of downstream cochains and exact no-double-elimination | `schur_pullback` (`PaperIII/SchurPolarity`); `feshbach_nested` (`PaperV/SupplementIV`); row S 210 | F | Pullback `Jᵀ(K_aa − K_qaᵀK_qq⁻¹K_qa)J = JᵀK_aaJ − (K_qaJ)ᵀK_qq⁻¹(K_qaJ)` for any determination `J` (`schur_pullback`), so every raw cochain–complement coupling stays in the single Schur term and `q` is not in the domain; nested Feshbach transitivity (`feshbach_nested`, row S 210); the torsional clause is the same identity with `J = J_μ` |  |
| S 3930 | Theorem S10.1: Exact vacuum Hessian of the compact Wilson rotor | — | N |  |  |
| S 4001 | Lemma S10.2: Gaussian Wilson-rotor second-depth operator | — | N |  |  |
| S 4076 | Lemma S10.3: Explicit adjoint endpoint Green Gram | — | N |  |  |
| S 4152 | Theorem S10.4: Exhaustive second-depth operator census on the primitive electromagnetic block | — | N |  |  |
| S 4367 | Proposition S10.5: Isotypic typing of Legendre duality | — | N |  |  |
| S 4412 | Lemma S10.6: Admissible prepared trace exchange | — | N |  |  |
| S 4465 | Lemma S10.7: Common-carrier evaluation of the undressed trace energy Hessian | — | N |  |  |
| S 4527 | Lemma S10.8: First derivative of the decoupled trace Schur line | — | N |  |  |
| S 4560 | Lemma S10.9: Order of the remaining local thermal terms | — | N |  |  |
| S 4659 | Lemma S11.1: Residual-symmetry Schur reduction | `schur_compression_pos` (`PaperIII/Polarity`); `QEG.Std.commutant_sym_traceless`; Schur's lemma over `ℝ` cited (`CITED.md`) | F | Haar average commutes with `G` and is positive; the compression to an absolutely irreducible block is scalar (Schur's lemma over `ℝ`, cited; proved for `Sym²₀`); `D_λ = ⟨v, C v⟩ > 0` |  |
| S 4701 | Proposition S11.2: Positive character form | — | N |  |  |
| S 4718 | Proposition S11.3: Constitutive polarity | `legendre_dual`, `constitutive_polarity` (`PaperIII/Polarity`) | F | Legendre transform of a positive quadratic form inverts its kernel (attained at `u = K⁻¹J`); `K ↦ gK` gives `g` on storage, `g⁻¹` on the dual functional, `g^{±1/2}` at amplitude level |  |
| S 4743 | Proposition S11.4: Roles of the measure | — | N |  |  |
| S 4866 | Corollary S11.7: Single-carrier normalization closure | — | N |  |  |
| S 4901 | Lemma S11.8: Propagation of a strict $O(\alpha^3)$ remainder | — | N |  |  |
| S 4940 | Theorem S12.1: Coherent SI reporting chart from the modern-SI defining rows | — | N |  |  |
| S 5132 | Lemma S13.1: Determinant character | — | N |  |  |
| S 5164 | Proposition S14.1: Cell resonator and dissipative resistance | — | N |  |  |
| S 5231 | Proposition S15.1: Typed form of the two static force laws | — | N |  |  |
| S 5308 | Proposition S16.1: Probe-dark reducing block | — | N |  |  |
| S 5325 | Proposition S16.2: Characters of accumulated depth and Toeplitz modal kernels | — | N |  |  |
| S 5454 | Proposition S16.4: Modal weights survive accumulated response | — | N |  |  |
| S 5469 | Corollary S16.5: Modal character through Chernoff and resolvent accumulation | — | N |  |  |
| S 5532 | Proposition S17.1: Dimension dependence of the two origins of $3/5$ | — | N |  |  |
| S 5593 | Lemma S17.2: Classification of isotropic source comparisons | — | N |  |  |
| S 5650 | Proposition S18.1: Lapse-constraint derivation of the Newton exchange | — | N |  |  |
| S 5742 | Proposition S18.2: Raw Hilbert pole and proper-clock differential | — | N |  |  |
| S 5814 | Proposition S18.3: Single-coordinate stationary certificate of the second metric contact | — | N |  |  |

## Log

* 26/12/2026: inventory of 222 statements; main rows carry the candidates of `CORRESPONDENCE.md` (S), supplement rows absent (N).
* 26/12/2026: Sections 3–5 audited: F 14 (3.5, 4.5–4.11, 5.1–5.7), P 4 (3.3, 4.1, 4.2, 4.4); new `PaperIII/TorsionalScalar` (`torsional_riesz_scalar`, `primitive_source_unique`). Text note: the citations `[QEGtwo, …]` of Paper III use the numbering of the long Paper II (`00_VIGENTE/.../QEG_Paper_II.tex`), not the AFLB text audited in `AUDIT_PAPER_II.md`.
* 26/12/2026 (review): 4.6, 4.8–4.11, 5.5, 5.6 back to P (torsional response not instantiated on the carrier; Born naturality from the older `QEG/Principle` layer). 4.1, 4.2: `PaperIII/LabQuotient` (`lab_quotient`, `degree_table`), still P on the thermal determinant. Count: F 8, P 10.
* 26/12/2026: `PaperIII/TorsionalChain` (torsional port with self-calibration, response circle, action period, mode independence) and `PaperIII/BornChain` (Born rule from the postulate of the chain, without `QEG/Principle`): 4.6, 4.8, 4.10, 4.11, 5.5, 5.6 to F. Pending elsewhere: CJP's `ActionCell.κ` should be tied to `TorsionalPort.κ`. Count: F 14, P 4.
* 26/12/2026 (review): 4.6–4.11, 5.5, 5.6 approved; universality link `κ_universal` added (Paper I row 3414).
* 26/12/2026: Section 6 audited against the phase chain of G&E (`PhaseSeed`, `PhaseFast`, `PhaseHistory`, all from the postulate) and `PaperIII/SectionSixChain` (`cross_term_chain`, `ultralocal_chain`). Count: F 41, P 5.
* 26/12/2026 (review): Section 6 approved; `QEG/Gravity` citations removed (neutral copies `storage_refinement_neutral`, `shell_norm_bound_neutral`); long II 6.10 = AFLB 823 (T).
* 26/12/2026: Section 7 audited (chain `PhaseFast`, new `PaperIII/SectionSevenChain`). Count: F 51, P 17.
* 26/12/2026 (review): Section 7 approved; `endpoint_form_neutral` replaces the older-layer `endpoint_form`; 7.14 cites `CubeSpectra.vertex_spectrum`.
* 26/12/2026: 7.23 to F (Chernoff product on the return). Count: F 52, P 16.
* 26/12/2026: Section 8 audited; mathematical rows F; `Kmu_chain` (`PaperIII/SectionEightChain`) for `K_μ = π`; identification rows P (torsional–Maxwell identification, constitutive polarity, coupling vector). Count: F 60, P 33.
* 26/12/2026: 8.9 to F (`torsional_maxwell`). Count: F 61, P 32.
* 26/12/2026 (review): 8.9 back to P; `CubeCochain` no longer imports `QEG.Gravity` (Walsh lemmas moved to `PaperIII/CubeWalsh`), so the mathematical F rows of Section 8 carry no `QEG.Gravity` dependency. Count: F 60, P 33.
* 26/12/2026: 8.9 on the chain (`torsional_maxwell_chain`), then 8.3, 8.5, 8.7 to F. Count: F 64, P 29.
* 26/12/2026 (review of 6aa885e): 8.9 needs Z_B (S142) in the prescribed-flux chart; 8.9, 8.3, 8.5, 8.7 back to P. Count: F 60, P 33.
* 26/12/2026: 8.9 linked to the G&E chain (`permeability_chain` uses `calibration`: the phase-block coefficient in the static-port chart); 8.9, 8.3, 8.5, 8.7 to F, pending review. Count: F 64, P 29.
* 26/12/2026 (review of 99addf6): 8.9, 8.3, 8.5, 8.7 approved F; docstring of `permeability_chain` states why the chart is the `H` chart (prescribed current, G&E 290); note on 4.6 links the unique modulus.
* 27/12/2026: 7.10 (`RelationBlocking`: general network Schur blocking) and 7.15 (`CubeOrbits`: classification of the cubic operators, primitive locality) to F, pending review. Count: F 66, P 27.
* 27/12/2026 (review of dfcb5eb): 7.15 composite on the chain (`incidence_orbit_form`); 7.10 with `L` the incidence form of a network of relations (`network_blocking`: `L ≥ 0`, `L·1 = 0` proved, `κ_eff > 0` from connectivity).

* 26/12/2026 (review of 938827b): supplement first pass: S1.3 F (cited), S5.14, S5.15, S5.19, S5.20 F, S5.17, S5.22, S5.24 F conditional; S5.16, S5.21, S5.23, S5.25, S5.26, S5.27, S5.28, S5.4 P. Two faults of the history chain found (subcell leak with `δ` by hand; load defined with the formula of the survival): G&E rows 306 (survival part) and 359 reopened.
* 27/12/2026: repair of the history chain: subcell leak derived from the subcell determination (`ramp`, `subcellDet_eq`), load from the profile of `P.retain` (`profile_eq`); S5.21, S5.23, S5.25, S5.26 to F; S5.16 uniqueness (`closure_unique`), S5.27 (`schur_homogeneous`) to F; `dyadic_law`. Approved by the reviewer.
* 27/12/2026: S5.4 (`WalshTensor`), S11.1 and S11.3 (`Polarity`), 8.13 (`SchurPolarity`), S9.6 (`schur_pullback`), 8.19, 8.20 to F; review of db29be6: S5.4, S11.1, S11.3 F; 8.13 completed with the derived responses `direct_response`, `modulus_response`.
* 27/12/2026 (review of d0b4042, 4bb5782): 6078, S9.6, 6471 F; 6532 completed with the edge reflections (`EdgeHaar`); 8.14 (`LabelsChain`), 8.16 (`CouplingVector`), 8.21 to F; review of 29592ff: 6532 F; 8.14 completed with `adjoint_composite`, 8.16 with the structure `TorsionalCoupling` and `coupling_vector_norm`, 8.21 with `torsional_factor`; review of c0943c3: 6173, 6272, 6574 F; `upper_character` for the eigenvalue `3`.

## Declared exclusions used by the F rows

Each is a hypothesis justified in the text by contradiction or minimality, not a datum; the argument is in the docstring of the Lean piece.

* `Incidence.positive` (`Unification/Chain/PhaseFast`; rows 4432, 4618, 4669 and the G&E α chain): `κ_i = 0` is a zero-energy odd mode with no recorded datum (Paper I rows 2141, 2176); `κ_i < 0` contradicts the positive static response in the orientation of the action (`constants_positive`). Pending improvement: derive it as the restriction of the carrier Hessian to the odd mode of a relation.
* Interior block definite in `network_blocking` (row 4432): a zero interior mode is a further zero of the reduced static Hessian (Paper I rows 2141, 2176).
* `CellStorage.oneShear` (row 4080): shear weight `w = 1`, the Riesz map of the comparison on `𝟓`.
* `HistoryReading.one` (`P[1] = 1`, rows S 2378, S 2433): Def. S5.18, a different normalization would be a scalar no recorded datum distinguishes (Paper I Cor. 3.5).
* `oneCone` of CJP's `ActionCell` (row 3073, P): orbit speed equal to the cone slope.
