# Paper II and its Supplement, statement by statement

Text: `II_v20261215_lean/QEG_Paper_II_AFLB.tex` and `QEG_Paper_II_AFLB_supplement.tex` (the author's latest own version of Paper II; numbering of that file). From 26/12/2026 the current text is `II_v20261226_estabilidad/` (Definition 8.2 (iii) and Proposition 8.3 (b) changed); row numbers keep the numbering of `II_v20261215_lean`. Same verdicts and criterion as `AUDIT_PAPER_I.md`:

* **F**: the Lean statement is the one of the text, it is proved, and its starting point has been checked (each hypothesis is an earlier theorem, standard theory cited in `CITED.md`, a definition or realization of the text, or a declared exclusion with the text's argument);
* **S**: a Lean statement is there and proved, but neither its match with the text nor its starting point has been checked yet. It must not be read as complete;
* **P**: partial, with the missing sentence named; **H**: something the text derives enters as a field, a hypothesis or a separate postulate; **N**: absent; **T**: definition or convention.

Declared exclusions of Paper II (the alternative is a functional or a component that no recorded datum distinguishes, removed as in the text): `PrimitiveExtension.unproduced` (Lemma 9.4).

Results from a previous manuscript (environment `previous`) are rows: they are F once the Paper I row they cite is F and the wording matches.

Rows not yet worked on keep the candidates found in the first inventory (25/12/2026).

Total: F 52, S 9, P 3, H 0, N 17, T 8 (89 statements). Main paper: F 48, S 5, P 1, H 0, N 6, T 6. Supplement: F 4, S 4, P 2, H 0, N 11, T 2.

## Main paper

| l. | Statement | Lean | Verdict | Missing, or to check | Nonvacuity |
|---|---|---|---|---|---|
| 170 | Previous result (Paper I): minimal physical closure selects the rigid first closed level | Paper I l. 824 (F): `rigid_level_of_postulate`, `first_closed_of_postulate`, `simultaneous_of_term` | F | restates Paper I l. 824 |  |
| 210 | Previous result: quadratic comparison | Paper I l. 1212 (F): `RawCarrier.quadratic_of_postulate` | F | restates Paper I l. 1212 |  |
| 229 | Previous result: physical quotient of the homogeneous carrier, dim 2, eight-dimensional complement | Paper I l. 2864, 3193 (F): `relabelling_quotient`, `symbol_radical`, `euler_rank`, `noether_null`, `positive_residue` | F | four relabelling directions: l. 2864; four constraint directions: `euler_rank` |  |
| 250 | Previous result: compact same-polarization return and the spatial dimension | Paper I l. 2947, 2990, 3047 (F): `translation_rotation`, `helicity_two_once`, `JointRealization.dimension_four` | F | restates the three Paper I rows |  |
| 293 | Previous result: projector provenance | Paper I Suppl. l. 759 (F): `projector_provenance` | F | restates the Paper I row |  |
| 301 | Previous result: action metric, polarization separated from frequency | Paper I l. 3735, 3912 (F): `action_metric_invariant`, `jacobi_metric`, `Jf_sq`, `Kp_Jf_comm` | F | restates the two Paper I rows |  |
| 337 | Previous result: canonical action of the closed orbits | Paper I l. 4069 (F): `canonical_action`, `helicity_orbit_action` | F | restates the Paper I row |  |
| 354 | Previous result: action-orientation quotient | Paper I l. 2779 (F): `action_sign_involution`, `newton_hooke_oriented` | F | the action-orientation quotient is part of Paper I's Newton–Hooke theorem (l. 2800 of the current Paper I) |  |
| 370 | Previous result: one central action character across a connected carrier | Paper I l. 4825 (F): `Gluing.orientation_and_unit_glue`, `Gluing.chain_glue` | F | restates the Paper I row |  |
| 384 | Previous result: inertia and free fall of a localized source | Paper I l. 3348 (F): `newton_on`, `free_fall_on` | F | restates the Paper I row |  |
| 508 | Theorem 3.11: derived carrier-response decomposition (six-dimensional quotient, Euler restriction, TT kernel) | Paper I l. 3193 (`symbol_radical`, `euler_rank`) | S | the compatibility of the two charts of the ten-component tensor (i)–(iv) to be checked item by item |  |
| 563 | Previous result: primitive faithful character of a derived circle | Paper I l. 962 (F): `faithful_character`, `character_integer`; `char_faithful_iff` (`PaperII/ActionLine`) | F | restates the Paper I row |  |
| 577 | Previous result: central action element and orbit–character matching | Paper I l. 4219, 4282 (F): `internal_return_nontrivial`, `descends_iff`, `faithful_iff`, `least_eigenvalue` | F | (i) is l. 4219, (ii) is l. 4282 |  |
| 615 | Definition 4.3: admissible reparametrization | `PaperII/AdmissibleRegular` | T | the generators it lists are Proposition 4.4 |  |
| 644 | Proposition 4.4: uniform admissible rescalings | `admissible_generators_iff` (`PaperII/ActionHandoff`), from `admissible_generators` | F | both directions; the preservation conditions are those of Definition 4.3 |  |
| 662 | Theorem 4.5: action-line handoff and covariance (ħ′ = λ²ħ, J′ = λ²J) | `action_line_handoff` (`PaperII/ActionHandoff`): Paper I `Gluing.chain_glue`, `least_eigenvalue`, `modal_degree_table`; `faithful_iff` | F | degree two from Paper I l. 3566 (F) at `D = 4`; reference covariance l. 3697 (F) | `action_line_handoff_nonvacuous` (Paper I `modal_action_dilation`) |
| 711 | Proposition 5.1: primitive homogeneous pole content | as G&E row 82 (F): `tensor_pole_master`, `dimension_four`; Paper I l. 3193 | F | same statement as G&E row 82 |  |
| 730 | Definition 5.2: state-independent faithful return line, with the claim that `M_reg` is open and dense | `regular_locus_open_dense`, `rank_lsc`, `regular_locus_of_family` (`PaperII/AdmissibleRegular`); G&E row 96 (F) | F | same statement as G&E row 96 |  |
| 765 | Theorem 5.3: spacetime phase-frame torsor from carrier descent | `origin_unread`, `no_origin_recorded`, `frame_equivariant`, `bundle_trivial` (`Unification/Chain/PhaseOrigin`), `return_circle` (`ReturnCircle`); G&E rows 102–104 (F) | F | same content as G&E Lemma 4.1 (rows 102–104); the full regular locus is row 730 (`regular_locus_open_dense`, G&E row 96) |  |
| 795 | Proposition 5.4: transition cocycle and integral character lattice | `phase_descends`, `character_integer` (Paper I), `transition_cocycle` (`Unification/PhaseBundle`); G&E row 121 (F) | F | same content as G&E row 121, with the cocycle |  |
| 823 | Proposition 5.6: first-order regional comparisons are connections | standard differential geometry, `CITED.md` (principal connections, `J¹P/G`) | T | standard: principal connections are the sections of the affine bundle `J¹P/G` over `T*M ⊗ ad P` (Kobayashi–Nomizu I, §II.1; Kolář–Michor–Slovák §17); as G&E row 123 |  |
| 846 | Proposition 5.7: connection bundle `J¹P/U(1)`, affine over `T*M ⊗ ad P` | standard differential geometry, `CITED.md` (principal connections, `J¹P/G`) | T | standard: principal connections are the sections of the affine bundle `J¹P/G` over `T*M ⊗ ad P` (Kobayashi–Nomizu I, §II.1; Kolář–Michor–Slovák §17); as G&E row 123 |  |
| 876 | Proposition 5.8: reference connections are affine coordinates | standard differential geometry, `CITED.md` (principal connections, `J¹P/G`) | T | standard: principal connections are the sections of the affine bundle `J¹P/G` over `T*M ⊗ ad P` (Kobayashi–Nomizu I, §II.1; Kolář–Michor–Slovák §17); as G&E row 123 |  |
| 906 | Theorem 5.9: independent tangent of the regional phase descendant | `null_frame`, `radiative_content`, `readings_independent` (`Unification/Chain`); G&E row 150 (F) | F | same content as G&E Theorem 4.3 |  |
| 971 | Theorem 5.10: stagewise phase provenance, inequivalence of the polarization planes | as 906; `no_equivariant_two_one` (`Unification/Independence`); G&E row 150 (F) | F | same content as G&E Theorem 4.3 |  |
| 1014 | Proposition 5.11: the connection is the varied field (every one-form is a connection) | `adm_all`, `every_connection` (`Unification/Chain/PhaseOrigin`); G&E row 127 (F) | F | same content as G&E Proposition 4.2 |  |
| 1048 | Definition 5.12: canonical exhaustive phase-response grading | `DerivativeGrading` | T |  |  |
| 1080 | Theorem 5.13: minimal phase-response closure `−(Z/4)∫f²` | `dens_natural`, `dens_phase`, `dens_character`, `refine_sq`, `grade_two`, `no_DF`, `flat_form`, `joint_form` (`Unification/Chain`); G&E rows 178–180 (F) | F | same content as G&E Section 5.1 |  |
| 1106 | Theorem 5.14: Maxwell seed from minimal physical closure | as 1080 | F | same content as G&E Section 5.1 |  |
| 1137 | Proposition 5.15: integer character source and conserved current | `phase_descends`, `character_integer` (Paper I), `current_conserved` (`Unification/Chain/FieldEquations`); G&E rows 121, 252 (F) | F | same content as G&E rows 121 and 252 |  |
| 1160 | Proposition 5.16: the phase stiffness is measured in the action unit (α_ph of degree zero) | `joint_action_constants`, `stiffness`, `alpha_unit` (`Unification/Chain/Constants`); G&E row 215 (F) | F | same content as G&E row 215 |  |
| 1184 | Theorem 5.17: Maxwell infrared classification | `one_functional`, `einstein_maxwell`, `maxwell_iff`, `maxwell_free` (`Unification/Chain`); G&E rows 188, 200, 230 (F) | F | same content as G&E Theorem 5.1 |  |
| 1280 | Proposition 5.18: canonical reduction (π⁰ = 0, Gauss constraint, two degrees of freedom) | — | N |  |  |
| 1318 | Corollary 5.19: structural Maxwell closure | rows 795, 906, 1080, 1160, 1184 | F | composition of F rows |  |
| 1330 | Proposition 6.1: Einstein completion reunifies the full metric carrier (linear constraints fix the scalar/vector potentials) | — | N |  |  |
| 1383 | Theorem 6.2: derived tensor projection and universal infrared residue | Paper I l. 3193 (F): `positive_residue`; `static_tt_pair` (`Unification/Chain/StaticNewton`); G&E rows 82, 221a (F) | F | same content |  |
| 1455 | Theorem 6.3: Einstein–Hilbert kinetic action from minimal physical closure | `grade_two`, `weyl_rank_four`, `joint_form`, `one_functional`, `einstein_maxwell` (`Unification/Chain`); G&E rows 178–188 (F) | F | same content as G&E Theorem 5.1 |  |
| 1502 | Corollary 6.4: generated vacuum-density extension (Λ = 0 unmarked) | `joint_form` (`Unification/Chain/JointForm`), Paper I `no_cosmological_term_flat` (G&E row 180, F); `vacuum_channel`, `rotation_invariant_scalar` (`Gravity/Consequences`), `only_scalar_channel` (`QGModes`), `einstein_iff` with the source `−ρ_vac g` (CJP rows 536a, 536b, F) | F | `Λ = 0` on the unmarked closure (G&E row 180); a nonzero `Λ` is fed only by a generated scalar (trace) datum and enters as `ζ∫(R − 2Λ)` (CJP rows 536a, 536b) |  |
| 1563 | Lemma 6.5: linearized carrier naturality | `einstein_quadratic_gauge` (`PaperII/EinsteinSeed`) | S |  |  |
| 1580 | Lemma 6.6: Einstein second variation is Fierz–Pauli | `einstein_quadratic_eq_fp` (`PaperII/EinsteinSeed`) | S |  |  |
| 1622 | Proposition 6.7: one carrier, one total Hilbert source | `one_coupling` (`Unification/Chain/SourceQuantum`); G&E row 245 (F) | F | same content as G&E Theorem 6.1 (i) |  |
| 1654 | Theorem 6.8: quadratic phase energy and Hilbert naturality | `phase_source`, `lorentz_force` (`Unification/Chain/FieldEquations`); `phase_stress_trace`, `phase_energy`, `phase_metric_variation`, `phase_stress_conservation` (`PaperII`); G&E row 246 (F) | F | same content as G&E Theorem 6.1 (ii) |  |
| 1735 | Proposition 6.9: first nonlinear Ward identity | — | N |  |  |
| 1753 | Proposition 6.10: universal self-stress coupling | — | N |  |  |
| 1786 | Proposition 6.11: Ward–Deser tower | — | N |  |  |
| 1811 | Corollary 6.12: coefficient-level Einstein closure | — | N | follows from 6.11 |  |
| 1824 | Theorem 6.13: Einstein equations of the primitive closure | `palatini`, `hilbert_variation`, `einstein_iff` (`Unification/Chain`); G&E row 200 (F) | F | same content as G&E Theorem 5.1 |  |
| 1851 | Corollary 6.14: geodesic free fall of a small source | `TubeSource.of_relabelling`, `geodesic_free_fall_derived`, `tube_conservation`, `christoffel_form`, `part_conservation` (`PaperII/TubeConservation`); `geodesic_free_fall`, `monopole_law`, `dipole_law` (`PaperII/TubeMoments`), `geodesic_of_moments` (`PaperII/Geodesic`) | F | Conservation derived as in the text: relabelling invariance of the populated action (Paper I `hinv_of_relabelling`, row 3348 F, with `Cited.RelabellingFlow`) gives `covariant_conservation`, turned into `∂_μ J^{μν} = −Γ^ν_{αβ} J^{αβ}` for a `C¹` symmetric invertible metric; the tube part agrees with the total source near the tube and vanishes off it (disjointness, supposition of (ii)); the connection at the centre (`hlead`), the centre and the vanishing dipole are the leading-order supposition of the statement. Part (i) is Paper I l. 3348 (F) | `tubeSource_nonvacuous` (static bump, nonzero monopole, flat connection) |
| 1966 | Proposition 7.1: carrier–Einstein symplectic identity | `carrier_form` (`Unification/Chain/CarrierFlux`) | S | the restriction to the TT block to be checked |  |
| 2013 | Previous result: carrier Heisenberg extension of the TT Cauchy space | Paper I l. 4143 (F): `centre_action_line`, `weyl_system_unique` | F | restates the Paper I row |  |
| 2044 | Proposition 7.3: restriction of the carrier action character | `repRestrict`, `restrict_chi`, `tensor_one_hbar` (`QGKinematics`; CJP row 160, F); `carrier_quantum`, `carrier_form`, `weights_one` (G&E rows 90, 253, F) | F | the restriction of the character to the tensor Weyl algebra is CJP row 160 |  |
| 2076 | Theorem 7.4: gravitational Weyl representation | Paper I `weyl_system_unique`; `QGKinematics` (CJP) | S | the finite positive-frequency TT sector to be checked |  |
| 2184 | Theorem 7.5: quantum–Einstein bridge | 7.1, 7.3, 7.4, 6.13 | P | the coherent classical limit (Supplement S5.3) is not formalized |  |
| 2230 | Proposition 8.1: provenance of the scalar eigenchannel | Paper I Suppl. l. 759 (F): `projector_provenance` | F | the scalar projectors admitted are marked ones (Definition 8.2); the pole count is Paper I l. 3193 |  |
| 2262 | Definition 8.2: regular common-cone scalar eigenchannel | `ScalarChannel` (`PaperII/ScalarBridge`) | T | Clauses (i)–(iii) of the text of 26/12/2026 are fields; the time-kinetic coefficient is derived (`calib`) |  |
| 2269 | Proposition 8.3: common cone and scalar stability | `ScalarChannel.invariant`, `ScalarChannel.principal`, `ScalarChannel.common_cone`, `ScalarChannel.stable`, `ScalarChannel.state_iff`, `noExpGrowth_iff` (`PaperII/ScalarBridge`) | F | Text of 26/12/2026 (`II_v20261226_estabilidad`). (a) the reading `natural` (primitive congruence, Paper I Prop. 3.4 and Cor. 4.10; the scalar mark preserves the stabilizer by definition) gives the invariance, then quarter turns and a boost. (b) the equivalence «clause (iii) of Definition 8.2 iff `H_S ≥ 0`» is proved in both directions: `H < 0` gives the history `e^{√(−H/Z) t}`; for `H ≥ 0` every homogeneous history is bounded by an affine function of `|t|` (energy for `H > 0`, affine history for `H = 0`), which dominates no exponential | `scalarWitness` |
| 2290 | Lemma 8.4: a common null cone fixes the principal form | `common_null_cone` (dimension `m + 1 ≥ 3`), `ScalarChannel.principal`, `ScalarChannel.calib` (`PaperII/ScalarBridge`) | F | Null covectors `e⁰ ± eⁱ`, `e⁰ + (eⁱ + eʲ)/√2`, as in the text. `Z_S = κ g_V(e_S, e_S) > 0`: the time-kinetic coefficient is the block Hessian on the marked direction, and the block Hessian is `κ g_V` by `self_calibration_from_bareness` (Paper I row 3414, F); `κ > 0` once the action orientation is fixed (Paper I Lemma 5.24); `g_V(e_S, e_S) > 0` is Definition 8.2 (ii) | `scalarWitness` |
| 2307 | Theorem 8.5: Klein–Gordon bridge | `ScalarChannel.klein_gordon`, `ScalarChannel.stable`, `kg_dispersion` (`PaperII/ScalarBridge`, `PaperII/ScalarChannel`) | F | Reduced Lagrangian identity with `φ = √Z σ`, `μ² = H/Z`, the dispersion relation with `m = ħμ/c`, and the radial equation of `e^{−μr}/(4πr)`; `H ≥ 0` from `stable` (8.3 (b)); the Euler–Lagrange equation is standard (`CITED.md`) | `scalarWitness` |
| 2363 | Previous result: one frequency complex coefficient, independent helicity operator | Paper I l. 3912 (F): `Jf_sq`, `Kp_Jf_comm`, `helicity_split` | F | restates the Paper I row |  |
| 2383 | Theorem 8.7: controlled Schrödinger limit | `envelope_exact`, `schrodinger_identity`, `schrodinger_bound` (`PaperII/ScalarBridge`, `PaperII/ScalarChannel`) | F | `m_S > 0` is in the statement. Exact envelope equation (both directions) with the rest-phase factor; dispersion identity and pointwise bound on `|p| ≤ ε m c`; the operator form is Plancherel (`CITED.md`) |  |
| 2441 | Corollary 8.8: reduction of the scalar eigenchannel | `ScalarChannel.reduction`, `ScalarChannel.klein_gordon`, `envelope_exact` (`PaperII/ScalarBridge`) | F | The statement says «regular stable»: `H ≥ 0` is a supposition of the corollary; it is derived in row 2269 (b) from clause (iii) of Definition 8.2. Common cone, `Z > 0`, Klein–Gordon reduction, free Schrödinger bound | `scalarWitness` |
| 2498 | Proposition 9.2: static same-datum return `DΦ = I_L` | `SameDatumPort.static_return`, `SameDatumPort.prep_eq`, `SameDatumPort.least_storage` (`PaperII/SameDatum`); Paper I `BarePort.static_return` (l. 539, F) | F | `D Φ = I_L` from Paper I; the kernel component is excluded by the reading `unmarked` (presentations related by an isometry fixing `D` carry one description: projector provenance and selector clause), then `unmarked_section` | `sameDatumWitness` (`H = ℝ`, `D = id`, over `constWorld`) |
| 2540 | Theorem 9.3: Riesz storage law | `SameDatumPort.storage` (`PaperII/SameDatum`), from `storage_law` | F |  | `sameDatumWitness` (`H = ℝ`, `D = id`, over `constWorld`) |
| 2588 | Lemma 9.4: the same-datum storage is the whole bare increment | `PrimitiveExtension.no_bare_tail` (`PaperII/SameDatum`) | F | F with a **declared exclusion** (`unproduced`): the remainder beyond the port energy of the same-datum preparation either changes a recorded relation (a new change, later stage: Paper I Prop. 3.2 (b), (c)) or changes none (redundant, removed by primitive congruence, Prop. 3.4); the postulate then makes it constant, and it vanishes at `0` | `extensionWitness` (`V = c₂X² + ½X⁴` on `ℝ`) |
| 2636 | Theorem 9.5: exact quartic closure `c₄ = 1/(2DD*)` | `PrimitiveExtension.exact_quartic` (`PaperII/SameDatum`) | F | uses the declared exclusion of row 2588 | `extensionWitness` |
| 2679 | Corollary 9.6: single nonlinear handoff | `PrimitiveExtension.handoff` (`PaperII/SameDatum`) | F | uses the declared exclusion of row 2588 | `extensionWitness` |

## Supplement

| l. | Statement | Lean | Verdict | Missing, or to check | Nonvacuity |
|---|---|---|---|---|---|
| S 142 | Proposition S1.1: common-cone constitutive reduction `Z_E = Z_B` | — | N |  |  |
| S 189 | Proposition S1.2: static phase-response Green law (Coulomb kernel) | `static_equation`, `static_response`, `unit_source` (`Unification/Chain/StaticField`); G&E row 338 (F) | F | same content |  |
| S 238 | Corollary S1.3: derived Einstein antecedent | 6.2, 6.6 | S |  |  |
| S 269 | Corollary S1.4: metrological embedding of the unit-character charge | — | N |  |  |
| S 309 | Proposition S1.6: natural return bundle over characteristic data | `Unification/RayCircle` | S | the smooth rank-two bundle over `N⁺_reg` to be located |  |
| S 346 | Corollary S1.8: downstream position of quartic and higher phase responses | `grade_two`, `joint_form` (`Unification/Chain`); G&E row 178 (F) | F | the grades above two are excluded at the primitive stage |  |
| S 364 | Proposition S1.9: finite-resolution consistency realization | — | N |  |  |
| S 380 | Proposition S1.10: tensorial comparison channel and its constrained status | Paper I `euler_rank` | S | to be checked |  |
| S 407 | Corollary S1.11: connections are first jets of the phase torsor | standard, `CITED.md` (as 823–876) | T | standard; functoriality under isomorphisms of the descended data is that of `J¹` |  |
| S 436 | Proposition S1.12: the Maxwell seed has one coefficient | `no_DF`, `flat_form` (`Unification/Chain/Invariants`); G&E row 180 (F) | F | same content |  |
| S 881 | Corollary S2.1: forward tensor closure chain | 6.2, 6.3, 6.6 | S |  |  |
| S 902 | Proposition S2.2: physical tensor quotient | `static_tt_pair` (`Unification/Chain/StaticNewton`), Paper I `positive_residue`; G&E row 221a (F) | F | same content |  |
| S 955 | Definition S2.3: connection-bilinear notation | — | T |  |  |
| S 986 | Proposition S2.4: explicit cubic coefficient of the metric action | — | N |  |  |
| S 1041 | Proposition S2.5: explicit quartic representative and Ward-complete contact term | — | N |  |  |
| S 1095 | Proposition S2.6: coefficient-level closure of the Einstein recursion | — | N |  |  |
| S 1134 | Proposition S2.7: placement of nonminimal gravitational terms | `curvature_squared_of_carrier` (`Unification/Chain/CurvatureSquared`) | P | tensor mass and extra poles to be located |  |
| S 1163 | Proposition S2.9: low-momentum matching of gapped metric complements (Schur–Feshbach) | — | N | Feshbach is in other chains; to be linked |  |
| S 1201 | Corollary S2.10: reference-source normal form | — | N |  |  |
| S 1247 | Theorem S2.11: curvature-grade closure orders generated data | `grades_high` (`Unification/DerivativeGrading`) | P |  |  |
| S 1389 | Proposition S4.1: Green-residue covariance | — | N |  |  |
| S 1439 | Proposition S5.1: representative-independence of the restricted symplectic current | — | N |  |  |
| S 1502 | Proposition S5.3: closed-time-path coherent limit | — | N |  |  |

## Log

* 25/12/2026: first inventory, 89 statements.
* 25/12/2026: first batch. The results of Paper I restated in Paper II, F with their Paper I rows; Section 4 F (`ActionHandoff`); Section 9 F (`SameDatum`, from the postulate: same-datum return from Paper I, the kernel component and the bare remainder excluded by readings); the statements of Sections 5–7 that coincide with rows of the G&E audit, F with those rows; the facts on principal connections, T (standard, cited).
* 25/12/2026: Section 8 and Corollary 6.14 read against the text: 8.1 F; 6.14, 8.3, 8.4, 8.5, 8.7, 8.8 P (missing pieces named).
* 25/12/2026, independent review of batch 1: no blocking finding. `unproduced` declared as an exclusion (row 2588); witnesses `sameDatumWitness`, `extensionWitness` for Section 9; row 1502 linked to CJP rows 536a/536b (Λ ≠ 0 only from a generated scalar datum); row 2044 cites CJP row 160. The other rows of the batch approved.
* 26/12/2026: Section 8 and Corollary 6.14 formalized (`PaperII/ScalarBridge`, `PaperII/TubeConservation`): 1851, 2290, 2383, 2441 → F; 2269 and 2307 stay P with one missing piece (the return of the marked scalar channel, 8.3 (b)). Count: F 50, S 9, P 5, N 17, T 8.
* 26/12/2026: independent review of the Section 8 / Cor. 6.14 batch: all status changes approved; notes added (scalar mark in `natural`, stability as supposition of 8.8, higher orders of the tube outside 6.14).
* 26/12/2026: Paper II text of 26/12/2026 (`II_v20261226_estabilidad`, approved by Juan): Definition 8.2 gains clause (iii) and Proposition 8.3 (b) becomes «(iii) iff `H_S ≥ 0`». 2269 and 2307 → F (`noExpGrowth_iff`, `state_iff`). Count: F 52, S 9, P 3, N 17, T 8.
