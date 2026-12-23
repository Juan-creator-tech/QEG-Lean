# Gravitation and electromagnetism paper (v12), statement by statement

The paper is `QEG_GravityElectromagnetism_v12.tex` with its Supplement. Line numbers refer to the main file. This is the only
count of the paper. A row changes only together with the Lean change that justifies it.

Verdicts, as in `AUDIT_PAPER_I.md`:

* **F**: the Lean statement is the one of the text, it is proved, and each hypothesis is an earlier theorem that is cited,
  standard theory cited in `CITED.md`, or a supposition of the statement itself; a reading `World.Part` of the one world of the
  postulate counts as the postulate applied to a named quantity;
* **S**: stated and proved, starting point not checked; **P**: partial, the missing sentence named; **H**: something the
  text derives enters as a field, a hypothesis, a definition or a premise; **N**: absent; **T**: definition, convention or
  citation of a previous manuscript, nothing to prove here.

Nonvacuity: the last column names a nontrivial example of the hypotheses. An empty cell means that it has not been checked.

Total: F 29, S 0, P 3, H 4, N 3, T 2 (41 statements), fifth independent review, 23/12/2026.

| Line | Statement | Lean (`QEG/Unification/Chain/`) | Verdict | Note | Nonvacuity |
|---|---|---|---|---|---|
| 33 | Theorem 1.1 (Unification), (i)–(iv) | `gravity_electromagnetism` (`Master`) | H | composite: inherits H of 290, 306, 330, 359, 367 and P of 221 | `Example.example_exists` |
| 82 | Previous result: quadratic comparison, Lorentzian signature, three spatial dimensions, one massless pole of Fierz–Pauli symbol, TT plane of dimension two | `OneChain` (Paper I), `tensor_pole_master`, `HistoryRealization.lorentzian`, `dimension_four` | F | Paper I, audited |  |
| 86 | Previous result: the history return on the TT plane is `exp(tωI)`, periodic, helicities `±2` | `return_circle`, `returnOp_circle` (`ReturnCircle`) | F | `return_circle` |  |
| 90 | Previous result: `𝕂 = κ 𝕂̂`, one modulus inherited by every block; one `ħ` | `calibration` (`Calibration`), `modulus` (`Modulus`), `carrier_quantum` (`SourceQuantum`) | F | via `calibration` (reading `StaticPorts.factor`, a `factorWorld`) and `carrier_quantum`; `common_modulus_bare` is no longer in the chain |  |
| 96 | `M_reg` open and dense |  | N | definition T; «open and dense» not in Lean (on the chain's flat realization `M_reg` is everything) |  |
| 102 | Lemma 4.1 (i): the circle depends only on the null ray; one circle `𝓡_x` | `return_circle`, `rotation_double`, `return_on_ray` (`ReturnCircle`) | F |  |  |
| 103 | Lemma 4.1 (ii): the frames form a torsor; no frame is fixed by the records | `origin_unread`, `no_origin_recorded` (`PhaseOrigin`) | F | `originWorld` |  |
| 104 | Lemma 4.1 (iii): cocycle, principal bundle, trivial (`χ : SO⁺(1,3) → U(1)` trivial) | `frame_equivariant`, `bundle_trivial` (`PhaseOrigin`) | F | `frameWorld`, `χ` trivial |  |
| 121 | The characters of the circle form `ℤ`; the charge is an integer multiple |  | N | characters of `U(1)` are `ℤ` (standard); integer charge (Paper II) not formalized |  |
| 123 | Connections are the sections of `J¹P/U(1)`; a change of origin shifts `a` by `dϑ`; admissibility is pointwise |  | T | `J¹P/U(1)` standard; pointwise admissibility is the form of the reading `admWorld` |  |
| 127 | Proposition 4.2: every connection is admissible; curvatures exact, closed on contractible regions | `adm_all`, `every_connection` (`PhaseOrigin`) | F | Poincaré cited |  |
| 150 | Theorem 4.3: weights two and one, no equivariant map, `2 + 2` | `null_frame` (`NullFrame`), `radiative_content`, `readings_independent` (`Radiative`) | F |  |  |
| 178 | The grading by derivatives; factor property; minimal closure selects the first closed grade | `dens_natural`, `dens_phase`, `dens_character` (`JointDensity`), `refine_sq` (`Selection`), `grade_two` (`GradeTwo`) | F | orders via `orderWorld`; character `t²` of `refine_sq` |  |
| 180 | Grade zero: the cosmological coefficient is zero (weight `−1`, no unit in the records) | `joint_form` (`JointForm`) | F | statement as in the text; `Λ = 0` from the homogeneity `t²`, not from the weight `−1`: another valid route |  |
| 180 | Grade one: no scalar linear in `f` | `no_DF` (`Invariants`) | F | `no_DF` |  |
| 180 | Grade two: `R`, `f²`, `f f̃`; `f f̃` a divergence | `flat_form` (`Invariants`), `joint_form` (`JointForm`), `weyl_rank_four` (`WeylFour`) | F | `weyl_rank_four` proved |  |
| 184 | The quadratic symbol excludes `R²`, `Ric²`, `Riem²` except Gauss–Bonnet |  | N | exclusion of curvature-squared terms by the quadratic symbol not in Lean |  |
| 188 | Theorem 5.1: the action `c³/(16πG_N) ∫R − ħ/(16πα) ∫f²`, no cosmological term | `one_functional`, `einstein_maxwell` (`EinsteinMaxwell`) | F |  |  |
| 209 | Theorem 5.1: both coefficients are restrictions of one modulus `κ` | `modulus` (`Modulus`), `calibration` (`Calibration`) | F | `calibration` |  |
| 215 | Theorem 5.1: `Z_ph = ħ/(4πα)`; `α` invariant under a change of unit | `joint_action_constants`, `stiffness`, `alpha_unit` (`Constants`) | F | `Z = ħ/(4πα)` is the definition of `α`; `alpha_unit` |  |
| 221 | Theorem 5.1: tensor coefficient fixed by the static reciprocity; ratio `ħG_N/(αc³)` | `ratio` (`Constants`) | P | the ratio is algebra; «fixed by the static reciprocity (Paper III, Thm 10.42)» not in Lean: `newtonG` defines `G_N` from `c` |  |
| 197 | Theorem 5.1: vanishing mixed Hessian at the phase vacuum | `phase_quadratic` (`Radiative`) | F |  |  |
| 200 | Theorem 5.1: Einstein equations with the phase stress; Maxwell equations | `palatini` (`Palatini`), `hilbert_variation` (`HilbertVariation`), `einstein_iff` (`Einstein`), `maxwell_iff`, `maxwell_free` (`FieldEquations`) | F |  |  |
| 230 | A prescribed current gives `(4πα)⁻¹ ∇f = j` | `maxwell_iff` (`FieldEquations`) | F |  |  |
| 245 | Theorem 6.1 (i): one coupling; the total source is the sum | `one_coupling` (`SourceQuantum`) | F |  |  |
| 246 | Theorem 6.1 (ii): Hilbert source, traceless, positive energy, Lorentz force | `phase_source`, `lorentz_force` (`FieldEquations`) | F |  |  |
| 252 | Theorem 6.1 (iii): conservation of the current | `current_conserved` (`FieldEquations`) | F |  |  |
| 253 | Theorem 6.1 (iv): one symplectic form and one `ħ`; the pairing formula with one coefficient; `ℓ² = 8ħG_N/(αc³)` | `carrierSym_strain`, `carrierSym_phase`, `flux_joint`, `carrier_form`, `weights_one`, `carrier_form_properties`, `current_mean`, `carrierOmega_nondeg` (`CarrierFlux`), `carrier_quantum`, `one_quantum` (`SourceQuantum`) | P | waves of different momenta do not pair: in the definition of `carrierOmega`; to be derived from `FFTOrthogonalSymbols` |  |
| 290 | Previous result (Paper III, Thm 10.29): `K_e`, `𝒢_⋆` as shear and volume readings; product `3/5` | `static_modulus`, `static_product` (`StaticConstants`); `phase_half_angle`, `odd_transport`, `unit_phase_shear`, `unit_phase_shear_nonvacuous`, `energy_conjugate`, `unit_energy_volume`, `static_reciprocity_readings` (`StaticReadings`) | F | derived: the phase is a frame rotation by `θ/2` (`phase_half_angle`); the phase line couples through the odd coordinate of a relation, the term of the relation in `Incidence.op` being `2κᵢP₋` (`odd_endpoint_operator`, `relationTerm_endpoint`, `relationTerm_odd`); the displacement of the phase source is carried by the odd block and by the link character (`PhaseDisplacement.toOddBlock`, `OddBlockDisplacement.toLink`); the unit phase in the oriented transverse plane is the simple shear of angle one with `tr S_ph² = 1/2`, a rigid rotation being excluded by the rank-one form (`unit_phase_shear_plane`); the unit energy field is `I/3` (`energy_conjugate`, `unit_energy_volume`); `𝒢 K_e = 3/5` on these fields (`static_clause`, clause 9 of the master theorem); definitions of the statement (iii): `PhaseDisplacement.carries`, `hTT`, `hrot`, `φ`; first-order polar decomposition cited; witness `phase_displacement_nonvacuous` |  |
| 306 | Previous result (Paper III, Thms 6.17, 7.20): `z`; the formula of `α_ret⁻¹` with `q` | `gluing_number`, `green_number`, `storage_number` (`PhaseSeed`), `history_load` (`PhaseHistory`), `pair_state`, `stored_quartic`, `fast_gram`, `PhaseCarrier.phase_return` (`PhaseFast`) | F | theorems of the chain: `z_product`, `g_eq`, `quarter_x`, `retain_eq`, `subcellLeak_subcell`, `survival_retained`, `transfer_cayley`, `first_cayley`, `stored_quartic`, `fast_gram`; standard theory cited: Williamson/Arnold, Feshbach, Schur, Chernoff; definitions of the text: `gen` (`v = b ⊕ w`, `Σ = vv*`, with `gen_moments`), the normalization of `fastImage`, `unitStore`; T by exclusion (the alternative would be a scalar or operator that no datum distinguishes): `onePass`, `oneWeight`, `oneShear` |  |
| 319 | The renewal `α_ret = Σ z(zu)ⁿ`, `α_ret⁻¹ = z⁻¹ − u` | `PhaseCarrier.returned_sum` (`PhaseFast`) | T | `returned` (the sum of the series) is only a name; `em_identification` gets `α` from `action_renewal` |  |
| 330 | Proposition 7.1: `4πZ⁽⁰⁾/ħ = 1/z` | `PhaseCarrier.bare_stiffness`, `pass_flux` (`PhaseFast`) | F | the stiffness as source over flux is a definition of the text; `z` as the composite of the three responses is `onePass`/`z_product` (exclusion of a fourth response, T by the text's own argument) |  |
| 334 | Proposition 7.1: `α = α_ret` | `rest_renewal`, `action_renewal`, `em_identification`, `rest_iff`, `unit_source`, `alpha_value` (`StaticConstants`), `alpha_quantum` (`Master`) | F | from the reading `restWorld`; the value of `u` inherits 306 | `Example.alpha_free` (the reading is needed) |
| 331 | Proposition 7.1: `4πZ/ħ = 1/z − u` | `PhaseCarrier.dressed_stiffness` (`PhaseFast`), `action_stiffness` (`StaticConstants`) | F |  |  |
| 338 | Proof of 7.1: the static field of a stiffness `Z` is `q/(4πZ r)`; unit character `q = ħ` | `static_equation`, `static_response` (`StaticField`), `unit_source` | F |  |  |
| 359 | The kinetic coefficient `4πz` of the loop; its load `4π²(1 − e^{−z})` | `history_load` (`PhaseHistory`), `bare_stiffness` | F | coefficient `4πz`: `oneScalar` reading, `g_eq`; quarter response `π/2`: `quarter_x`, `quarter_response` from the postulate (frequency 1 from the first return, `omega_one`; endpoint by the marked-point reading `PhaseLoop.endpoint`; normal form cited, Williamson/Arnold); survival: balance `leakWorld` with the leak taken through the carrier determination `history.P` (`subcellLeak_eq`), `retain_eq`, `survival_retained`, then `history_unique` |  |
| 363 | `α⁻¹ = 137.035999198935…`, window `[137.035998, 137.036]` | `PhaseCarrier.return_window` (`PhaseFast`) | F | arithmetic; the value inherits 306 and 359 |  |
| 367 | `𝒢_⋆K_e = (3/5) 𝒟_G`, `𝒟_G = 1 − (21/5)α² + O(α³)` | `mixed_leg`, `handoff_exchange`, `record_return`, `gram_mean`, `static_laws`, `metric_contact` (`MetricHandoff`) | H | definitions of `MetricHandoff` (Paper III, Lemma 10.34 steps a–e: additive record with unit weight in `gramAt`; `datumE`, `directTT`); the placement of `ρ_TT` in the stiffness and `ρ_sc` on the source (Thm «absolute gravity closure») enters `newton_handoff` as a premise (`handoff_placement` is the algebra); orders beyond the quadratic not modelled |  |
| 380 | Section 8: one physical hypothesis, the other premises readings; only the three standard axioms | `Certificate.lean` | H | the text says «one physical hypothesis, the other premises readings», but definitions not consequences of the postulate remain |  |
| S1 | Supplement S1: the formal content of the postulate (recorded data, congruence, reflexivity, nothing supplied) |  | P | the formal content described (`LabelFree`, `Generated`) is not the postulate of the chain (`World.SingleSubstrate`) |  |
| S5 | Supplement S5: sketches of the static constants and of the return | as rows 290–367 | H | as rows 290–367 |  |

## Log

- 23/12/2026: first independent review of the v12 against the chain at v2.14.0.
- 23/12/2026: the kinetic coefficient of the loop (`g_eq`, reading `oneScalar`), the one-pass amplitude as the product of the three residues (`z_product`, reading `onePass`) and the retained fraction `(1 + δz)⁻¹` of a history subcell (`retain_eq`, reading `leakWorld`; `survival_retained`) are derived from the postulate. Rows 306, 330 and 359 keep H for the quarter response, the record, the source normalization, the enlarged generator and the Cayley return (pending review).
- 23/12/2026, review of ef87092: `oneScalar` faithful (the loop coefficient is F); `onePass` has no independent role for `pass`, so the product is a definition justified by exclusion in Paper III (T); the first `leakWorld` put the leak law in its observable (an equality in disguise) and is replaced: the leak of a subcell is the integral of the one-pass section over it (`subcellLeak`, `subcellLeak_eq`) and the reading is only the balance at the subcell.
- 23/12/2026: `QuarterTurn` rederived (frequency from the first return, endpoint by the marked-point reading, `quarter_x`); the subcell leak taken through the carrier determination `history.P`, with `subcellLeak_subcell` (homogeneity of the determination, `history_unique`); 330 and 359 to F after the second independent review.
- 23/12/2026: first return derived from the boundary pair (`BoundaryTransfer`, `transfer_cayley`); shear weight of the record by the reading `oneShear`; `gen_moments`; 306 to F after the third independent review (exclusions listed in the row).
- 23/12/2026: `StaticReadings` (unit phase shear, unit energy volume, reciprocity on the unit fields); 290 from H to P after the fourth independent review.
- 23/12/2026: 290 to F (fixed oriented plane, odd endpoint coupling of the incidence, phase displacement in the master clause) after the fifth independent review; `handoff_placement`, `newton_handoff` for 367, which stays H.
- 23/12/2026: links to existing Paper III modules (`quarter_orbit_jacobi`, `ExchangeGram` unit fields, `quarter_turn_variation`/`record_gram`), reviewed.
- 24/12/2026: second linking pass (`vmv_mul` from Mathlib, `nullRec_pairing` through `mixed_vertex`, `storage_number_residue`, `recordQ_trace_shear`, `walshVec_eq` with `CubeSpectra`), reviewed.
