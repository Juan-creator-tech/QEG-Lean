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
| Eq. (4.4) | Levi-Civita connection | `Naturality`, `NaturalityExists`, `Readings`, `Jets` | `natural_eq_levi_civita`, `exists_unique_natural`, `connection_law_iff`, `covariant_eq_levi_civita`; jet laws derived: `pullback_jet`, `vpull_jet` |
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

Cited and not formalized: the passage from modes to fields in Sec. 8 (Lee–Wald, Kay, Fock space,
`T = I + 2N`), and the uniqueness of the decaying static solution (Liouville/Weyl). The real
continuum `V = ℝ ⊗ W` is the paper's modelling (uniqueness of the real extension proved).

From the principle alone (`QEG/Substrate.lean`): `minimal_determined_grade` (Thm. 3.8 with Prop. 3.5), `metric_of_generation` (Thm. 4.1 from Principle 3.1), `return_iff` (Lemma 7.1 and Thm. 7.3: a persistent return exists exactly for `D = 4`).
