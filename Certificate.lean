module

public import QEG
public import QEG.UnificationMaster

/-! Certificate: axioms used by every main theorem of the formalization. -/
-- Section 3: principle of generation
#print axioms QEG.physical_initial_const
#print axioms QEG.invariant_congruent
#print axioms QEG.no_physical_of_no_fixed
#print axioms QEG.economy
#print axioms QEG.economy_stable
#print axioms QEG.physical_even
#print axioms QEG.primitive_grade_le
-- Section 3.3 and 4: regularity, quadratic comparison, metric
#print axioms QEG.quadratic_comparison_rat
#print axioms QEG.real_bilinear_ext
#print axioms QEG.quadratic_comparison
#print axioms QEG.quadratic_homogeneous
#print axioms QEG.even_grade_one_zero
#print axioms QEG.quartic_dim_gt
#print axioms QEG.metric_polarization
#print axioms QEG.Pole.quadratic_rigid
-- Section 5: reciprocity
#print axioms QEG.circulation_zero
#print axioms QEG.history_action
#print axioms QEG.accumulated_eq
#print axioms QEG.history_action_unique
-- Section 6: one pole, Fierz-Pauli, normalization, DeWitt
#print axioms QEG.Pole.one_zero_congruent
#print axioms QEG.Pole.two_zeros_invariant
#print axioms QEG.Pole.homogeneous_monomial
#print axioms QEG.FP.firstVar_eq
#print axioms QEG.FP.gauge_invariant_iff
#print axioms QEG.FP.fierzPauli_invariant
#print axioms QEG.Pole.one_normalization
#print axioms QEG.FP.dewitt_roots
#print axioms QEG.Pole.dewitt_half
#print axioms QEG.Pole.dewitt_minus_one
-- Section 7: return, Lorentzian cone, d = 3, Newton
#print axioms QEG.Return.persistent_return
#print axioms QEG.Return.lorentzian_split
#print axioms QEG.Return.tt_dim_two_iff
#print axioms QEG.Return.Iplus_sq
#print axioms QEG.Return.rot_tt
#print axioms QEG.Return.Iplus_comm_rot
#print axioms QEG.Return.Iplus_skew
#print axioms QEG.Return.refl_conj_Iplus
#print axioms QEG.Return.pol_phase_preserves
#print axioms QEG.Newton.inertia
#print axioms QEG.Newton.free_fall
#print axioms QEG.Newton.equivalence
-- Section 8: hbar ≠ 0
#print axioms QEG.comm_not_implements
#print axioms QEG.implements_iff_nontrivial
#print axioms QEG.weyl_not_comm
#print axioms QEG.primitive_noncommutative
-- Conclusions from the principle alone (Substrate)
#print axioms QEG.Substrate.minimal_determined_grade
#print axioms QEG.Substrate.metric_of_generation
#print axioms QEG.Substrate.return_iff

-- Master theorems (chains) and the standard results they use
#print axioms QEG.Master.chainA
#print axioms QEG.Master.chainB
#print axioms QEG.Master.no_return_high
#print axioms QEG.Master.return_D4
#print axioms QEG.ClosureGrading.primitive_le
#print axioms QEG.Master.chainA_derived
#print axioms QEG.Master.chain_one_pole
#print axioms QEG.Master.one_pole_witness
#print axioms QEG.Master.chainA_witness
#print axioms QEG.Orbits.no_countable_orbit_cover
#print axioms QEG.Orbits.quartic_not_determined
#print axioms QEG.Action.history_action
#print axioms QEG.Action.history_action_unique
#print axioms QEG.Master.dewitt_chain
#print axioms QEG.Master.chain_section6
#print axioms QEG.FP.fp_on_transversal
#print axioms QEG.FP.dewitt_equation
#print axioms QEG.FP.transversal_witness
#print axioms QEG.Master.dewitt_chain_full
#print axioms QEG.Orbits.finrank_quarticN
#print axioms QEG.Orbits.quarticN_not_determined
-- Forms of any degree: meaning of the action, factor property, chain A closed
#print axioms QEG.Forms.exists_perm_repD
#print axioms QEG.Forms.formAct_symOfD
#print axioms QEG.Forms.evalForm_formAct
#print axioms QEG.Forms.formN_not_determined
#print axioms QEG.Forms.three_vars_count
#print axioms QEG.Forms.not_determined_of_three_le
#print axioms QEG.Forms.chainA_closed
-- Coefficients recovered from the form; pair grade determined (Sylvester); witness
#print axioms QEG.Forms.symOfD_repD
#print axioms QEG.Forms.evalForm_injective
#print axioms QEG.Forms.formAct_eq_iff
#print axioms QEG.Forms.evalForm_diagForm
#print axioms QEG.Forms.determined_two
#print axioms QEG.Forms.chainA_closed_witness
-- Section 7: moment laws from the conservation law; Newton and free fall
#print axioms QEG.Moments.integral_fderiv_eq_zero
#print axioms QEG.Moments.integral_coord_mul_fderiv
#print axioms QEG.Moments.hasDerivAt_integral
#print axioms QEG.Moments.monopole_const
#print axioms QEG.Moments.monopole_eq
#print axioms QEG.Moments.first_moment
#print axioms QEG.Moments.momentum_law
#print axioms QEG.Moments.newton
#print axioms QEG.Moments.free_fall
-- Section 7: connection at first order, static term, free fall from the metric
#print axioms QEG.Connection.christoffel_linear
#print axioms QEG.Connection.gamma_static
#print axioms QEG.Connection.free_fall_metric
-- Eq. (LC): the natural first-order connection is Levi-Civita
#print axioms QEG.Naturality.transformJet_normal
#print axioms QEG.Naturality.transformConn_neg
#print axioms QEG.Naturality.natural_eq_levi_civita
#print axioms QEG.Naturality.christoffel_eq_natural
-- Existence: Levi-Civita is natural; the natural density
#print axioms QEG.Naturality.lowered_transform
#print axioms QEG.Naturality.leviCivita_natural
#print axioms QEG.Naturality.exists_unique_natural
#print axioms QEG.Naturality.sqrt_det_natural
#print axioms QEG.Naturality.natural_density_ratio
-- Section 8: two helicities on one symplectic space; quantization; action unit
#print axioms QEG.Helicity.Jf_sq
#print axioms QEG.Helicity.Kp_Jf_comm
#print axioms QEG.Helicity.Jf_symplectic
#print axioms QEG.Helicity.Ω_Jf_pos
#print axioms QEG.Helicity.helicity_split
#print axioms QEG.Helicity.helicity_inter
#print axioms QEG.Helicity.helicity_orthogonal
#print axioms QEG.Helicity.flow_hamilton
#print axioms QEG.Helicity.flow_helicity
#print axioms QEG.Helicity.character_descends
#print axioms QEG.Helicity.weyl_phase_dilation
-- Section 8.3: orbit action, oscillator levels, circular quanta
#print axioms QEG.Fock.orbit_action
#print axioms QEG.Fock.orbit_action_scaling
#print axioms QEG.Fock.ladder_hamiltonian
#print axioms QEG.Fock.circular_number
#print axioms QEG.Fock.circular_ccr
#print axioms QEG.Fock.circular_rotation
-- Section 8.3: the represented state is the vacuum
#print axioms QEG.Vacuum.invariant_form
#print axioms QEG.Vacuum.occupation_on_helicity
#print axioms QEG.Vacuum.vacuum_unique
#print axioms QEG.Vacuum.vacuum_invariant
#print axioms QEG.Vacuum.matrices_match
-- Proposition 7.2: transverse quotient of the massless tensor
#print axioms QEG.TT.null
#print axioms QEG.TT.euler_kernel_iff
#print axioms QEG.TT.gauge_in_kernel
#print axioms QEG.TT.kernel_mod_gauge
#print axioms QEG.TT.tt_quotient
#print axioms QEG.TT.finrank_traceless
#print axioms QEG.TT.tt_dim
-- Proposition 7.3: conserved source and static tail
#print axioms QEG.Tail.static_response
#print axioms QEG.Tail.integral_coord2_mul_fderiv
#print axioms QEG.Tail.virial_zero
#print axioms QEG.Tail.sym_antisym_zero
#print axioms QEG.Tail.virial_first
#print axioms QEG.Tail.kernel_bound
#print axioms QEG.Tail.potential_tail
#print axioms QEG.Tail.static_tail
-- Closing inputs: Euler symbol from the action; conservation from relabelling
#print axioms QEG.TT.fp_null
#print axioms QEG.TT.pol_formula
#print axioms QEG.TT.fp_polarization
#print axioms QEG.TT.stationary_iff_euler
#print axioms QEG.Conservation.conservation_of_relabelling
#print axioms QEG.Conservation.staticStress_of_relabelling
-- Fierz–Pauli coefficients in any dimension; uniqueness in null coordinates
#print axioms QEG.FPGeneral.pol1
#print axioms QEG.FPGeneral.pol2
#print axioms QEG.FPGeneral.pol3
#print axioms QEG.FPGeneral.pol4
#print axioms QEG.FPGeneral.firstVar_general
#print axioms QEG.FPGeneral.fp_invariant_general
#print axioms QEG.FPGeneral.fp_unique_null
#print axioms QEG.FPGeneral.lgen_eq_LFP
-- Dynamic conservation from relabelling invariance (spacetime)
#print axioms QEG.Conservation.conservation_general
#print axioms QEG.Conservation.pd_time
#print axioms QEG.Conservation.pd_space
#print axioms QEG.Conservation.localizedSource_of_relabelling
#print axioms QEG.Conservation.free_inertia
-- Coupling invariance from the principle of generation
#print axioms QEG.Coupling.physical_translation_invariant
#print axioms QEG.Coupling.invariant_quadratic_orthogonal
#print axioms QEG.Coupling.coupling_vanishes
#print axioms QEG.Coupling.momentum_conservation
#print axioms QEG.Coupling.localizedSource_of_generation
-- The vacuum is the primitive state (Theorem 3.8 applied to states)
#print axioms QEG.VacuumPrimitive.mk_invariant
#print axioms QEG.VacuumPrimitive.determined_iff
#print axioms QEG.VacuumPrimitive.vacuum_is_primitive
#print axioms QEG.VacuumPrimitive.vacuum_primitive_witness
-- External force from relabelling invariance in a background metric
#print axioms QEG.Conservation.covariant_conservation
#print axioms QEG.Conservation.newtonian_force
-- Proposition 7.3: vector and TT blocks carry no 1/r tail
#print axioms QEG.Tail.kernel_bound2
#print axioms QEG.Tail.potential_charge_free
#print axioms QEG.Tail.potential_dipole_free
#print axioms QEG.Tail.current_zero
#print axioms QEG.Tail.vector_tail
#print axioms QEG.Tail.tt_tail
-- Formal readings of the principle, derived
#print axioms QEG.Readings.physical_iff_generated
#print axioms QEG.Readings.physical_of_generated
#print axioms QEG.Readings.stageOf_trivial
#print axioms QEG.Readings.countable_cover_iff_records
#print axioms QEG.Readings.fixedByRecords_iff_countable
#print axioms QEG.Readings.determined_iff_records
#print axioms QEG.Readings.covD_transformConn
#print axioms QEG.Readings.connection_law_iff
#print axioms QEG.Readings.natural_of_covariant
#print axioms QEG.Readings.covariant_eq_levi_civita
-- Pole and vacuum gradings on the derived reading of "determined"
#print axioms QEG.Readings.invariant_image_countable
#print axioms QEG.Readings.undetermined_of_invariant
#print axioms QEG.Readings.pole_determined_iff
#print axioms QEG.Readings.one_pole_derived
#print axioms QEG.Readings.one_pole_derived_witness
#print axioms QEG.Readings.fixes_invariant
#print axioms QEG.Readings.vacuum_determined_iff
#print axioms QEG.Readings.vacuum_primitive_derived
#print axioms QEG.Readings.vacuum_primitive_derived_witness
-- Flatness of the primitive stationary substrate
#print axioms QEG.Connection.christoffel_smul
#print axioms QEG.Connection.riemann_smul
#print axioms QEG.Connection.scalar_smul
#print axioms QEG.Connection.scalar_constCurv
#print axioms QEG.Connection.stationary_flat
#print axioms QEG.Connection.riemann_const
#print axioms QEG.Connection.flat_witness
#print axioms QEG.Connection.charQ_smul
#print axioms QEG.Connection.positive_dilation_is_unit_change
-- Isotropy and homogeneity of the stationary curvature
#print axioms QEG.Connection.refl_preserves
#print axioms QEG.Connection.odd_vanish
#print axioms QEG.Connection.planeMap_preserves
#print axioms QEG.Connection.act4_planeMap
#print axioms QEG.Connection.isotropic_const_curv
#print axioms QEG.Connection.constCurv_of_lowered
#print axioms QEG.Connection.stationary_flat_unmarked
-- Lemma 7.1 derived: Schur, irreducible minimal polynomial, quadratic structure
#print axioms QEG.Lemma71.schur
#print axioms QEG.Lemma71.commute_aeval
#print axioms QEG.Lemma71.minpoly_irreducible
#print axioms QEG.Lemma71.quadratic_structure
#print axioms QEG.Lemma71.persistent_return_derived
-- Theorem 6.2 for analytic symbols: U constant
#print axioms QEG.AnalyticU.zero_of_eventually
#print axioms QEG.AnalyticU.analytic_everywhere
#print axioms QEG.AnalyticU.iteratedDeriv_zero_of_ne
#print axioms QEG.AnalyticU.zero_of_derivs
#print axioms QEG.AnalyticU.homogeneous_analytic
#print axioms QEG.AnalyticU.U_constant
-- Corollaries 7.5-7.6: the term dropped at leading order, kept and bounded
#print axioms QEG.Moments.mass_source
#print axioms QEG.Moments.mass_law
#print axioms QEG.Moments.first_moment_law
#print axioms QEG.Moments.source_bound
#print axioms QEG.Moments.newtonian_mass_identity
#print axioms QEG.Moments.mass_rate_bound
#print axioms QEG.Moments.first_moment_correction_bound
-- Infinitesimal preservation, Lemma 7.1 from the group, frame transport of isotropy
#print axioms QEG.Lemma71.infinitesimal_preservation
#print axioms QEG.Lemma71.persistent_return_group
#print axioms QEG.Connection.quad_sum
#print axioms QEG.Connection.act4_constForm
#print axioms QEG.Connection.frame_const_curv
-- Metric compatibility: the lowered curvature is antisymmetric in each pair
#print axioms QEG.Connection.dd_symm
#print axioms QEG.Connection.lowerChr
#print axioms QEG.Connection.compat
#print axioms QEG.Connection.differentiable_det
#print axioms QEG.Connection.differentiable_inv_entry
#print axioms QEG.Connection.differentiable_christoffel
#print axioms QEG.Connection.lowered_riemann_antisymm
#print axioms QEG.Connection.pairAntisymm_lowered
-- Flatness assembled at field level
#print axioms QEG.Connection.act4_comp
#print axioms QEG.Connection.act4_one
#print axioms QEG.Connection.act4_pairAntisymm
#print axioms QEG.Connection.isotropic_transport
#print axioms QEG.Connection.isotropic_const_curv_general
#print axioms QEG.Connection.sylvester_frame
#print axioms QEG.Connection.stationary_flat_field
#print axioms QEG.Connection.stationary_flat_field'
-- The unmarked primitive state: one theorem for its conditions
#print axioms QEG.Readings.fixed_of_unmarked
#print axioms QEG.Readings.even_of_unoriented
#print axioms QEG.Readings.scalar_unit_change
#print axioms QEG.Readings.scalar_zero_of_unitfree
#print axioms QEG.Readings.isotropic_of_undirected
#print axioms QEG.Readings.stationary_flat_generated
-- Weyl system constructed; Proposition 8.1 on the actual realizations
#print axioms QEG.Std.weyl_exists
#print axioms QEG.factor_ratio
#print axioms QEG.classical_not_implements
#print axioms QEG.hbar_ne_zero_of_implements
#print axioms QEG.prop81
-- The commutant of SO(n) on traceless symmetric matrices, derived (last axiom removed)
#print axioms QEG.Commutant.det_rot
#print axioms QEG.Commutant.rot_mem
#print axioms QEG.Commutant.T_S_line
#print axioms QEG.Commutant.commutant
#print axioms QEG.Std.commutant_sym_traceless
-- Theorem 6.2 without analyticity: a simple zero suffices
#print axioms QEG.AnalyticU.degree_one_of_simple_zero
#print axioms QEG.AnalyticU.linear_of_simple_zero
#print axioms QEG.AnalyticU.U_constant_simple
-- §3.3 regularity read as "finite order"
#print axioms QEG.AnalyticU.linear_of_degree_one
#print axioms QEG.AnalyticU.homogeneous_deriv
#print axioms QEG.AnalyticU.quadratic_of_degree_two
#print axioms QEG.AnalyticU.quadratic_of_double_zero
#print axioms QEG.AnalyticU.line_homogeneous
#print axioms QEG.AnalyticU.symbol_quadratic
#print axioms QEG.AnalyticU.germ1_iff
#print axioms QEG.AnalyticU.contDiff_one_of_germs
#print axioms QEG.AnalyticU.contDiff_two_of_germs
#print axioms QEG.AnalyticU.contDiff_two_of_germs'
#print axioms QEG.AnalyticU.contDiff_one_of_germs'
-- jet transformation laws derived from the chain rule
#print axioms QEG.Jets.chart_plane
#print axioms QEG.Jets.jac_chart_line
#print axioms QEG.Jets.jac_chart_zero
#print axioms QEG.Jets.curve_deriv
#print axioms QEG.Jets.pullback_jet
#print axioms QEG.Jets.differentiableAt_inv_entry1
#print axioms QEG.Jets.vpull_jet
-- fundamental solution of -Δ in ℝ³, part 1: the approximate identity
#print axioms QEG.Green.hasDerivAt_F
#print axioms QEG.Green.tendsto_F
#print axioms QEG.Green.radial_eta
#print axioms QEG.Green.volume_ball_three
#print axioms QEG.Green.integral_eta
-- fundamental solution of -Δ in ℝ³, part 2: Laplacian of G_ε and Green's identity
#print axioms QEG.Green.contDiff_Geps
#print axioms QEG.Green.fderiv_eq_of_line
#print axioms QEG.Green.fderiv_Geps
#print axioms QEG.Green.fderiv2_Geps
#print axioms QEG.Green.laplacian_Geps
#print axioms QEG.Green.ibp_dir
#print axioms QEG.Green.ibp_dir2
#print axioms QEG.Green.green_eps
-- fundamental solution of -Δ in ℝ³, part 3: ε → 0
#print axioms QEG.Green.hasDerivAt_H
#print axioms QEG.Green.H_zero
#print axioms QEG.Green.integrable_eta
#print axioms QEG.Green.integrable_eta_norm
#print axioms QEG.Green.integral_eta_norm
#print axioms QEG.Green.tendsto_eta
#print axioms QEG.Green.hasCompactSupport_lap
#print axioms QEG.Green.integrable_G0_cut
#print axioms QEG.Green.Geps_le
#print axioms QEG.Green.tendsto_left
#print axioms QEG.Green.fundamental_solution
-- the static response is the Newtonian potential (replaces the Fourier citation)
#print axioms QEG.Green.lap_translate
#print axioms QEG.Green.fundamental_solution_at
#print axioms QEG.Green.integrable_dom
#print axioms QEG.Green.potential_weak
#print axioms QEG.Green.static_potential_solves
#print axioms QEG.Closure.staticCurrent_of_source

-- Long version of Paper I: static return, frames, symplectic current
#print axioms QEG.id_invariant_of_recorded
#print axioms QEG.static_return
#print axioms QEG.static_return_congruent
#print axioms QEG.static_return_linear
#print axioms QEG.Frames.gamma_u
#print axioms QEG.Frames.spatial_metric_pos
#print axioms QEG.Frames.stabilizer_preserves_spatial
#print axioms QEG.Frames.symplectic_current_conserved
-- Paper II
-- ActionLine
#print axioms QEG.PaperII.descent_iff
#print axioms QEG.PaperII.faithful_iff
#print axioms QEG.PaperII.least_orbit
#print axioms QEG.PaperII.char_faithful_iff
#print axioms QEG.PaperII.reparam_ratio
#print axioms QEG.PaperII.action_chart_covariance
-- AdmissibleRegular
#print axioms QEG.PaperII.admissible_generators
#print axioms QEG.PaperII.regular_locus_open_dense
#print axioms QEG.PaperII.le_rank_iff
#print axioms QEG.PaperII.rank_lsc
#print axioms QEG.PaperII.regular_locus_of_family
-- Charge
#print axioms QEG.PaperII.zero_of_discrete
#print axioms QEG.PaperII.char_real
#print axioms QEG.PaperII.integer_weight
-- Cosmological
#print axioms QEG.PaperII.sqrt_det_smul
#print axioms QEG.PaperII.density_covariant
#print axioms QEG.PaperII.cosmological_zero_of_unitfree
-- Currents
#print axioms QEG.PaperII.dd_neg
#print axioms QEG.PaperII.dd_sum
#print axioms QEG.PaperII.curv_gauge
#print axioms QEG.PaperII.current_conservation
#print axioms QEG.PaperII.universal_coupling
-- CurvatureResponse
#print axioms QEG.PaperII.anti_pairAntisymm
#print axioms QEG.PaperII.pairing_swap12
#print axioms QEG.PaperII.pairing_swap34
#print axioms QEG.PaperII.pairing_sub
#print axioms QEG.PaperII.pairing_anti
#print axioms QEG.PaperII.act4_swap12
#print axioms QEG.PaperII.act4_swap34
#print axioms QEG.PaperII.act4_lin
#print axioms QEG.PaperII.act4_anti
#print axioms QEG.PaperII.linear_curvature_response
-- DimensionCollapse
#print axioms QEG.PaperII.Scaling.mass0_dil
#print axioms QEG.PaperII.Scaling.moment1_dil
#print axioms QEG.PaperII.Scaling.centre_dil
#print axioms QEG.PaperII.Scaling.energy_degree
#print axioms QEG.PaperII.Scaling.mass_degree
#print axioms QEG.PaperII.Scaling.rank_one_collapse
-- EinsteinSeed
#print axioms QEG.PaperII.einstein_quadratic_eq_fp
#print axioms QEG.PaperII.einstein_quadratic_gauge
-- Geodesic
#print axioms QEG.PaperII.geodesic_of_moments
-- Heisenberg
#print axioms QEG.PaperII.heis_assoc
#print axioms QEG.PaperII.heis_one
#print axioms QEG.PaperII.heis_inv
#print axioms QEG.PaperII.heis_central_iff
#print axioms QEG.PaperII.heis_restrict_mul
#print axioms QEG.PaperII.hbar_unique
-- Jacobi
#print axioms QEG.PaperII.hasDerivAt_of_second_order
#print axioms QEG.PaperII.hasDerivAt_det_line
#print axioms QEG.PaperII.inv_line_expansion
#print axioms QEG.PaperII.hasDerivAt_inv_line
-- LinearRicci
#print axioms QEG.PaperII.hasFDerivAt_dot
#print axioms QEG.PaperII.pd_cos
#print axioms QEG.PaperII.pd_sin
#print axioms QEG.PaperII.gamma1_wave
#print axioms QEG.PaperII.pd_gamma1_wave
#print axioms QEG.PaperII.linear_ricci_plane_wave
-- MaxwellEL
#print axioms QEG.PaperII.etaPair_comm
#print axioms QEG.PaperII.maxL_line
#print axioms QEG.PaperII.maxL_hasDerivAt
#print axioms QEG.PaperII.etaPair_nondeg
#print axioms QEG.PaperII.maxwell_EL_iff
#print axioms QEG.PaperII.stationary_conserves
-- PhaseClosure
#print axioms QEG.PaperII.rot_lorentz
#print axioms QEG.PaperII.rot_sum
#print axioms QEG.PaperII.no_linear_invariant
#print axioms QEG.PaperII.maxwell_null_iff
#print axioms QEG.PaperII.etaPair_surj
#print axioms QEG.PaperII.radiative_modes_two
#print axioms QEG.PaperII.gens_lorentz
#print axioms QEG.PaperII.coords_lz
#print axioms QEG.PaperII.coords_lx
#print axioms QEG.PaperII.coords_lb
#print axioms QEG.PaperII.quad_invariant
#print axioms QEG.PaperII.ofCoords_antisymm
#print axioms QEG.PaperII.coords_ofCoords
#print axioms QEG.PaperII.phase_quadratic_invariants
-- PhaseConservation
#print axioms QEG.PaperII.curv_diff
#print axioms QEG.PaperII.dd_curv
#print axioms QEG.PaperII.dd_prod
#print axioms QEG.PaperII.dd_Tst
#print axioms QEG.PaperII.phase_stress_divergence
#print axioms QEG.PaperII.phase_stress_conservation
-- PhaseDivergence
#print axioms QEG.PaperII.dd_add
#print axioms QEG.PaperII.dd_sub
#print axioms QEG.PaperII.dd_mul
#print axioms QEG.PaperII.dd_const
#print axioms QEG.PaperII.dd_cmul
#print axioms QEG.PaperII.dd_differentiable
#print axioms QEG.PaperII.dd_comm
#print axioms QEG.PaperII.topological_divergence
-- PhaseStress
#print axioms QEG.PaperII.phase_stress_trace
#print axioms QEG.PaperII.phase_energy
#print axioms QEG.PaperII.phase_stress_quadratic
-- PhaseVariation
#print axioms QEG.PaperII.sum4_trace
#print axioms QEG.PaperII.hasDerivAt_ffInv
#print axioms QEG.PaperII.hasDerivAt_sqrt_det
#print axioms QEG.PaperII.phase_metric_variation
-- Quartic
#print axioms QEG.PaperII.Quartic.rieszVec_inner
#print axioms QEG.PaperII.Quartic.rieszVec_ne_zero
#print axioms QEG.PaperII.Quartic.DDstar_pos
#print axioms QEG.PaperII.Quartic.D_B
#print axioms QEG.PaperII.Quartic.B_inner_ker
#print axioms QEG.PaperII.Quartic.storage_pythagoras
#print axioms QEG.PaperII.Quartic.min_storage
#print axioms QEG.PaperII.Quartic.unmarked_section
#print axioms QEG.PaperII.Quartic.same_datum_forces_id
#print axioms QEG.PaperII.Quartic.norm_B_sq
#print axioms QEG.PaperII.Quartic.c4_pos
#print axioms QEG.PaperII.Quartic.storage_law
#print axioms QEG.PaperII.Quartic.exact_quartic_closure
-- ScalarChannel
#print axioms QEG.PaperII.common_cone
#print axioms QEG.PaperII.kg_dispersion
#print axioms QEG.PaperII.schrodinger_identity
#print axioms QEG.PaperII.schrodinger_bound
-- ScalarConditions
#print axioms QEG.PaperII.scalar_principal_tensor
#print axioms QEG.PaperII.bounded_forces_nonneg
#print axioms QEG.PaperII.scalar_stable
#print axioms QEG.PaperII.return_bounded
#print axioms QEG.PaperII.scalar_stable_of_return
-- ScalingGluing
#print axioms QEG.PaperII.Scaling.hasDerivAt_character
#print axioms QEG.PaperII.Scaling.single_action_character
#print axioms QEG.PaperII.Scaling.common_lorentz_factor
#print axioms QEG.PaperII.Scaling.common_lorentz_factor_pos
#print axioms QEG.PaperII.Scaling.no_amplitude_weight
#print axioms QEG.PaperII.Scaling.pd_dil
#print axioms QEG.PaperII.Scaling.dens_dil
#print axioms QEG.PaperII.Scaling.action_degree
#print axioms QEG.PaperII.Scaling.action_degree_four
#print axioms QEG.PaperII.Scaling.modal_weights
#print axioms QEG.PaperII.Scaling.piQEG_basis
#print axioms QEG.PaperII.Scaling.piQEG_ker
#print axioms QEG.PaperII.Scaling.reference_covariance
#print axioms QEG.PaperII.Scaling.prod_zpow_eq_zpow_sum
#print axioms QEG.PaperII.Scaling.degree_zero_invariant
-- TubeMoments
#print axioms QEG.PaperII.TubeSource.slice
#print axioms QEG.PaperII.TubeSource.hcs
#print axioms QEG.PaperII.TubeSource.integrable
#print axioms QEG.PaperII.TubeSource.integrable_coord
#print axioms QEG.PaperII.TubeSource.integrable_fderiv
#print axioms QEG.PaperII.TubeSource.integral_source
#print axioms QEG.PaperII.monopole_law
#print axioms QEG.PaperII.TubeSource.coord_moment
#print axioms QEG.PaperII.dipole_law
#print axioms QEG.PaperII.geodesic_free_fall
-- Gravity and electromagnetism (QEG/Unification)
-- Independence
#print axioms QEG.Unification.rot_pi_two
#print axioms QEG.Unification.rot_pi_one
#print axioms QEG.Unification.no_equivariant_two_one
#print axioms QEG.Unification.no_equivariant_one_two
#print axioms QEG.Unification.horizontal_vertical_compl
#print axioms QEG.Unification.radiative_content
-- PhaseBundle
#print axioms QEG.Unification.no_recorded_origin
#print axioms QEG.Unification.transition_self
#print axioms QEG.Unification.transition_cocycle
#print axioms QEG.Unification.transition_symm
-- PhaseBundleGlobal
#print axioms QEG.Unification.PhaseCocycle.coordChange_equivariant
-- MixedHessian
#print axioms QEG.Unification.deriv_sq_mul_zero
#print axioms QEG.Unification.mixed_hessian_zero
#print axioms QEG.Unification.mixed_hessian_zero'
#print axioms QEG.Unification.quadratic_homogeneous_two
-- CommonModulus
#print axioms QEG.Unification.pullback_modulus
#print axioms QEG.Unification.block_modulus_unique
#print axioms QEG.Unification.inverse_modulus
#print axioms QEG.Unification.schur_modulus
#print axioms QEG.Unification.alpha_invariant
-- SymplecticSplit
#print axioms QEG.Unification.restrict_antisymm
#print axioms QEG.Unification.symplectic_split
#print axioms QEG.Unification.restrict_nondegenerate
-- MaxwellField
#print axioms QEG.Unification.contDiff_dd
#print axioms QEG.Unification.contDiff_curv
#print axioms QEG.Unification.hasCompactSupport_dd
#print axioms QEG.Unification.hasCompactSupport_curv
#print axioms QEG.Unification.dd_vary
#print axioms QEG.Unification.curv_vary
#print axioms QEG.Unification.dens_expand
#print axioms QEG.Unification.integrable_of_cs
#print axioms QEG.Unification.Admissible.diff_a
#print axioms QEG.Unification.Admissible.diff_φ
#print axioms QEG.Unification.Admissible.curv_a_C1
#print axioms QEG.Unification.Admissible.cont_curv_a
#print axioms QEG.Unification.Admissible.cont_curv_φ
#print axioms QEG.Unification.Admissible.cont_dd_φ
#print axioms QEG.Unification.Admissible.cont_dd_curv
#print axioms QEG.Unification.Admissible.int_lin
#print axioms QEG.Unification.Admissible.int_quad
#print axioms QEG.Unification.Admissible.deltaS_eq
#print axioms QEG.Unification.Admissible.deriv_deltaS
#print axioms QEG.Unification.Admissible.int_Fdφ
#print axioms QEG.Unification.Admissible.int_dFφ
#print axioms QEG.Unification.Admissible.int_Jφ
#print axioms QEG.Unification.Admissible.ibp
#print axioms QEG.Unification.lin_rewrite
#print axioms QEG.Unification.EL_rewrite
#print axioms QEG.Unification.maxwell_first_variation
#print axioms QEG.Unification.continuous_EL
#print axioms QEG.Unification.maxwell_field_iff
-- DirectionalComparison
#print axioms QEG.Unification.comparison_eq
#print axioms QEG.Unification.comparison_moduli
#print axioms QEG.Unification.three_fifths
#print axioms QEG.Unification.comparison_Sph
#print axioms QEG.Unification.comparison_SE
#print axioms QEG.Unification.static_reciprocity
-- SphereMoment
#print axioms QEG.Unification.sphereMap_apply
#print axioms QEG.Unification.preimage_cone
#print axioms QEG.Unification.measurePreserving_sphereMap
#print axioms QEG.Unification.integral_isometry
#print axioms QEG.Unification.continuous_co
#print axioms QEG.Unification.integrable_cont
#print axioms QEG.Unification.integrable_f4
#print axioms QEG.Unification.co_refl
#print axioms QEG.Unification.I4_refl
#print axioms QEG.Unification.I4_odd
#print axioms QEG.Unification.co_perm
#print axioms QEG.Unification.I4_perm
#print axioms QEG.Unification.I4_pairs
#print axioms QEG.Unification.sum_sq_co
#print axioms QEG.Unification.unit_constraint
#print axioms QEG.Unification.norm_wdiag
#print axioms QEG.Unification.co_diagRefl
#print axioms QEG.Unification.I4_rot
#print axioms QEG.Unification.sphere_moment
#print axioms QEG.Unification.σu_pos
#print axioms QEG.Unification.comparison_sphere
-- QuadraticField
#print axioms QEG.Unification.qdens_expand
#print axioms QEG.Unification.integral_sum3
#print axioms QEG.Unification.integral_sum4
#print axioms QEG.Unification.integrable_sum3
#print axioms QEG.Unification.integrable_sum4
#print axioms QEG.Unification.QAdmissible.diff_u
#print axioms QEG.Unification.QAdmissible.diff_φ
#print axioms QEG.Unification.QAdmissible.C1_du
#print axioms QEG.Unification.QAdmissible.cont_du
#print axioms QEG.Unification.QAdmissible.cont_ddu
#print axioms QEG.Unification.QAdmissible.cont_dφ
#print axioms QEG.Unification.QAdmissible.int_T1
#print axioms QEG.Unification.QAdmissible.int_T2
#print axioms QEG.Unification.QAdmissible.int_T3
#print axioms QEG.Unification.QAdmissible.int_Jφ
#print axioms QEG.Unification.QAdmissible.int_φφ
#print axioms QEG.Unification.QAdmissible.int_qLin
#print axioms QEG.Unification.QAdmissible.int_qQuad
#print axioms QEG.Unification.QAdmissible.qDeltaS_eq
#print axioms QEG.Unification.QAdmissible.deriv_qDeltaS
#print axioms QEG.Unification.QAdmissible.ibp1
#print axioms QEG.Unification.QAdmissible.ibp2
#print axioms QEG.Unification.quadratic_first_variation
#print axioms QEG.Unification.continuous_qEL
#print axioms QEG.Unification.quadratic_field_iff
-- FPIdentity
#print axioms QEG.Unification.FP.Bfp_add_left
#print axioms QEG.Unification.FP.symA_smul
#print axioms QEG.Unification.FP.Bfp_smul_left
#print axioms QEG.Unification.FP.Bfp_add_right
#print axioms QEG.Unification.FP.Bfp_smul_right
#print axioms QEG.Unification.FP.arr_decomp
#print axioms QEG.Unification.FP.Bfp_basis_left
#print axioms QEG.Unification.FP.Bfp_basis_right
#print axioms QEG.Unification.FP.fp_einstein_identity
-- LinearizedEinstein
#print axioms QEG.Unification.fp_density
#print axioms QEG.Unification.Ds_D2
#print axioms QEG.Unification.pair_sum
#print axioms QEG.Unification.fp_qEL
#print axioms QEG.Unification.linearized_einstein_iff
-- PhaseStressField
#print axioms QEG.Unification.continuous_ffG
#print axioms QEG.Unification.continuousAt_inv_of_unit
#print axioms QEG.Unification.continuous_Lph'
#print axioms QEG.Unification.continuous_Dph'
#print axioms QEG.Unification.phase_field_variation
-- Reviewed points of the unification
#print axioms QEG.Unification.rot_quarter
#print axioms QEG.Unification.cross_invariant_zero
#print axioms QEG.Unification.bilin_expand
#print axioms QEG.Unification.block_invariant_scalar
#print axioms QEG.Unification.invariant_two_parameters
#print axioms QEG.Unification.one_relative_parameter
#print axioms QEG.Unification.double_divergence_antisymm
#print axioms QEG.Unification.current_density_conserved
#print axioms QEG.Unification.vdens_expand
#print axioms QEG.Unification.contDiff_flux1
#print axioms QEG.Unification.contDiff_flux2
#print axioms QEG.Unification.VAdmissible.diff_u
#print axioms QEG.Unification.VAdmissible.diff_φ
#print axioms QEG.Unification.VAdmissible.cont_dφ
#print axioms QEG.Unification.VAdmissible.int_Pφ
#print axioms QEG.Unification.VAdmissible.ibp
#print axioms QEG.Unification.VAdmissible.int_dPφ
#print axioms QEG.Unification.VAdmissible.int_Jφ
#print axioms QEG.Unification.VAdmissible.int_vLin
#print axioms QEG.Unification.VAdmissible.int_vQuad
#print axioms QEG.Unification.VAdmissible.deriv_vDeltaS
#print axioms QEG.Unification.integral_sum2
#print axioms QEG.Unification.var_first_variation
#print axioms QEG.Unification.continuous_vEL
#print axioms QEG.Unification.var_field_iff
#print axioms QEG.Unification.curved_density_eq
#print axioms QEG.Unification.flux1_curved
#print axioms QEG.Unification.flux2_curved
#print axioms QEG.Unification.dd_neg'
#print axioms QEG.Unification.vEL_curved
#print axioms QEG.Unification.contDiff_curvedC
#print axioms QEG.Unification.curved_maxwell_iff
#print axioms QEG.Unification.fdens_antisymm
#print axioms QEG.Unification.contDiff_fdens
#print axioms QEG.Unification.curved_maxwell_current
#print axioms QEG.Unification.detA_eq
#print axioms QEG.Unification.contDiff_detA
#print axioms QEG.Unification.differentiable_detA
#print axioms QEG.Unification.fderiv_detA
#print axioms QEG.Unification.christoffel_symm
#print axioms QEG.Unification.christoffel_contract
#print axioms QEG.Unification.christoffel_antisymm_zero
#print axioms QEG.Unification.fderiv_arr
#print axioms QEG.Unification.LorentzField.differentiable
#print axioms QEG.Unification.LorentzField.isUnit
#print axioms QEG.Unification.LorentzField.inv_symm
#print axioms QEG.Unification.LorentzField.dd_det
#print axioms QEG.Unification.LorentzField.dd_sqrtDet
#print axioms QEG.Unification.LorentzField.covariant_divergence_antisymm
#print axioms QEG.Unification.LorentzField.invMet_eq
#print axioms QEG.Unification.LorentzField.differentiable_invMet
#print axioms QEG.Unification.LorentzField.inv_mul
#print axioms QEG.Unification.LorentzField.mul_inv
#print axioms QEG.Unification.LorentzField.dd_invMet
#print axioms QEG.Unification.P_eq_T
#print axioms QEG.Unification.stress_metric_part
#print axioms QEG.Unification.dd_sum
#print axioms QEG.Unification.bianchi
#print axioms QEG.Unification.dd_curv_antisymm
#print axioms QEG.Unification.diff_curv
#print axioms QEG.Unification.diff_sqrtDet
#print axioms QEG.Unification.diff_fd
#print axioms QEG.Unification.diff_Qd
#print axioms QEG.Unification.dd_fd
#print axioms QEG.Unification.stress_divergence
#print axioms QEG.Unification.stress_conserved
#print axioms QEG.Unification.GB.gauss_bonnet_symbol
#print axioms QEG.Unification.GB.test1
#print axioms QEG.Unification.GB.test2
#print axioms QEG.Unification.GB.quartic_symbol_zero_iff
#print axioms QEG.Unification.GB.riem_smul
#print axioms QEG.Unification.GB.ric_smul
#print axioms QEG.Unification.GB.quartic_smul
#print axioms QEG.Unification.GB.curvature_squared_excluded
#print axioms QEG.Unification.Lorentz.conj_indep
#print axioms QEG.Unification.Lorentz.char_trivial_family
#print axioms QEG.Unification.Lorentz.P_sq
#print axioms QEG.Unification.Lorentz.rot_family_char
#print axioms QEG.Unification.Lorentz.boost_family_char
#print axioms QEG.Unification.Lorentz.trig_half
#print axioms QEG.Unification.Lorentz.hyp_half
#print axioms QEG.Unification.Lorentz.rot12M_inv
#print axioms QEG.Unification.Lorentz.rot12M_inv'
#print axioms QEG.Unification.Lorentz.rot12M_sq
#print axioms QEG.Unification.Lorentz.rot12M_conj
#print axioms QEG.Unification.Lorentz.rot23M_inv
#print axioms QEG.Unification.Lorentz.rot23M_inv'
#print axioms QEG.Unification.Lorentz.rot23M_sq
#print axioms QEG.Unification.Lorentz.rot23M_conj
#print axioms QEG.Unification.Lorentz.rot13M_inv
#print axioms QEG.Unification.Lorentz.rot13M_inv'
#print axioms QEG.Unification.Lorentz.rot13M_sq
#print axioms QEG.Unification.Lorentz.rot13M_conj
#print axioms QEG.Unification.Lorentz.boost1M_inv
#print axioms QEG.Unification.Lorentz.boost1M_inv'
#print axioms QEG.Unification.Lorentz.boost1M_sq
#print axioms QEG.Unification.Lorentz.boost1M_conj
#print axioms QEG.Unification.Lorentz.boost2M_inv
#print axioms QEG.Unification.Lorentz.boost2M_inv'
#print axioms QEG.Unification.Lorentz.boost2M_sq
#print axioms QEG.Unification.Lorentz.boost2M_conj
#print axioms QEG.Unification.Lorentz.boost3M_inv
#print axioms QEG.Unification.Lorentz.boost3M_inv'
#print axioms QEG.Unification.Lorentz.boost3M_sq
#print axioms QEG.Unification.Lorentz.boost3M_conj
#print axioms QEG.Unification.Lorentz.P12_sq
#print axioms QEG.Unification.Lorentz.P23_sq
#print axioms QEG.Unification.Lorentz.lorentz_char_trivial
#print axioms QEG.unification_master
#print axioms QEG.Unification.Lorentz.mem_rot12
#print axioms QEG.Unification.Lorentz.mem_rot23
#print axioms QEG.Unification.Lorentz.mem_rot13
#print axioms QEG.Unification.Lorentz.mem_boost1
#print axioms QEG.Unification.Lorentz.mem_boost2
#print axioms QEG.Unification.Lorentz.mem_boost3
#print axioms QEG.Unification.Lorentz.P12_eq
#print axioms QEG.Unification.Lorentz.P23_eq
#print axioms QEG.Unification.Lorentz.lorentz_char_trivial_subgroup
-- Quantum gravity from one carrier
#print axioms QEG.Gravity.norm_adH_le
#print axioms QEG.Gravity.norm_ad_iter_le
#print axioms QEG.Gravity.ad_iter_mem
#print axioms QEG.Gravity.ad_iter_comm
#print axioms QEG.Gravity.tail_le
#print axioms QEG.Gravity.causal_locality
#print axioms QEG.Gravity.causal_locality_limit
#print axioms QEG.Gravity.resolvent_series
#print axioms QEG.Gravity.resolvent_bound
#print axioms QEG.Gravity.generated_term_bound
#print axioms QEG.Gravity.contraction_factor_lt_one
#print axioms QEG.Gravity.irrelevant_determined
#print axioms QEG.Gravity.pp_q
#print axioms QEG.Gravity.qq_p
#print axioms QEG.Gravity.heis_q
#print axioms QEG.Gravity.heis_p
#print axioms QEG.Gravity.expectation_classical
#print axioms QEG.Gravity.blocking_det
#print axioms QEG.Gravity.blocking_pole_iff
#print axioms QEG.Gravity.blocking_kernel
#print axioms QEG.Gravity.restrict_W
#print axioms QEG.Gravity.restrict_hbar_ne_zero
#print axioms QEG.Gravity.sector_hbar_eq
#print axioms QEG.Gravity.qg_length_sq
#print axioms QEG.Gravity.qg_length_unit_invariant
#print axioms QEG.Gravity.finite_evolution_group
#print axioms QEG.Gravity.finite_evolution_unitary
#print axioms QEG.Gravity.swap_pairs
#print axioms QEG.Gravity.symplectic_divergence
#print axioms QEG.Gravity.symplectic_conserved
#print axioms QEG.Gravity.cfp_symm
#print axioms QEG.Gravity.fp_symplectic_conserved
#print axioms QEG.Gravity.real_symmetric_hermitian
#print axioms QEG.Gravity.real_evolution_unitary
#print axioms QEG.Gravity.weyl_transport_W
#print axioms QEG.Gravity.local_of_sum
#print axioms QEG.Gravity.mass_growth
#print axioms QEG.Gravity.schur_quarter
#print axioms QEG.Gravity.mass_growth_small_cell
#print axioms QEG.Gravity.quartic_drift
#print axioms QEG.Gravity.drift_in_range
#print axioms QEG.Gravity.mixing_below_half
#print axioms QEG.Gravity.irrelevant_iterate
#print axioms QEG.Gravity.geom_quarter_le
#print axioms QEG.Gravity.irrelevant_floor
#print axioms QEG.Gravity.octahedron_spectrum
#print axioms QEG.Gravity.octahedron_basis
#print axioms QEG.Gravity.harmonic_frequencies
#print axioms QEG.Gravity.quarter_contraction
#print axioms QEG.Gravity.small_cell_margin
#print axioms QEG.Gravity.scale_range_margin
-- Quantum gravity, version 1.6
#print axioms QEG.Gravity.Consequences.rx_mem
#print axioms QEG.Gravity.Consequences.ry_mem
#print axioms QEG.Gravity.Consequences.rc_mem
#print axioms QEG.Gravity.Consequences.rotation_invariant_scalar
#print axioms QEG.Gravity.Consequences.vacuum_channel
#print axioms QEG.Gravity.Consequences.fp_symbol_tt
#print axioms QEG.Gravity.Consequences.tensor_pole_null
#print axioms QEG.Gravity.Consequences.tensor_speed
#print axioms QEG.Gravity.Consequences.restrict_bilinear
#print axioms QEG.Gravity.Consequences.stiffness_of_newton
#print axioms QEG.Gravity.Consequences.qgArea_eq
#print axioms QEG.Gravity.Consequences.qgArea_unit_invariant
#print axioms QEG.Gravity.Consequences.schur_suppression
#print axioms QEG.Gravity.Consequences.gap_suppression
#print axioms QEG.Gravity.Shell.wt_pos
#print axioms QEG.Gravity.Shell.card_nonzero
#print axioms QEG.Gravity.Shell.freq_ge
#print axioms QEG.Gravity.Shell.term_le
#print axioms QEG.Gravity.Shell.shell_trace_decay
#print axioms QEG.Gravity.Shell.shell_le_majorant
#print axioms QEG.Gravity.Shell.weights
#print axioms QEG.Gravity.Shell.shell_massless
#print axioms QEG.Gravity.Shell.engineering_factor
#print axioms QEG.Gravity.Shell.source_ratio
#print axioms QEG.Gravity.QuarticBeta.chart_values
#print axioms QEG.Gravity.QuarticBeta.beta_trace
#print axioms QEG.Gravity.QuarticBeta.beta_mixed
#print axioms QEG.Gravity.QuarticBeta.beta_shear
#print axioms QEG.Gravity.QuarticBeta.beta_signs
#print axioms QEG.Gravity.QuarticBeta.beta_relative
#print axioms QEG.Gravity.QuarticBeta.quartic_window
#print axioms QEG.Gravity.QuarticBeta.drift_constant
#print axioms QEG.Gravity.CanonicalStep.canonical_scaling
#print axioms QEG.Gravity.CanonicalStep.block_factors
#print axioms QEG.Gravity.CanonicalStep.canonical_commutator
#print axioms QEG.Gravity.CanonicalStep.fastVar_pos
#print axioms QEG.Gravity.CanonicalStep.tadpole_nonneg
#print axioms QEG.Gravity.CanonicalStep.trace_mass_step
#print axioms QEG.Gravity.CanonicalStep.trace_mass_relation
#print axioms QEG.Gravity.Master.master_flow
#print axioms QEG.Gravity.Master.master_carrier_point
#print axioms QEG.Gravity.Master.mass_growth_upto
#print axioms QEG.Gravity.Master.irrelevant_floor_upto
#print axioms QEG.Gravity.Master.master_flow_v2
#print axioms QEG.Gravity.Master.master_kinematic
#print axioms QEG.Gravity.Sandwich.transpose_of_posDef
#print axioms QEG.Gravity.Sandwich.quad_nonneg
#print axioms QEG.Gravity.Sandwich.pair_symm
#print axioms QEG.Gravity.Sandwich.variational
#print axioms QEG.Gravity.Sandwich.inv_quadratic_antitone
#print axioms QEG.Gravity.Sandwich.schur_sandwich
#print axioms QEG.Gravity.Sandwich.shifted_ge
#print axioms QEG.Gravity.Irrelevant.irrelevant_lipschitz
#print axioms QEG.Gravity.Irrelevant.irrelevant_contracting
#print axioms QEG.Gravity.Irrelevant.engineering_diag
#print axioms QEG.Gravity.Mixing.U2_window
#print axioms QEG.Gravity.Mixing.BN_window
#print axioms QEG.Gravity.Master.schur_quarter_zeta
#print axioms QEG.Gravity.Master.mass_growth_upto_zeta
#print axioms QEG.Gravity.Master.BN_window_zeta
#print axioms QEG.Gravity.Master.master_flow_v3
#print axioms QEG.Gravity.Remainder.feshbach_remainder
#print axioms QEG.Gravity.Remainder.pow_le_of_mul_small
#print axioms QEG.Gravity.Remainder.carrier_window
#print axioms QEG.Gravity.Remainder.carrier_remainder
#print axioms QEG.Gravity.Remainder.carrier_flow_hypotheses
#print axioms QEG.Gravity.CarrierInputs.nu_range
#print axioms QEG.Gravity.CarrierInputs.gamma_range
#print axioms QEG.Gravity.CarrierInputs.U_range
#print axioms QEG.Gravity.CarrierInputs.mu_range
#print axioms QEG.Gravity.CarrierInputs.fast_moments
#print axioms QEG.Gravity.CarrierInputs.prefactor_range
#print axioms QEG.Gravity.CarrierInputs.B0_range
#print axioms QEG.Gravity.CarrierInputs.carrier_from_inputs
