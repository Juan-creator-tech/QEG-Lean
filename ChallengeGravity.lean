module

public import Mathlib

@[expose] public section

/-!
# Advertised statements: quantum gravity from one carrier

1. `symplectic_divergence`, `symplectic_conserved`: for a quadratic action with symmetric
   coefficients the symplectic current satisfies `∂_ρ ω^ρ(u, v) = u·E(v) - v·E(u)` and is
   conserved on solutions (one phase space for the graviton and the metric);
2. `qg_length_sq`, `qg_length_unit_invariant`: the quantum-gravitational length
   `√(ħG/c³)` is the invariant ratio of the action element to the tensor stiffness;
3. `heis_q`, `heis_p`, `expectation_classical`: each tensor mode obeys the classical
   equations exactly, in every state;
4. `finite_evolution_group`, `finite_evolution_unitary`: the finite-resolution evolution is
   a unitary one-parameter group;
5. `blocking_pole_iff`, `blocking_kernel`: blocking the gapped fast modes keeps the pole and
   the solutions;
6. `generated_term_bound`, `contraction_factor_lt_one`, `irrelevant_determined`: generated
   terms are geometrically suppressed, and two presentations iterated by a contracting block map
   approach each other geometrically (for an autonomous map, its unique fixed point);
7. `causal_locality`, `causal_locality_limit`, `local_of_sum`: causal locality of the
   finite-resolution dynamics on each finite complex (commutators of observables at graph
   distance `d` appear only at order `t^d`), with its locality hypothesis derived from the
   form of the Hamiltonian;
8. `mass_growth_small_cell`, `quartic_drift`, `irrelevant_floor`: the uniform iteration of
   the block map under the small-cell condition;
9. `octahedron_spectrum`, `octahedron_basis`, `small_cell_margin`, `scale_range_margin`: the
   exact harmonic spectrum of the compact block of the cube, the small-cell condition at
   the carrier point, and the scale range;
10. `rotation_invariant_scalar`, `vacuum_channel`, `fp_symbol_tt`, `tensor_pole_null`,
   `tensor_speed`, `restrict_bilinear`, `qgArea_eq`, `qgArea_unit_invariant`,
   `schur_suppression`, `gap_suppression`: the trace channel and the cosmological term, the tensor
   speed, the restriction of the symplectic form, the quantum-gravitational area read from the
   stiffness, and the gap suppression of generated terms;
11. `shell_*`, `source_ratio`, `engineering_factor`, `beta_*`, `quartic_window`,
   `drift_constant`, `canonical_scaling`, `tadpole_nonneg`, `trace_mass_step`,
   `inv_quadratic_antitone`, `schur_sandwich`, `shifted_ge`, `irrelevant_lipschitz`,
   `irrelevant_contracting`, `BN_window`: the one-step data of the block map of the
   fixed-connectivity carrier, derived;
12. `feshbach_remainder`, `pow_le_of_mul_small`, `carrier_window`, `carrier_remainder`,
   `carrier_flow_hypotheses`: the higher-order remainder and the window at the carrier point;
13. `nu_range`, `gamma_range`, `U_range`, `mu_range`, `fast_moments`, `prefactor_range`,
   `B0_range`, `carrier_from_inputs`: the initial data of the carrier point derived from `ν`,
   `λ_QEG` and `a₀`;
14. `orbit_closed_form`, `bounded_orbit_unique`, `bounded_orbit_formula`, `shear_window`,
   `shear_window_carrier`, `trace_limit`, `trace_cell_unique`: the pole conditions of the cell;
15. `self_consistent_orbit`, `self_consistent_carrier`: the self-consistent pole orbit;
16. `lambda_identity`, `phi_range`, `spack_range`, `lambda_range`, `carrier_from_alpha`: the
   local quartic coupling in closed form and the carrier point from `α`;
17. `simplex_entries`, `shell_equiangular`, `gram4_det`, `det_equal4`, `contour_separations`,
   `contour_ratio`, `haar_density`, `packing_depth`, `caliper_of_squares`, `cube_character`,
   `cube_remainder`, `lambda_range_robust`: the packing depth `log(1+√5)` from the least exact
   cubature of the carrier Hessian, the returned cube character and the robust quartic window;
18. `master_flow_v2`, `master_flow_v3`, `master_kinematic`, `master_carrier_point`: the master
   theorems;
19. `shell_weights_uniform`, `weighted_sum_uniform`, `shell_card_generated`,
   `shell_equiangular_generated`, `odd_moment_vanishes`, `norm_B_pos`, `source_unit`,
   `readout_scale_free`, `cayley_from_storage`, `primitive_return_from_storage`: the selection
   principles of the carrier derived from the principle of generation and the Riesz storage
   law;
20. `psd_cauchy_schwarz`, `inverse_symm`, `inverse_nonneg`, `resolvent_identity`,
   `resolvent_two_step`, `schur_quotient_le`, `third_order_remainder`, `resolvent_norm`,
   `third_order_bound`, `diag_support`, `shift_support`, `schur_test`, `third_order_carrier`: the
   third-order Feshbach remainder on the whole fast space from the positivity of the quartic;
21. `ultralocal_storage`, `storage_refinement`, `storage_profile`, `uniform_profile_unique`: the
   square-integrable domain of the order-zero storage from the principle of generation;
22. `endpoint_form`, `flips_reach`, `closed_flips_univ`, `walsh_factor`, `chi_sum`,
   `walsh_orthogonal`, `atlas_generator`: the tensor-product atlas of the primitive incidences and
   its generator from the endpoint data and the principle of generation;
23. `resolvent_difference`, `schur_source_lipschitz`, `step_lipschitz`, `trajectory_contraction`,
   `trajectory_comparison`, `source_lipschitz_carrier`, `fourth_order_remainder`,
   `fourth_order_carrier`: the contraction of the irrelevant flow from the Lipschitz bound of the
   Schur source, and the fourth-order Feshbach remainder;
24. `additive_diagonal`, `ultralocal_additive`, `endpoint_shift`, `endpoint_from_shift`,
   `flips_free`, `antipodal_weight`: locality and origin-freedom in the selection chain;
25. `coeff_bound`, `positive_flow_eta`, `carrier_flow_positive`, `positive_moment_carrier`,
   `positive_alpha_carrier`: the flow window and the fine-structure return from the complete
   fourth-order remainder;
26. `pow_le_linear`, `window_quadratic`: quadratic suppression of the microscopic presentation on
   the window of 143 block steps;
27. `second_order_*`, `carrier_flow_second`, `extraction_*`, `octahedral_inversion`,
   `inversion_involution`, `inverse_commute`, `schur_commute`, `mismatch_carrier`,
   `geometric_half`, `trajectory_step`: the signed remainder after second order, the extraction of the covariant
   coefficients, the spatial inversion and the canonical trajectory;
28. `geometric_quarter`, `direct_comparison`, `direct_carrier`, `canonical_size`,
   `canonical_carrier`, `block_commute`: direct stability
   of the canonical trajectory and the preservation of the inversion by the block projector.

Each statement is proved in `SolutionGravity.lean` from the full development, with no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace QEG.PaperII

/-- Partial derivative along the coordinate `μ`. -/
noncomputable def dd (F : (Fin 4 → ℝ) → ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single μ 1)

end QEG.PaperII

namespace QEG.Gravity

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

variable {ι : Type*} [Fintype ι]

/-- The Euler–Lagrange operator of the quadratic action. -/
noncomputable def EL (C : ι → Fin 4 → ι → Fin 4 → ℝ) (w : ι → X → ℝ) (a : ι) (x : X) : ℝ :=
  ∑ ρ, ∑ b, ∑ σ, C a ρ b σ * dd (fun y => dd (w b) σ y) ρ x

/-- The symplectic current of two field configurations. -/
noncomputable def omega (C : ι → Fin 4 → ι → Fin 4 → ℝ) (u v : ι → X → ℝ) (ρ : Fin 4)
    (x : X) : ℝ :=
  ∑ a, ∑ b, ∑ σ, C a ρ b σ * (u a x * dd (v b) σ x - v a x * dd (u b) σ x)

theorem symplectic_divergence (C : ι → Fin 4 → ι → Fin 4 → ℝ)
    (hC : ∀ a ρ b σ, C a ρ b σ = C b σ a ρ) {u v : ι → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hv : ∀ a, ContDiff ℝ 2 (v a)) (x : X) :
    ∑ ρ, dd (omega C u v ρ) ρ x = ∑ a, (u a x * EL C v a x - v a x * EL C u a x) := by
  sorry

/-- **Conservation of the symplectic current on solutions.** -/
theorem symplectic_conserved (C : ι → Fin 4 → ι → Fin 4 → ℝ)
    (hC : ∀ a ρ b σ, C a ρ b σ = C b σ a ρ) {u v : ι → X → ℝ}
    (hu : ∀ a, ContDiff ℝ 2 (u a)) (hv : ∀ a, ContDiff ℝ 2 (v a))
    (hEu : ∀ a x, EL C u a x = 0) (hEv : ∀ a x, EL C v a x = 0) (x : X) :
    ∑ ρ, dd (omega C u v ρ) ρ x = 0 := by
  sorry

end QEG.Gravity

namespace QEG.Gravity

open Matrix

/-! ## One action unit for the tensor block -/

/-! ## The invariant quantum-gravitational length -/

/-- The tensor stiffness of the carrier, `ζ = c³/(16π G)`. -/
noncomputable def stiffness (G c : ℝ) : ℝ := c ^ 3 / (16 * Real.pi * G)

/-- The quantum-gravitational composition length `√(ħ G / c³)`. -/
noncomputable def qgLength (ħ G c : ℝ) : ℝ := Real.sqrt (ħ * G / c ^ 3)

/-- `ℓ² = ħ / (16π ζ)`. -/
theorem qg_length_sq (ħ G c : ℝ) (hħ : 0 < ħ) (hG : 0 < G) (hc : 0 < c) :
    qgLength ħ G c ^ 2 = ħ / (16 * Real.pi * stiffness G c) := by
  sorry

/-- **Invariance under a change of action unit.** Rescaling the action line by `s > 0`
rescales both the action element and the stiffness; the ratio, hence the length, is
unchanged. -/
theorem qg_length_unit_invariant (ħ ζ s : ℝ) (hs : 0 < s) :
    Real.sqrt ((s * ħ) / (16 * Real.pi * (s * ζ))) =
      Real.sqrt (ħ / (16 * Real.pi * ζ)) := by
  sorry

/-! ## Unitary finite-resolution dynamics -/

section Finite

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The evolution generated by a finite-resolution Hamiltonian. -/
noncomputable def evol (H : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H)

/-- **Group law.** `U(s + t) = U(s) U(t)`. -/
theorem finite_evolution_group (H : Matrix n n ℂ) (s t : ℝ) :
    evol H (s + t) = evol H s * evol H t := by
  sorry

/-- **Unitarity.** For a Hermitian `H`, `U(t)ᴴ U(t) = 1` and `U(t) U(t)ᴴ = 1`. -/
theorem finite_evolution_unitary (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (evol H t)ᴴ * evol H t = 1 ∧ evol H t * (evol H t)ᴴ = 1 := by
  sorry

end Finite

end QEG.Gravity

namespace QEG.Gravity

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The Hamiltonian of one mode. -/
noncomputable def modeH (ω : ℝ) (q p : R) : R :=
  (1 / 2 : ℂ) • (p * p + ((ω ^ 2 : ℝ) : ℂ) • (q * q))

/-- The Heisenberg derivative. -/
noncomputable def heisD (ħ ω : ℝ) (q p X : R) : R :=
  (Complex.I / (ħ : ℂ)) • (modeH ω q p * X - X * modeH ω q p)

theorem heis_q (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) :
    heisD ħ ω q p q = p := by
  sorry

theorem heis_p (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) :
    heisD ħ ω q p p = -(((ω ^ 2 : ℝ) : ℂ) • q) := by
  sorry

/-- **Expectation values follow the classical equations** in every state. -/
theorem expectation_classical (ħ ω : ℝ) (hħ : ħ ≠ 0) {q p : R}
    (hcomm : q * p - p * q = (Complex.I * (ħ : ℂ)) • 1) (φ : R →ₗ[ℂ] ℂ) :
    φ (heisD ħ ω q p q) = φ p ∧ φ (heisD ħ ω q p p) = -((ω ^ 2 : ℝ) : ℂ) * φ q := by
  sorry

end QEG.Gravity

namespace QEG.Gravity

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The blocked (Schur-complement) operator on the slow modes. -/
noncomputable def blocked (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) : Matrix m m ℝ := A - B * D⁻¹ * C

/-- **Blocking keeps the pole.** -/
theorem blocking_pole_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) :
    (fromBlocks A B C D).det = 0 ↔ (blocked A B C D).det = 0 := by
  sorry

omit [DecidableEq m] in
/-- **The blocked solutions are the full solutions.** -/
theorem blocking_kernel (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) (s : m → ℝ) (f : n → ℝ) :
    (A *ᵥ s + B *ᵥ f = 0 ∧ C *ᵥ s + D *ᵥ f = 0) ↔
      (f = -(D⁻¹ *ᵥ (C *ᵥ s)) ∧ blocked A B C D *ᵥ s = 0) := by
  sorry

end QEG.Gravity

namespace QEG.Gravity

open Filter Topology

/-! ## Neumann series of the fast resolvent -/

section Resolvent

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

end Resolvent

/-- **Quasilocality of generated terms.** -/
theorem generated_term_bound {A : Type*} [NormedRing A] (R₀ x : A) (η : ℝ)
    (hx : ‖x‖ ≤ η) (r : ℕ) (hr : 0 < r) :
    ‖R₀ * x ^ r‖ ≤ ‖R₀‖ * η ^ r := by
  sorry

/-! ## The contraction factor -/

theorem contraction_factor_lt_one (b η : ℝ) (hb : 1 < b) (hη : η < 1 / 2) :
    max (b⁻¹ ^ 2) (η / (1 - η)) < 1 := by
  sorry

/-! ## Determination of the irrelevant couplings -/

section Determination

variable {α : Type*} [MetricSpace α] [Nonempty α] [CompleteSpace α] {ρ : NNReal} {T : α → α}

/-- **Contraction of the block map.** For a block map contracting with factor `ρ`, two
presentations approach each other as `ρ^n` (third clause); for an autonomous map the iterates
converge to its unique fixed point (first, second and fourth clauses). The step-dependent
recursion of the paper is controlled by `direct_comparison` and `carrier_stability`. -/
theorem irrelevant_determined (hT : ContractingWith ρ T) :
    (∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 (ContractingWith.fixedPoint T hT))) ∧
    (∀ y, Function.IsFixedPt T y → y = ContractingWith.fixedPoint T hT) ∧
    (∀ x y n, dist (T^[n] x) (T^[n] y) ≤ (ρ : ℝ) ^ n * dist x y) ∧
    (∀ x n, dist (T^[n] x) (ContractingWith.fixedPoint T hT) ≤
      dist x (T x) * (ρ : ℝ) ^ n / (1 - ρ)) := by
  sorry

end Determination

end QEG.Gravity

namespace QEG.Gravity

open Finset

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable {V : Type*}

/-- The commutator with the Hamiltonian. -/
def adH (H x : A) : A := H * x - x * H

/-- The support structure of a local finite-resolution carrier. -/
structure LocalStructure (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (V : Type*) where
  L : Set V → Submodule ℂ A
  N : Set V → Set V
  comm : ∀ S S' x y, Disjoint S S' → x ∈ L S → y ∈ L S' → x * y = y * x

variable (ls : LocalStructure A V) (H : A)

/-- The truncated Heisenberg evolution. -/
noncomputable def evolN (t : ℝ) (Nn : ℕ) (x : A) : A :=
  ∑ n ∈ range Nn, ((Complex.I * (t : ℂ)) ^ n / (n.factorial : ℂ)) • (adH H)^[n] x

/-- **Causal locality on a finite complex.** -/
theorem causal_locality (hloc : ∀ S x, x ∈ ls.L S → adH H x ∈ ls.L (ls.N S))
    (S S' : Set V) (x y : A) (hx : x ∈ ls.L S) (hy : y ∈ ls.L S') (d : ℕ)
    (hdis : ∀ n < d, Disjoint (ls.N^[n] S) S') (t : ℝ) (Nn : ℕ) :
    ‖evolN H t Nn x * y - y * evolN H t Nn x‖ ≤
      2 * ‖x‖ * ‖y‖ * ((2 * |t| * ‖H‖) ^ d / d.factorial * Real.exp (2 * |t| * ‖H‖)) := by
  sorry

/-- **The bound passes to the full evolution**: it holds for any limit of the truncations. -/
theorem causal_locality_limit (hloc : ∀ S x, x ∈ ls.L S → adH H x ∈ ls.L (ls.N S))
    (S S' : Set V) (x y : A) (hx : x ∈ ls.L S) (hy : y ∈ ls.L S') (d : ℕ)
    (hdis : ∀ n < d, Disjoint (ls.N^[n] S) S') (t : ℝ) (τ : A)
    (hτ : Filter.Tendsto (fun Nn => evolN H t Nn x) Filter.atTop (nhds τ)) :
    ‖τ * y - y * τ‖ ≤
      2 * ‖x‖ * ‖y‖ * ((2 * |t| * ‖H‖) ^ d / d.factorial * Real.exp (2 * |t| * ‖H‖)) := by
  sorry

end QEG.Gravity

namespace QEG.Gravity

open Finset

/-- **Trace-mass growth under the small-cell condition.** -/
theorem mass_growth_small_cell (μ c B : ℕ → ℝ) (K B₀ : ℝ) (hK : 0 ≤ K)
    (h5 : 5 * B₀ < 1) (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    (hB0 : B 0 = B₀) (hB : ∀ n, B n ≤ 2 * B₀)
    (hB2 : ∀ n, B n ^ 2 ≤ 2 * B₀ ^ 2)
    (hstep : ∀ n, 4 * (μ n - c n) ≤ μ (n + 1)) (hc : ∀ n, c n ≤ K * B n ^ 2 / (1 - B n)) :
    ∀ n, 3 ^ n * μ 0 ≤ μ n := by
  sorry

theorem quartic_drift (U : ℕ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1) (hU0 : 0 < U 0)
    (hlow : ∀ n, U n * (1 - δ) ≤ U (n + 1)) (hup : ∀ n, U (n + 1) ≤ U n) (n : ℕ)
    (hn : n * δ ≤ 1 / 2) : U 0 / 2 ≤ U n ∧ U n ≤ U 0 := by
  sorry

/-- **The irrelevant floor.** -/
theorem irrelevant_floor (r B : ℕ → ℝ) (C B₀ : ℝ) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    (h5 : 5 * B₀ < 1) (hBnn : ∀ n, 0 ≤ B n) (hB : ∀ n, B n ≤ 2 * B₀)
    (hstep : ∀ n, r (n + 1) ≤ r n / 4 + C * (B n ^ 2 / (1 - B n))) (n : ℕ) :
    r n ≤ r 0 / 4 ^ n + 80 / 9 * C * B₀ ^ 2 := by
  sorry

end QEG.Gravity

namespace QEG.Gravity

open Matrix

/-- Faces of the cube, opposite pairs `(0,1)`, `(2,3)`, `(4,5)`. -/
def opposite (i j : Fin 6) : Prop := i ≠ j ∧ i.val / 2 = j.val / 2

instance (i j : Fin 6) : Decidable (opposite i j) := by unfold opposite; infer_instance

/-- The Gram matrix of the oriented face boundaries (Laplacian of the octahedron). -/
def faceGram : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  if i = j then 4 else if opposite i j then 0 else -1

def vConst : Fin 6 → ℚ := fun _ => 1
def vA1 : Fin 6 → ℚ := ![1, -1, 0, 0, 0, 0]
def vA2 : Fin 6 → ℚ := ![0, 0, 1, -1, 0, 0]
def vA3 : Fin 6 → ℚ := ![0, 0, 0, 0, 1, -1]
def vS1 : Fin 6 → ℚ := ![1, 1, -1, -1, 0, 0]
def vS2 : Fin 6 → ℚ := ![1, 1, 0, 0, -1, -1]


theorem octahedron_spectrum :
    faceGram *ᵥ vConst = 0 ∧
    faceGram *ᵥ vA1 = (4 : ℚ) • vA1 ∧ faceGram *ᵥ vA2 = (4 : ℚ) • vA2 ∧
    faceGram *ᵥ vA3 = (4 : ℚ) • vA3 ∧
    faceGram *ᵥ vS1 = (6 : ℚ) • vS1 ∧ faceGram *ᵥ vS2 = (6 : ℚ) • vS2 := by
  sorry

/-- The six eigenvectors form a basis: their matrix has nonzero determinant. -/
theorem octahedron_basis :
    (Matrix.of ![vConst, vA1, vA2, vA3, vS1, vS2]).det ≠ 0 := by
  sorry

/-- **The small-cell parameter is below one at the carrier point.** -/
theorem small_cell_margin (B μ U K : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 7e-46) (hμ : 6.5e-52 ≤ μ)
    (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    5 * B < 1 ∧ K * 9 * U * (7 / 512) / 27 < 1 ∧ 4 * K * B ^ 2 / ((1 - B) * μ) < 1 := by
  sorry

/-- **The scale range contains every physical length.** -/
theorem scale_range_margin (U : ℝ) (hU0 : 0 < U) (hU : U ≤ 5e-95) :
    143 ≤ ⌊1 / (108 * 9 ^ 2 * U * (7 / 512))⌋₊ := by
  sorry

end QEG.Gravity

namespace QEG.Gravity

section Locality

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {V : Type*}

/-- **The locality hypothesis is derived.** -/
theorem local_of_sum (ls : LocalStructure A V) {E : Type*} (cells : Finset E)
    (sup : E → Set V) (h : E → A) (hh : ∀ e, h e ∈ ls.L (sup e))
    (mono : ∀ S T, S ⊆ T → ls.L S ≤ ls.L T)
    (mulc : ∀ S T x y, x ∈ ls.L S → y ∈ ls.L T → x * y ∈ ls.L (S ∪ T))
    (hN : ∀ S e, e ∈ cells → ¬ Disjoint (sup e) S → sup e ∪ S ⊆ ls.N S)
    (S : Set V) (x : A) (hx : x ∈ ls.L S) :
    adH (∑ e ∈ cells, h e) x ∈ ls.L (ls.N S) := by
  sorry

end Locality

end QEG.Gravity

/-! ## Version 1.6: consequences, the Paper V chain of the block flow, and the master theorem -/



namespace QEG.Gravity.Consequences

open Matrix

/-! ## The trace channel -/

/-- Rotation by `π` about the first axis. -/
def rx : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
/-- Rotation by `π` about the second axis. -/
def ry : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
/-- The cyclic rotation `e₁ → e₂ → e₃ → e₁`. -/
def rc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- **Only the trace channel is rotation invariant.** A rank-two tensor invariant under every
rotation is a multiple of the identity. -/
theorem rotation_invariant_scalar (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R * M * Rᵀ = M) :
    M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  sorry

/-! ## The vacuum channel -/

/-- **The cosmological coefficient is the vacuum channel.** The primitive closure has volume
coefficient `-2ζΛ`; the vacuum channel of density `ρ` contributes `-ρ/c` per unit of
`c dt d³x`. Equality of the two volume terms is equivalent to `Λ = 8πGρ/c⁴` when `ζ` is the
tensor stiffness `c³/(16πG)`. -/
theorem vacuum_channel (G c ρ Λ : ℝ) (hG : 0 < G) (hc : 0 < c) :
    (c ^ 3 / (16 * Real.pi * G)) * (-2 * Λ) = -ρ / c ↔ Λ = 8 * Real.pi * G * ρ / c ^ 4 := by
  sorry

/-! ## The tensor pole and the tensor speed -/

/-- The Minkowski metric, signature `(-,+,+,+)`. -/
def eta (μ : Fin 4) : ℝ := if μ.val = 0 then -1 else 1

/-- `k² = η^{μν} k_μ k_ν`. -/
def ksq (k : Fin 4 → ℝ) : ℝ := ∑ μ, eta μ * k μ ^ 2

/-- The Fierz–Pauli symbol at momentum `k` acting on a polarization `ε`. -/
def fpSymbol (k : Fin 4 → ℝ) (ε : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ksq k * ε μ ν
    - k μ * (∑ α, eta α * k α * ε α ν) - k ν * (∑ α, eta α * k α * ε μ α)
    + k μ * k ν * (∑ α, eta α * ε α α)
    + (if μ = ν then eta μ else 0) *
        ((∑ α, ∑ β, eta α * eta β * k α * k β * ε α β) - ksq k * ∑ α, eta α * ε α α)

/-- **The Fierz–Pauli symbol on the transverse traceless block is `k²`.** -/
theorem fp_symbol_tt (k : Fin 4 → ℝ) (ε : Fin 4 → Fin 4 → ℝ)
    (htr : ∀ ν, ∑ α, eta α * k α * ε α ν = 0) (htr' : ∀ μ, ∑ α, eta α * k α * ε μ α = 0)
    (htl : ∑ α, eta α * ε α α = 0) (μ ν : Fin 4) :
    fpSymbol k ε μ ν = ksq k * ε μ ν := by
  sorry

/-- The tensor pole on a polarization `ε ≠ 0` lies on the null cone. -/
theorem tensor_pole_null (k : Fin 4 → ℝ) (ε : Fin 4 → Fin 4 → ℝ)
    (htr : ∀ ν, ∑ α, eta α * k α * ε α ν = 0) (htr' : ∀ μ, ∑ α, eta α * k α * ε μ α = 0)
    (htl : ∑ α, eta α * ε α α = 0) (hε : ε ≠ 0) (hpole : ∀ μ ν, fpSymbol k ε μ ν = 0) :
    ksq k = 0 := by
  sorry

/-- **The tensor speed is `c`.** With `k₀ = ω/c`, the null condition is `ω = c |k|`. -/
theorem tensor_speed (ω c : ℝ) (k : Fin 3 → ℝ) (hc : 0 < c) (hω : 0 ≤ ω) :
    ksq ![ω / c, k 0, k 1, k 2] = 0 ↔ ω = c * Real.sqrt (∑ i, k i ^ 2) := by
  sorry

/-! ## Restriction of the symplectic form -/

/-- **Restriction commutes with the form.** For a linear inclusion `ι`, the form restricted to
the image is the pullback form; antisymmetry is inherited. -/
theorem restrict_bilinear {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (Ω : LinearMap.BilinForm K V) (ι : W →ₗ[K] V)
    (hΩ : ∀ x y, Ω x y = -Ω y x) :
    (∀ u v, (Ω.compl₁₂ ι ι) u v = Ω (ι u) (ι v)) ∧
    (∀ u v, (Ω.compl₁₂ ι ι) u v = -(Ω.compl₁₂ ι ι) v u) := by
  sorry

/-! ## Newton's constant and the quantum-gravitational length read from the stiffness -/

/-- Newton's constant read in the SI chart from the tensor stiffness `ζ`. -/
noncomputable def newtonOf (ζ c : ℝ) : ℝ := c ^ 3 / (((16 : ℕ) : ℝ) * Real.pi * ζ)

/-- The quantum-gravitational area: the ratio of the action element to the tensor stiffness. -/
noncomputable def qgArea (ħ ζ : ℝ) : ℝ := ħ / (((16 : ℕ) : ℝ) * Real.pi * ζ)

/-- **`ℓ_QG² = ħ G / c³` is a theorem**, with `G` read from the stiffness. -/
theorem qgArea_eq (ħ ζ c : ℝ) (hζ : 0 < ζ) (hc : 0 < c) :
    qgArea ħ ζ = ħ * newtonOf ζ c / c ^ 3 := by
  sorry

/-- Invariance of the quantum-gravitational area under a change of the action unit. -/
theorem qgArea_unit_invariant (ħ ζ s : ℝ) (hs : 0 < s) : qgArea (s * ħ) (s * ζ) = qgArea ħ ζ := by
  sorry

/-! ## Suppression of the generated terms by the gap -/

/-- **Resolvent suppression.** If the fast block changes from `D₀` to `D = D₀ + Δ`, the
generated term `B D⁻¹ C` changes by at most `‖B‖ ‖D⁻¹‖ ‖Δ‖ ‖D₀⁻¹‖ ‖C‖`. With `Δ = k² E`
and `‖D⁻¹‖, ‖D₀⁻¹‖ ≤ M⁻²` this is of relative order `(k/M)²`. -/
theorem schur_suppression {A : Type*} [NormedRing A] (B C : A) (D₀ D : Aˣ) (Δ : A)
    (hD : (D : A) = D₀ + Δ) :
    ‖B * (↑D⁻¹ : A) * C - B * (↑D₀⁻¹ : A) * C‖ ≤
      ‖B‖ * ‖(↑D⁻¹ : A)‖ * ‖Δ‖ * ‖(↑D₀⁻¹ : A)‖ * ‖C‖ := by
  sorry

/-- With the gap bounds `‖D⁻¹‖, ‖D₀⁻¹‖ ≤ M⁻²` and `‖Δ‖ ≤ k² e`, the change of the generated term
is bounded by `‖B‖ ‖C‖ e k² / M⁴`. -/
theorem gap_suppression {A : Type*} [NormedRing A] (B C : A) (D₀ D : Aˣ) (Δ : A)
    (hD : (D : A) = D₀ + Δ) (M k e : ℝ) (hM : 0 < M)
    (h1 : ‖(↑D⁻¹ : A)‖ ≤ 1 / M ^ 2) (h0 : ‖(↑D₀⁻¹ : A)‖ ≤ 1 / M ^ 2) (hΔ : ‖Δ‖ ≤ k ^ 2 * e) :
    ‖B * (↑D⁻¹ : A) * C - B * (↑D₀⁻¹ : A) * C‖ ≤ ‖B‖ * ‖C‖ * e * k ^ 2 / M ^ 4 := by
  sorry

end QEG.Gravity.Consequences




namespace QEG.Gravity.Shell

open Finset Real

/-- The weight `|σ|` of a cube character: the number of nontrivial factors. -/
def wt (σ : Fin 3 → Bool) : ℕ := (univ.filter fun i => σ i = true).card

/-- The harmonic frequency of a fast mode of character `σ` and mass `μ`. -/
noncomputable def freq (μ : ℝ) (σ : Fin 3 → Bool) : ℝ := Real.sqrt (wt σ + μ)

/-- One term of the shell sum. -/
noncomputable def term (μa μb : ℝ) (σ : Fin 3 → Bool) : ℝ :=
  1 / (freq μa σ * freq μb σ * (freq μa σ + freq μb σ))

/-- The two-propagator shell factor. -/
noncomputable def shell (μa μb : ℝ) : ℝ :=
  (1 / ((256 : ℕ) : ℝ)) * ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false), term μa μb σ

/-- **Decay of the shell factor with the mass.** -/
theorem shell_trace_decay {μ μa μb : ℝ} (hμ : 0 ≤ μ) (ha : μ ≤ μa) (hb : μ ≤ μb) :
    shell μa μb ≤ 7 / (512 * Real.sqrt (1 + μ) ^ 3) := by
  sorry

/-- **The massless majorant** `𝒥_ab ≤ 7/512`. -/
theorem shell_le_majorant {μa μb : ℝ} (ha : 0 ≤ μa) (hb : 0 ≤ μb) :
    shell μa μb ≤ 7 / 512 := by
  sorry

/-- **The massless shell factor.** -/
theorem shell_massless :
    shell 0 0 = (3 / 2 + 3 / (2 * Real.sqrt 2 ^ 3) + 1 / (2 * Real.sqrt 3 ^ 3)) / 256 := by
  sorry

/-- **The engineering factor of an irrelevant monomial.** -/
theorem engineering_factor (r : ℕ) (hr : 3 ≤ r) : (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * r) ≤ 1 / 4 := by
  sorry

/-- **The quartic ratio of the source branch.** The source quartics are
`u₀ = (9γ₄, 6γ₄, γ₄)`; their largest-to-smallest ratio is `R₀ = 9`. -/
theorem source_ratio (γ : ℝ) (hγ : 0 < γ) :
    max (9 * γ) (max (6 * γ) γ) / min (9 * γ) (min (6 * γ) γ) = 9 ∧
    max (9 * γ) (max (6 * γ) γ) = 9 * γ := by
  sorry

end QEG.Gravity.Shell




namespace QEG.Gravity.QuarticBeta

open Finset

/-- Kronecker delta on the six block components. -/
def dl (a b : Fin 6) : ℝ := if a = b then 1 else 0

/-- The symmetric delta sum `δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc`. -/
def S3 (a b c d : Fin 6) : ℝ := dl a b * dl c d + dl a c * dl b d + dl a d * dl b c

/-- Number of trace legs. -/
def ntr (a b c d : Fin 6) : ℕ :=
  (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0) +
    (if d = 0 then 1 else 0)

/-- The quartic chart. -/
def Lam (utt uts uss : ℝ) (a b c d : Fin 6) : ℝ :=
  (if ntr a b c d = 4 then ((2 : ℕ) : ℝ) * utt else if ntr a b c d = 2 then uts
    else ((2 : ℕ) : ℝ) * uss) * S3 a b c d

/-- The shell factor attached to an internal pair of legs. -/
def Jp (jtt jts jss : ℝ) (e f : Fin 6) : ℝ :=
  if e = 0 ∧ f = 0 then jtt else if e = 0 ∨ f = 0 then jts else jss

/-- One channel of the second Feshbach term. -/
def chan (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ)
    (a b c d : Fin 6) : ℝ :=
  ∑ e, ∑ f, L a b e f * J e f * L e f c d

/-- The second-order correction to the quartic tensor. -/
def dLam (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ)
    (a b c d : Fin 6) : ℝ :=
  -(chan L J a b c d + chan L J a c b d + chan L J a d b c)

/-- **Trace beta.** -/
theorem beta_trace (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 / 6 =
      -18 * jtt * utt ^ 2 - 5 / 2 * jss * uts ^ 2 := by
  sorry

/-- **Mixed beta.** -/
theorem beta_mixed (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 =
      -2 * uts * (3 * jtt * utt + 2 * jts * uts + 7 * jss * uss) := by
  sorry

/-- **Shear beta.** -/
theorem beta_shear (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 / 6 =
      -(1 / 2) * jtt * uts ^ 2 - 26 * jss * uss ^ 2 := by
  sorry

/-- **Every quadratic beta coefficient decreases the coupling.** -/
theorem beta_signs (utt uts uss jtt jts jss : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts) (j3 : 0 ≤ jss) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 ≤ 0 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 ≤ 0 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 ≤ 0 := by
  sorry

/-- **One-step relative bound.** If every quartic lies in `(0, U]` with `U ≤ R u_i` (`R ≥ 1`)
and every shell factor lies in `[0, 𝔍]`, each quartic changes at second order by at most
`27 R U 𝔍` times itself. -/
theorem beta_relative (utt uts uss jtt jts jss U R J : ℝ)
    (p1 : 0 < utt) (p2 : 0 < uts) (p3 : 0 < uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U)
    (r1 : U ≤ R * utt) (r2 : U ≤ R * uts) (r3 : U ≤ R * uss) (_hR : 1 ≤ R)
    (j1 : 0 ≤ jtt) (_j2 : 0 ≤ jts) (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) :
    -dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 / 6 ≤ 27 * R * U * J * utt ∧
    -dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 ≤ 27 * R * U * J * uts ∧
    -dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 / 6 ≤ 27 * R * U * J * uss := by
  sorry

/-- **The quartic window.** Suppose each quartic changes in one step by a relative amount of at
most `δ` downwards (second order) and `η` in either direction (higher order) as long as every
quartic stays within a factor two of its initial value. Then through `N` steps with
`N (δ + η) ≤ 1/2` and `(1+η)^N ≤ 2`, every quartic `u_i(n)` lies between
`u_i(0) (1-δ-η)^n ≥ u_i(0)/2` and `u_i(0) (1+η)^n ≤ 2 u_i(0)`. -/
theorem quartic_window (u : Fin 3 → ℕ → ℝ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hpos : ∀ i, 0 < u i 0)
    (hstep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η))
    (N : ℕ) (hN : N * (δ + η) ≤ 1 / 2) (hNη : (1 + η) ^ N ≤ 2) :
    ∀ n ≤ N, ∀ i, u i 0 * (1 - (δ + η)) ^ n ≤ u i n ∧ u i n ≤ u i 0 * (1 + η) ^ n := by
  sorry

/-- **The drift constant of Paper V.** Inside the factor-two window the running ratio is at most
`4R₀` and the running maximum at most `2U₀`, so `beta_relative` gives a per-step drift of at
most `27 (4R₀)(2U₀) 𝔍 = 216 R₀ U₀ 𝔍`, which is bounded by `54 R₀² U₀ 𝔍` once `R₀ ≥ 4`; at the
source branch `R₀ = 9`. Hence the scale range `n_* = ⌊1/(108 R₀² U₀ 𝔍₁)⌋` keeps
`n_* δ ≤ 1/2`. -/
theorem drift_constant (R U J : ℝ) (hR : 4 ≤ R) (hU : 0 ≤ U) (hJ : 0 ≤ J) :
    27 * (4 * R) * (2 * U) * J ≤ 54 * R ^ 2 * U * J := by
  sorry

end QEG.Gravity.QuarticBeta




namespace QEG.Gravity.CanonicalStep

open Real

/-- **Canonical scaling of one cell polynomial.** On a block configuration
`ξ_c = 2^{-3/2} ξ̄ = ξ'/2`, `π_c = 2^{-3/2} π̄ = π'/4`, eight copies of
`ε + π²/2 + μ ξ²/2 + u ξ⁴/4`, multiplied by the factor two of `H' = 2 H_eff`, are
`16 ε + π'²/2 + (4μ) ξ'²/2 + u ξ'⁴/4`. -/
theorem canonical_scaling (ε μ u ξ' π' : ℝ) :
    2 * (8 * (ε + (π' / 4) ^ 2 / 2 + μ * (ξ' / 2) ^ 2 / 2 + u * (ξ' / 2) ^ 4 / 4)) =
      16 * ε + π' ^ 2 / 2 + (4 * μ) * ξ' ^ 2 / 2 + u * ξ' ^ 4 / 4 := by
  sorry

/-- The exact fast-vacuum variance of one component of mass `μ`: the Gaussian variance
`1/(2ω_σ)` of each fast character, with Haar weight `1/8`, summed over the seven nonzero cube
characters (three of weight one, three of weight two, one of weight three). -/
noncomputable def fastVar (μ : ℝ) : ℝ :=
  (1 / ((16 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) / Real.sqrt (1 + μ) + ((3 : ℕ) : ℝ) / Real.sqrt (((2 : ℕ) : ℝ) + μ) +
    1 / Real.sqrt (((3 : ℕ) : ℝ) + μ))

/-- **The first-order trace tadpole is nonnegative.** With `Θ = 3 v_τ + 5 κ_V v_S`, the tadpole
`γ₄ (3Θ + 18 v_τ)` of the trace flow is nonnegative. -/
theorem tadpole_nonneg {γ κ μτ μS : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hτ : 0 ≤ μτ) (hS : 0 ≤ μS) :
    0 ≤ γ * (3 * (3 * fastVar μτ + 5 * κ * fastVar μS) + 18 * fastVar μτ) := by
  sorry

/-- **One-step trace mass relation.** If `μ' = 4 (μ + t + s)` with a nonnegative tadpole `t`
and a Schur correction `|s| ≤ 𝔎 B²/(1-B)`, then `4 (μ - c) ≤ μ'` with
`c = 𝔎 B²/(1-B)`. -/
theorem trace_mass_step (μ μ' t s K B : ℝ) (hflow : μ' = 4 * (μ + t + s)) (ht : 0 ≤ t)
    (hs : |s| ≤ K * B ^ 2 / (1 - B)) :
    4 * (μ - K * B ^ 2 / (1 - B)) ≤ μ' := by
  sorry

end QEG.Gravity.CanonicalStep




namespace QEG.Gravity.Sandwich

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The inverse is antitone on quadratic forms.** -/
theorem inv_quadratic_antitone {A A₀ : Matrix n n ℝ} (hA : A.PosDef) (hA₀ : A₀.PosDef)
    (hle : (A - A₀).PosSemidef) (x : n → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A₀⁻¹ *ᵥ x) := by
  sorry

/-- **The Schur sandwich.** For `A = Q(H-z)Q ≥ A₀ = H_{0,Q} > 0` and any coupling `W = QVP`, the
omitted Schur term is bounded on every retained vector by its free value. -/
theorem schur_sandwich {m : Type*} [Fintype m] {A A₀ : Matrix n n ℝ} (hA : A.PosDef)
    (hA₀ : A₀.PosDef) (hle : (A - A₀).PosSemidef) (W : Matrix n m ℝ) (x : m → ℝ) :
    (W *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ (W *ᵥ x)) ≤ (W *ᵥ x) ⬝ᵥ (A₀⁻¹ *ᵥ (W *ᵥ x)) := by
  sorry

omit [Fintype n] in
/-- `A - A₀` is positive semidefinite when `A = A₀ + V₂ - z` with `V₂ ≥ 0` and `z ≤ 0`. -/
theorem shifted_ge {A₀ V : Matrix n n ℝ} (hV : V.PosSemidef) {z : ℝ} (hz : z ≤ 0) :
    ((A₀ + V - z • (1 : Matrix n n ℝ)) - A₀).PosSemidef := by
  sorry

end QEG.Gravity.Sandwich

namespace QEG.Gravity.Irrelevant

/-- **Contraction of the block map on the irrelevant coordinates.** On the normalized monomial
basis (sup norm), a map `T r = J r + g r` whose linear part is diagonal with factors of modulus at
most `1/4` and whose generated source is `L`-Lipschitz is Lipschitz with constant `1/4 + L`. -/
theorem irrelevant_lipschitz {ι : Type*} [Fintype ι] (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (g : (ι → ℝ) → (ι → ℝ)) (L : NNReal) (hg : LipschitzWith L g) :
    LipschitzWith (1 / 4 + L) (fun r => (fun k => J k * r k) + g r) := by
  sorry

/-- **The block map is a contraction** when `1/4 + L < 1`. -/
theorem irrelevant_contracting {ι : Type*} [Fintype ι] (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (g : (ι → ℝ) → (ι → ℝ)) (L : NNReal) (hg : LipschitzWith L g) (hL : (1 / 4 : NNReal) + L < 1) :
    ContractingWith (1 / 4 + L) (fun r => (fun k => J k * r k) + g r) := by
  sorry

end QEG.Gravity.Irrelevant

namespace QEG.Gravity.Mixing

open Real

/-- The slow second moment of the retained window `U₂(N) = c⁻¹ √(8n(N+1)/g)` for a quartic scale
`g` (Paper V, eq. `qeguvslowmoments`). -/
noncomputable def U2 (c nN g : ℝ) : ℝ := (1 / c) * Real.sqrt (nN / g)

/-- The retained–fast bound `B_N` of Paper V: the quartic prefactor `g_up` (an upper envelope of
the running quartic form) times the fast and slow moments, the slow ones evaluated at a lower
envelope `g_lo`. -/
noncomputable def BN (K Y2 Y3 Y4 c nN g_up g_lo : ℝ) : ℝ :=
  g_up * K * (Y4 / ((4 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * Y2 * U2 c nN g_lo / ((16 : ℕ) : ℝ) +
    Y3 * Real.sqrt (U2 c nN g_lo) / Real.sqrt ((8 : ℕ) : ℝ))

/-- **The mixing bound under the quartic window.** If the running quartic form stays between
one half and one times its initial scale, then `B_{N,n} ≤ √2 B_{N,0}`. -/
theorem BN_window {K Y2 Y3 Y4 c nN g₀ g_up g_lo : ℝ} (hK : 0 ≤ K) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3)
    (hY4 : 0 ≤ Y4) (hc : 0 < c) (hn : 0 ≤ nN) (hg₀ : 0 < g₀) (_hup0 : 0 ≤ g_up)
    (hup : g_up ≤ g₀) (hlo : g₀ / 2 ≤ g_lo) :
    BN K Y2 Y3 Y4 c nN g_up g_lo ≤ Real.sqrt 2 * BN K Y2 Y3 Y4 c nN g₀ g₀ := by
  sorry

end QEG.Gravity.Mixing




namespace QEG.Gravity.Remainder

/-- **The Feshbach remainder of degree three and higher.** -/
theorem feshbach_remainder (T : ℕ → ℝ) (A ε : ℝ) (_hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hT : ∀ k, |T k| ≤ A * ε ^ (k + 2)) :
    Summable T ∧ |∑' k, T k| ≤ A * ε ^ 2 / (1 - ε) := by
  sorry

/-- **Accumulated remainder.** `(1 + η)^M ≤ 11/10` whenever `M η ≤ 1/20`. -/
theorem pow_le_of_mul_small (η : ℝ) (M : ℕ) (hη : 0 ≤ η) (h : M * η ≤ 1 / 20) :
    (1 + η) ^ M ≤ 11 / 10 := by
  sorry

/-- **The window at the carrier point.** With the certified range `4.7·10⁻⁹⁵ ≤ U₀ ≤ 5·10⁻⁹⁵`
and a remainder `η ≤ 10⁻¹²⁰`, there are `M ≥ 143` block steps with `M (δ + η) ≤ 1/2` and
`(1+η)^M ≤ 11/10`, where `δ = 54 R₀² U₀ 𝔍₁`. -/
theorem carrier_window (U η : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95) (hη0 : 0 ≤ η)
    (hη : η ≤ 1e-120) :
    ∃ M : ℕ, 143 ≤ M ∧ (M : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ M ≤ 11 / 10 := by
  sorry

/-- **The remainder at the carrier point.** Each further quartic insertion contracts two fast
propagators, so its relative size is `ε = 54 R₀² U₀ 𝔍₁` (`R₀ = 9`, `𝔍₁ = 7/512`), the single-insertion factor of the pair block (`ladder_factor`);
the remainder `𝔎 ε²/(1-ε) = 4 𝔎 R₀³ U₀² 𝔍₁² /(1-ε)` of Paper V is below `10⁻¹²⁰` for every
extraction norm `𝔎 ≤ 10³⁰` and `U₀ ≤ 5·10⁻⁹⁵`. -/
theorem carrier_remainder (K U : ℝ) (hK : K ≤ 1e30) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) :
    K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512)) ≤ 1e-120 := by
  sorry

/-- **The hypotheses of `master_flow_v3` at the carrier point.** With `δ = 54 R₀² U₀ 𝔍₁`, the
relative remainder `η ≤ 𝔎 ε²/(1-ε)`, `ε = 54 R₀² U₀ 𝔍₁`, and the certified ranges, there is
a scale range `N ≥ 142` with `(N+1)(δ+η) ≤ 1/2` and `(1+η)^{N+1} ≤ 11/10`. -/
theorem carrier_flow_hypotheses (K U η : ℝ) (hK : K ≤ 1e30) (hUlo : 4.7e-95 ≤ U)
    (hU : U ≤ 5e-95) (hη0 : 0 ≤ η)
    (hη : η ≤ K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512))) :
    ∃ N : ℕ, 142 ≤ N ∧ ((N + 1 : ℕ) : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ (N + 1) ≤ 11 / 10 := by
  sorry

end QEG.Gravity.Remainder




namespace QEG.Gravity.CarrierInputs

open Real

/-- `ν = 1/(2π c⁶)`. -/
noncomputable def nu (c : ℝ) : ℝ := 1 / (((2 : ℕ) : ℝ) * Real.pi * c ^ (6 : ℕ))

theorem nu_range : 2.1922e-52 ≤ nu 299792458 ∧ nu 299792458 ≤ 2.1923e-52 := by
  sorry

theorem gamma_range (ν lam : ℝ) (hν1 : 2.1922e-52 ≤ ν) (hν2 : ν ≤ 2.1923e-52)
    (hl1 : 2.3844e-44 ≤ lam) (hl2 : lam ≤ 2.3847e-44) :
    5.227e-96 ≤ ν * lam ∧ ν * lam ≤ 5.228e-96 := by
  sorry

theorem U_range (γ : ℝ) (h1 : 5.227e-96 ≤ γ) (h2 : γ ≤ 5.228e-96) :
    4.7e-95 ≤ 9 * γ ∧ 9 * γ ≤ 5e-95 := by
  sorry

theorem mu_range (ν a : ℝ) (hν1 : 2.1922e-52 ≤ ν) (ha : 1 - 1e-40 ≤ a) : 6.5e-52 ≤ 3 * ν * a := by
  sorry

/-- The fast moments `Y₂, Y₃, Y₄` for `D = 42`. -/
theorem fast_moments :
    (1 / 2) * Real.sqrt (42 * 44) ≤ 43 / 2 ∧
    Real.sqrt (42 * 44 * 46 / 8) ≤ 1031 / 10 ∧
    (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) ≤ 505 := by
  sorry

/-- The quartic prefactor `C_*² / (1 - ν b₋)^{3/2}` is at most `9.0001` when `ν b₋ ≤ 10⁻⁹⁰`. -/
theorem prefactor_range (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) :
    9 / (1 - x) ^ ((3 : ℝ) / 2) ≤ 9.0001 := by
  sorry

/-- **The first-block bound at the carrier point.** With `γ₄ ∈ [5.227, 5.228]·10⁻⁹⁶`, the prefactor
`K ≤ 9.0001`, and the moments of `D = 42`, the explicit `B_N` at `N = 0` is below `7·10⁻⁴⁶`. -/
theorem B0_range (γ K : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96) (hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) :
    Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
      ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ ≤ 7e-46 := by
  sorry

/-- **The carrier point from its inputs.** With `ν = 1/(2πc⁶)` at `c = 299 792 458`,
`λ_QEG ∈ [2.3844, 2.3847]·10⁻⁴⁴`, `a₀ ≥ 1 - 10⁻⁴⁰`, a shear compensation with
`0 ≤ ν b₋ ≤ 10⁻⁹⁰` and any extraction norm `𝔎 ≤ 10³⁰`, the initial data
`γ₄ = νλ`, `U₀ = 9γ₄`, `μ_{τ,0} = 3νa₀`, `B₀ = B_N(0)` satisfy the small-cell condition, the scale
range exceeds `143` pair-blocks, and the window hypotheses of `master_flow_v3` hold for every
remainder `η ≤ 𝔎 ε²/(1-ε)`. -/
theorem carrier_from_inputs (lam a x K η : ℝ) (hl1 : 2.3844e-44 ≤ lam) (hl2 : lam ≤ 2.3847e-44)
    (ha : 1 - 1e-40 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hη0 : 0 ≤ η)
    (hη : η ≤ K * (54 * 9 ^ 2 * (9 * (nu 299792458 * lam)) * (7 / 512)) ^ 2 /
      (1 - 54 * 9 ^ 2 * (9 * (nu 299792458 * lam)) * (7 / 512))) :
    let γ := nu 299792458 * lam
    let B₀ := Mixing.BN (9 / (1 - x) ^ ((3 : ℝ) / 2)) ((1 / 2) * Real.sqrt (42 * 44))
      (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ
    (5 * B₀ < 1 ∧ K * 9 * (9 * γ) * (7 / 512) / 27 < 1 ∧
      4 * K * B₀ ^ 2 / ((1 - B₀) * (3 * nu 299792458 * a)) < 1) ∧
    143 ≤ ⌊1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512))⌋₊ ∧
    (∃ N : ℕ, 142 ≤ N ∧ ((N + 1 : ℕ) : ℝ) * (54 * 9 ^ 2 * (9 * γ) * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ (N + 1) ≤ 11 / 10) := by
  sorry

end QEG.Gravity.CarrierInputs




namespace QEG.Gravity.Pole

open Finset Filter Topology

theorem orbit_closed_form (x g : ℕ → ℝ) (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (n : ℕ) :
    x n = 4 ^ n * (x 0 + ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * g k) := by
  sorry

theorem weighted_summable (g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G) :
    Summable (fun k => (1 / 4 : ℝ) ^ k * g k) := by
  sorry

/-- **Uniqueness of the bounded orbit.** -/
theorem bounded_orbit_unique (x g : ℕ → ℝ) (G M : ℝ) (hg : ∀ k, |g k| ≤ G)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (hM : ∀ n, |x n| ≤ M) :
    x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k := by
  sorry

/-- **The bounded orbit.** -/
theorem bounded_orbit_formula (x g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (h0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) :
    x n = -∑' j, (1 / 4 : ℝ) ^ j * g (n + j) ∧ |x n| ≤ 4 / 3 * G := by
  sorry

/-- **The shear window.** For `0 < g_k ≤ F` the bounded orbit lies in `[-(4/3)F, 0)`. -/
theorem shear_window (x g : ℕ → ℝ) (F : ℝ) (hpos : ∀ k, 0 < g k) (hF : ∀ k, g k ≤ F)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (h0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) :
    -(4 / 3 * F) ≤ x n ∧ x n < 0 := by
  sorry

/-- At the carrier point, `F = 3.57 γ₄` gives `-5γ₄ < μ_{S,n} < 0`. -/
theorem shear_window_carrier (x g : ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hpos : ∀ k, 0 < g k)
    (hF : ∀ k, g k ≤ 3.57 * γ) (hx : ∀ n, x (n + 1) = 4 * (x n + g n))
    (h0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) : -(5 * γ) < x n ∧ x n < 0 := by
  sorry

/-- **The trace limit.** -/
theorem trace_limit (y h : ℕ → ℝ) (H : ℝ) (hh : ∀ k, |h k| ≤ H)
    (hy : ∀ n, y (n + 1) = 4 * (y n + h n)) :
    Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop (𝓝 (y 0 + ∑' k, (1 / 4 : ℝ) ^ k * h k)) := by
  sorry

/-- **Exactly one trace cell value** gives the limit weight `w` (`w = 3ν`). -/
theorem trace_cell_unique (y h : ℕ → ℝ) (H w : ℝ) (hh : ∀ k, |h k| ≤ H)
    (hy : ∀ n, y (n + 1) = 4 * (y n + h n)) :
    Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop (𝓝 w) ↔
      y 0 = w - ∑' k, (1 / 4 : ℝ) ^ k * h k := by
  sorry

end QEG.Gravity.Pole




namespace QEG.Gravity.LambdaChain

open Real Finset

/-- **The local quartic coupling in closed form.** -/
theorem lambda_identity (c S α ħloc ħch ρ lam : ℝ) (hc : 0 < c) (hS : 0 < S)
    (hα : 0 < 1 - 7 * α ^ 2) (hρ : 0 < ρ)
    (hch : (1 - 7 * α ^ 2) * ħch = ħloc) (hpack : 2 * π * c ^ 5 * ħloc * ρ * S = 1)
    (hlam : lam = ħch * ρ / (2 * (S * (1 - 7 * α ^ 2)))) :
    lam = 1 / (4 * π * c ^ 5 * S ^ 2 * (1 - 7 * α ^ 2) ^ 2) := by
  sorry

/-- The golden ratio lies in `[1.61803395, 1.6180340]`. -/
theorem phi_range : 1.61803395 ≤ (1 + √5) / 2 ∧ (1 + √5) / 2 ≤ 1.6180340 := by
  sorry

/-- **The packing depth.** `1.17435 ≤ log(1 + √5) ≤ 1.17437`. -/
theorem spack_range : 1.17435 ≤ Real.log (1 + √5) ∧ Real.log (1 + √5) ≤ 1.17437 := by
  sorry

/-- **The local quartic coupling at the carrier point.** -/
theorem lambda_range (α : ℝ) (hα1 : 7.29e-3 ≤ α) (hα2 : α ≤ 7.30e-3) :
    2.3844e-44 ≤ 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ≤ 2.3847e-44 := by
  sorry

/-- **The carrier point from `α` alone.** With `λ_QEG = 1/(4π c⁵ S_pack² (1 - 7α²)²)`,
`S_pack = log(1+√5)`, `α ∈ [7.29, 7.30]·10⁻³`, the trace cell value `a₀ ≥ 1 - 10⁻⁴⁰`, a shear
compensation `0 ≤ ν b₋ ≤ 10⁻⁹⁰` and any extraction norm `𝔎 ≤ 10³⁰`, the small-cell condition,
the scale range and the flow window hold. -/
theorem carrier_from_alpha (α a x K η : ℝ) (hα1 : 7.29e-3 ≤ α) (hα2 : α ≤ 7.30e-3)
    (ha : 1 - 1e-40 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hη0 : 0 ≤ η)
    (hη : η ≤ K * (54 * 9 ^ 2 * (9 * (CarrierInputs.nu 299792458 *
      (1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2))))
      * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * (9 * (CarrierInputs.nu 299792458 *
      (1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2))))
      * (7 / 512))) :
    let lam := 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2)
    let γ := CarrierInputs.nu 299792458 * lam
    let B₀ := Mixing.BN (9 / (1 - x) ^ ((3 : ℝ) / 2)) ((1 / 2) * Real.sqrt (42 * 44))
      (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ
    (5 * B₀ < 1 ∧ K * 9 * (9 * γ) * (7 / 512) / 27 < 1 ∧
      4 * K * B₀ ^ 2 / ((1 - B₀) * (3 * CarrierInputs.nu 299792458 * a)) < 1) ∧
    143 ≤ ⌊1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512))⌋₊ ∧
    (∃ N : ℕ, 142 ≤ N ∧ ((N + 1 : ℕ) : ℝ) * (54 * 9 ^ 2 * (9 * γ) * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ (N + 1) ≤ 11 / 10) := by
  sorry

end QEG.Gravity.LambdaChain




namespace QEG.Gravity.Packing

open Real Finset

/-- Euclidean dot product on `ℝ³`. -/
def dot (u v : Fin 3 → ℝ) : ℝ := ∑ i, u i * v i

/-- Directional readout `s_n(S) = nᵢ S_{ij} nⱼ`. -/
def rd (n : Fin 3 → ℝ) (S : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, n i * S i j * n j

/-- Trace. -/
def tr (S : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, S i i

/-- Frobenius pairing. -/
def frob (A B : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Traceless projector `Q(n) = n nᵀ - I/3`. -/
noncomputable def Qm (n : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := fun i j => n i * n j - if i = j then 1 / ((3 : ℕ) : ℝ) else 0

/-- Symmetric unit pair `e_i e_jᵀ + e_j e_iᵀ`. -/
def Eij (i j : Fin 3) : Fin 3 → Fin 3 → ℝ :=
  fun k l => (if k = i ∧ l = j then 1 else 0) + (if k = j ∧ l = i then 1 else 0)

/-- Equality case of the simplex bound: six numbers with `x_b = 2/3`, sum `0` and sum of
squares `8/15` have every other entry equal to `-2/15`. -/
theorem simplex_entries (x : Fin 6 → ℝ) (b : Fin 6) (hb : x b = 2 / 3) (hs : ∑ a, x a = 0)
    (hq : ∑ a, x a ^ 2 = 8 / 15) : ∀ a, a ≠ b → x a = -2 / 15 := by
  sorry

/-- **Least shell: equiangular lines.** Six unit lines whose equal-weighted readouts reproduce
the rank-two carrier Hessian, `(1/6) Σ_a s_{u_a}(S) s_{u_a}(T) = (tr S tr T + 2 tr(ST))/15` for
all symmetric `S, T`, satisfy `|u_a · u_b|² = 1/5` for `a ≠ b`. -/
theorem shell_equiangular (u : Fin 6 → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      (1 / 6) * ∑ a, rd (u a) S * rd (u a) T = (tr S * tr T + 2 * frob S T) / 15) :
    ∀ a b, a ≠ b → dot (u a) (u b) ^ 2 = 1 / 5 := by
  sorry

/-! ## The transverse contour -/

/-- Orthogonal projection onto `n₀^⊥`. -/
def proj (n0 v : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => v i - dot v n0 * n0 i

/-- Squared separation of the contour points `s π_⊥ u_a` and `t π_⊥ u_b`. -/
def sep (n0 : Fin 3 → ℝ) (u : Fin 5 → Fin 3 → ℝ) (a b : Fin 5) (s t : ℝ) : ℝ :=
  dot (fun i => s * proj n0 (u a) i - t * proj n0 (u b) i)
    (fun i => s * proj n0 (u a) i - t * proj n0 (u b) i)

/-- Four vectors of `ℝ³` have a singular Gram matrix. -/
theorem gram4_det (w : Fin 4 → Fin 3 → ℝ) :
    Matrix.det (Matrix.of fun i j => dot (w i) (w j)) = 0 := by
  sorry

theorem det_equal4 (g : ℝ) :
    Matrix.det (!![1, g, g, g; g, 1, g, g; g, g, 1, g; g, g, g, 1] : Matrix (Fin 4) (Fin 4) ℝ)
      = (1 - g) ^ 3 * (1 + 3 * g) := by
  sorry

/-- **Transverse contour.** For a unit axis `n₀` and five unit lines `u_a` with
`|u_a · n₀|² = |u_a · u_b|² = 1/5` (the non-axial lines of the least shell), every separation of
distinct points of the contour `{± π_⊥ u_a}` lies between `r₀² = 6/5 - 2√5/5` and
`r_c² = 16/5`, and both values are attained. -/
theorem contour_separations (n0 : Fin 3 → ℝ) (u : Fin 5 → Fin 3 → ℝ) (hn : dot n0 n0 = 1)
    (hu : ∀ a, dot (u a) (u a) = 1) (hax : ∀ a, dot (u a) n0 ^ 2 = 1 / 5)
    (hab : ∀ a b, a ≠ b → dot (u a) (u b) ^ 2 = 1 / 5) :
    (∀ (a b : Fin 5) (s t : ℝ), s ^ 2 = 1 → t ^ 2 = 1 → (a ≠ b ∨ s ≠ t) →
      6 / 5 - 2 * √5 / 5 ≤ sep n0 u a b s t ∧ sep n0 u a b s t ≤ 16 / 5) ∧
    sep n0 u 0 0 1 (-1) = 16 / 5 ∧
    (∃ (a b : Fin 5) (s t : ℝ), s ^ 2 = 1 ∧ t ^ 2 = 1 ∧ a ≠ b ∧ sep n0 u a b s t = 6 / 5 - 2 * √5 / 5) := by
  sorry

/-- **Caliper-to-aperture ratio.** `r_c² = (1 + √5)² r₀²`. -/
theorem contour_ratio : (16 : ℝ) / 5 = (1 + √5) ^ 2 * (6 / 5 - 2 * √5 / 5) := by
  sorry

/-! ## Scale measure and depth -/

/-- **Haar density.** A scale density `g` invariant under dilations, `t g(t r) = g(r)`, and
normalized on the length generator `D = r ∂_r` at `r = 1`, is `g(r) = 1/r`. -/
theorem haar_density (g : ℝ → ℝ) (hinv : ∀ t r, 0 < t → 0 < r → t * g (t * r) = g r)
    (hD : g 1 = 1) : ∀ r, 0 < r → g r = 1 / r := by
  sorry

/-- **The packing depth.** With `r_c = (1 + √5) r₀`, the Haar depth of `[r₀, r_c]` is
`log(1 + √5)`. -/
theorem packing_depth (r0 rc : ℝ) (h0 : 0 < r0) (hc : rc = (1 + √5) * r0) :
    ∫ r in r0..rc, 1 / r = Real.log (1 + √5) := by
  sorry

/-- Ratio form: if `r_c² = 16/5` and `r₀² = 6/5 - 2√5/5` (positive lengths), then
`r_c = (1 + √5) r₀`. -/
theorem caliper_of_squares (r0 rc : ℝ) (h0 : 0 < r0) (hc0 : 0 < rc)
    (hr0 : r0 ^ 2 = 6 / 5 - 2 * √5 / 5) (hrc : rc ^ 2 = 16 / 5) : rc = (1 + √5) * r0 := by
  sorry

/-! ## The returned cube character -/

/-- **Second-order cube character.** `q₃ = 1 + α/(1 + 7α + 12α²)` equals
`1 + α - 7α² + (37α³ + 84α⁴)/(1 + 7α + 12α²)`. -/
theorem cube_character (α : ℝ) (hα : 0 ≤ α) :
    1 + α / (1 + 7 * α + 12 * α ^ 2)
      = 1 + α - 7 * α ^ 2 + (37 * α ^ 3 + 84 * α ^ 4) / (1 + 7 * α + 12 * α ^ 2) := by
  sorry

/-- The cube remainder at the carrier point is below `1.5·10⁻⁵`. -/
theorem cube_remainder (α : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 7.30e-3) :
    0 ≤ (37 * α ^ 3 + 84 * α ^ 4) / (1 + 7 * α + 12 * α ^ 2) ∧
    (37 * α ^ 3 + 84 * α ^ 4) / (1 + 7 * α + 12 * α ^ 2) ≤ 1.5e-5 := by
  sorry

/-- **Robust quartic window.** For any returned factor `1 - 7α² + δ` with `|δ| ≤ 1.5·10⁻⁵`,
`λ = 1/(4π c⁵ S_pack² (1 - 7α² + δ)²)` lies in `[2.3844, 2.3847]·10⁻⁴⁴`. -/
theorem lambda_range_robust (α δ : ℝ) (hα1 : 7.29e-3 ≤ α) (hα2 : α ≤ 7.30e-3)
    (hδ : |δ| ≤ 1.5e-5) :
    2.3844e-44 ≤
      1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2 + δ) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2 + δ) ^ 2)
      ≤ 2.3847e-44 := by
  sorry

end QEG.Gravity.Packing




namespace QEG.Gravity.Packing

open Real Finset

/-- **Least cardinality of the primitive shell.** If `m` unit lines reproduce the rank-two
carrier Hessian with equal weights, then `m ≥ 6` (so the shell has at least twelve incidences). -/
theorem shell_card (m : ℕ) (u : Fin m → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      (1 / (m : ℝ)) * ∑ a, rd (u a) S * rd (u a) T = (tr S * tr T + 2 * frob S T) / 15) :
    6 ≤ m := by
  sorry

end QEG.Gravity.Packing




namespace QEG.Gravity.Alpha

open Real

/-- **Renewal series.** One traversal of amplitude `z` with first-return scalar `r`, resummed
over all returns, gives `z / (1 - z r)`. -/
theorem renewal_sum (z r : ℝ) (h : |z * r| < 1) :
    HasSum (fun n : ℕ => z * (z * r) ^ n) (z / (1 - z * r)) := by
  sorry

/-- **Closed return.** With the spectral return `r = 1 - 2z/(1 + q z)`,
`(z/(1 - z r))⁻¹ = z⁻¹ - 1 + 2z/(1 + z q)`. -/
theorem return_inverse (z q : ℝ) (hz : 0 < z) (hq : 0 < 1 + z * q)
    (_hr : 0 < 1 - z * (1 - 2 * z / (1 + q * z))) :
    1 / (z / (1 - z * (1 - 2 * z / (1 + q * z)))) = 1 / z - 1 + 2 * z / (1 + z * q) := by
  sorry

/-- **Finite-history load.** `∫₀¹ 4π² z e^{-z t} dt = 4π² (1 - e^{-z})`. -/
theorem history_load (z : ℝ) :
    ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t) = 4 * π ^ 2 * (1 - Real.exp (-z)) := by
  sorry

/-- **Storage seed.** `(1/16π) √(5/(12π)) = 1/(16π √(4π σ_C))` with `σ_C = 3/5`. -/
theorem seed_residue :
    1 / (16 * π) * √(5 / (12 * π)) = 1 / (16 * π * √(4 * π * (3 / 5))) := by
  sorry

/-- **Moment normalization.** `R(0) = 1`, so `q(0) = 95/9`; and `86/9 = (18 + 10/9)/2`. -/
theorem moment_normalization :
    (3 / (2 - 0) + 3 / (2 * (2 * √2 - 0)) + 1 / (3 * (2 * √3 - 0))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) = 1 ∧
    1 + 86 / 9 * 1 = (95 : ℝ) / 9 ∧ (86 : ℝ) / 9 = (18 + 10 / 9) / 2 := by
  sorry

/-- **The fine-structure return.** With `z = (1/16π)√(5/(12π))`, `ε = 4π²(1 - e^{-z})`,
`q = 1 + (86/9) R(ε)` and `a = z⁻¹ - 1 + 2z/(1 + z q)`, one has
`137.035998 ≤ a ≤ 137.036` and `7.2973·10⁻³ ≤ 1/a ≤ 7.2974·10⁻³`. -/
theorem alpha_window (z ε q a : ℝ) (hz : z = 1 / (16 * π) * √(5 / (12 * π)))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3))))
    (ha : a = 1 / z - 1 + 2 * z / (1 + z * q)) :
    137.035998 ≤ a ∧ a ≤ 137.036 ∧ 7.2973e-3 ≤ 1 / a ∧ 1 / a ≤ 7.2974e-3 := by
  sorry

/-- **Quartic coupling at the returned fine-structure invariant.** -/
theorem lambda_from_return (α : ℝ) (h1 : 7.2973e-3 ≤ α) (h2 : α ≤ 7.2974e-3) :
    2.3844e-44 ≤ 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2)
      ≤ 2.3847e-44 := by
  sorry

end QEG.Gravity.Alpha




namespace QEG.Gravity.Feshbach

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R] [NormedAlgebra ℝ R]

/-- **Resolvent series.** If `g` is a two-sided inverse of `h₀` and `‖g v‖ < 1`, then
`S g` with `S = Σ_k (-g v)^k` is a two-sided inverse of `h₀ + v`. -/
theorem resolvent_series (h₀ g v : R) (hg1 : h₀ * g = 1) (hg2 : g * h₀ = 1)
    (hε : ‖g * v‖ < 1) :
    (h₀ + v) * ((∑' k : ℕ, (-(g * v)) ^ k) * g) = 1 ∧
      ((∑' k : ℕ, (-(g * v)) ^ k) * g) * (h₀ + v) = 1 := by
  sorry

/-- **Feshbach series.** The coefficient of `b ((Σ_k (-g v)^k) g) c` is the sum of the terms
`L(b (-g v)^k g c)`. -/
theorem feshbach_series (L : R →L[ℝ] ℝ) (b c g v : R) (hε : ‖g * v‖ < 1) :
    HasSum (fun k : ℕ => L (b * ((-(g * v)) ^ k * g) * c))
      (L (b * ((∑' k : ℕ, (-(g * v)) ^ k) * g) * c)) := by
  sorry

/-- **Term bound.** `|L(b (-g v)^k g c)| ≤ ‖L‖ ‖b‖ ‖g c‖ ‖g v‖^k`. -/
theorem feshbach_term_bound (L : R →L[ℝ] ℝ) (b c g v : R) (k : ℕ) :
    |L (b * ((-(g * v)) ^ k * g) * c)| ≤ ‖L‖ * ‖b‖ * ‖g * c‖ * ‖g * v‖ ^ k := by
  sorry

/-- **Higher-order Feshbach terms from one insertion.** With `‖g‖ ‖v‖ ≤ ε < 1`, `‖b‖ ≤ β` and
`‖g c‖ ≤ ε γ`, the terms of degree three and higher satisfy `|T_{k+1}| ≤ (𝔎 β γ) ε^{k+2}`
(`𝔎 = ‖L‖`); they are summable and their sum is at most `𝔎 β γ ε² / (1 - ε)`. -/
theorem feshbach_higher_order (L : R →L[ℝ] ℝ) (b c g v : R) (β γ ε : ℝ) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε : ε < 1) (hgv : ‖g‖ * ‖v‖ ≤ ε) (hb : ‖b‖ ≤ β)
    (hc : ‖g * c‖ ≤ ε * γ) :
    (∀ k : ℕ, |L (b * ((-(g * v)) ^ (k + 1) * g) * c)| ≤ ‖L‖ * β * γ * ε ^ (k + 2)) ∧
    Summable (fun k : ℕ => L (b * ((-(g * v)) ^ (k + 1) * g) * c)) ∧
    |∑' k : ℕ, L (b * ((-(g * v)) ^ (k + 1) * g) * c)| ≤ ‖L‖ * β * γ * ε ^ 2 / (1 - ε) := by
  sorry

/-- **Gap form of the one-insertion bound.** If `‖g‖ ≤ 1/Δ` and `‖v‖ ≤ w`, then
`‖g‖ ‖v‖ ≤ w/Δ`. -/
theorem insertion_bound (g v : R) (Δ w : ℝ) (hΔ : 0 < Δ) (hg : ‖g‖ ≤ 1 / Δ) (hv : ‖v‖ ≤ w) :
    ‖g‖ * ‖v‖ ≤ w / Δ := by
  sorry

end QEG.Gravity.Feshbach




namespace QEG.Gravity.Ladder

open Finset QuarticBeta

/-- Row sum and size of the symmetric delta sum. -/
theorem sym_rowsum (a b : Fin 6) :
    ∑ c, ∑ d, S3 a b c d ≤ 8 ∧ ∀ c d, 0 ≤ S3 a b c d ∧ S3 a b c d ≤ 3 := by
  sorry

/-- Coefficient of the quartic chart is bounded by `2U`. -/
theorem lam_coeff (utt uts uss U : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (a b c d : Fin 6) :
    |Lam utt uts uss a b c d| ≤ 2 * U * S3 a b c d := by
  sorry

/-- **Pair rows of the quartic insertion.** -/
theorem lam_rowsum (utt uts uss U : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (a b : Fin 6) :
    ∑ c, ∑ d, |Lam utt uts uss a b c d| ≤ 16 * U := by
  sorry

/-- **Entries of the quartic insertion.** -/
theorem lam_entry (utt uts uss U : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (a b c d : Fin 6) :
    |Lam utt uts uss a b c d| ≤ 6 * U := by
  sorry

/-- **Powers and row sums.** -/
theorem row_pow_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hM : ∀ p, ∑ q, |M p q| ≤ ρ) : ∀ k : ℕ, ∀ p, ∑ q, |(M ^ k) p q| ≤ ρ ^ k := by
  sorry

/-- **Triple products.** -/
theorem triple_bound {ι : Type*} [Fintype ι] (A B C : Matrix ι ι ℝ) (α β c : ℝ) (p q : ι)
    (hβ : 0 ≤ β) (hc : 0 ≤ c) (hA : ∑ r, |A p r| ≤ α) (hB : ∀ r, ∑ s, |B r s| ≤ β)
    (hC : ∀ s, |C s q| ≤ c) : |(A * B * C) p q| ≤ α * β * c := by
  sorry

/-- The pair insertion `V_{(ab),(ef)} = Λ_{abef}`. -/
def pairV (utt uts uss : ℝ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
  fun p q => Lam utt uts uss p.1 p.2 q.1 q.2

/-- The pair propagator times the insertion, `(G V)_{(ab),(cd)} = 𝒥_{ab} Λ_{abcd}`. -/
def pairGV (utt uts uss jtt jts jss : ℝ) : Matrix (Fin 6 × Fin 6) (Fin 6 × Fin 6) ℝ :=
  fun p q => Jp jtt jts jss p.1 p.2 * Lam utt uts uss p.1 p.2 q.1 q.2

/-- The second-order chain is the channel sum of `QuarticBeta`: `(V (G V))_{(ab),(cd)} = S_{ab,cd}`. -/
theorem chain_second_order (utt uts uss jtt jts jss : ℝ) (a b c d : Fin 6) :
    (pairV utt uts uss * pairGV utt uts uss jtt jts jss) (a, b) (c, d)
      = chan (Lam utt uts uss) (Jp jtt jts jss) a b c d := by
  sorry

/-- **The chain terms on the pair block.** With quartics in `[0, U]` and shell factors in
`[0, 𝔍]`, `|(V (-G V)^{k+1} (G V))_{pq}| ≤ 6U (16U𝔍)^{k+2}`. -/
theorem ladder_terms (utt uts uss jtt jts jss U J : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts)
    (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) (k : ℕ)
    (p q : Fin 6 × Fin 6) :
    |(pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
        pairGV utt uts uss jtt jts jss) p q| ≤ 6 * U * (16 * U * J) ^ (k + 2) := by
  sorry

/-- **Ladder remainder.** For `16U𝔍 < 1` the chain terms of degree three and higher are
summable and their sum is at most `6U (16U𝔍)²/(1 - 16U𝔍)`. -/
theorem ladder_remainder (utt uts uss jtt jts jss U J : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts)
    (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) (hε : 16 * U * J < 1)
    (p q : Fin 6 × Fin 6) :
    Summable (fun k : ℕ => (pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
        pairGV utt uts uss jtt jts jss) p q) ∧
    |∑' k : ℕ, (pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
        pairGV utt uts uss jtt jts jss) p q| ≤ 6 * U * (16 * U * J) ^ 2 / (1 - 16 * U * J) := by
  sorry

/-- **Pair-block factor and `ε₁`.** `16 U 𝔍 ≤ 54 R₀² U 𝔍` for `R₀ ≥ 1`. -/
theorem ladder_factor (R U J : ℝ) (hR : 1 ≤ R) (hU : 0 ≤ U) (hJ : 0 ≤ J) :
    16 * U * J ≤ 54 * R ^ 2 * U * J := by
  sorry

end QEG.Gravity.Ladder




namespace QEG.Gravity.FastWindow

open Finset

/-- Row sums of a product. -/
theorem rowsum_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (α β : ℝ) (hβ : 0 ≤ β)
    (hA : ∀ p, ∑ q, |A p q| ≤ α) (hB : ∀ p, ∑ q, |B p q| ≤ β) :
    ∀ p, ∑ q, |(A * B) p q| ≤ α * β := by
  sorry

/-- Row sums of a finite sum. -/
theorem rowsum_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (A : κ → Matrix ι ι ℝ) (α : κ → ℝ)
    (hA : ∀ i ∈ s, ∀ p, ∑ q, |A i p q| ≤ α i) : ∀ p, ∑ q, |(∑ i ∈ s, A i) p q| ≤ ∑ i ∈ s, α i := by
  sorry

/-- Row sums of a scalar multiple. -/
theorem rowsum_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℝ) (α : ℝ)
    (hA : ∀ p, ∑ q, |A p q| ≤ α) : ∀ p, ∑ q, |(c • A) p q| ≤ |c| * α := by
  sorry

/-- Truncated position matrix of one oscillator on `L` levels (without the factor `1/√(2ω)`). -/
noncomputable def osc (L : ℕ) : Matrix (Fin L) (Fin L) ℝ := fun i j =>
  (if (j : ℕ) = i + 1 then √((i : ℝ) + 1) else 0) + (if (i : ℕ) = j + 1 then √((j : ℝ) + 1) else 0)

/-- **One oscillator.** The truncated position matrix has row sums `≤ 2√L`. -/
theorem osc_rowsum (L : ℕ) (i : Fin L) : ∑ j, |osc L i j| ≤ 2 * √(L : ℝ) := by
  sorry

/-- **Product windows (left factor).** `A ⊗ 1` has the row sums of `A`. -/
theorem kron_rowsum_left {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (p : m × n) :
    ∑ q, |Matrix.kroneckerMap (· * ·) A (1 : Matrix n n ℝ) p q| = ∑ q, |A p.1 q| := by
  sorry

/-- **Product windows (right factor).** `1 ⊗ A` has the row sums of `A`. -/
theorem kron_rowsum_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix n n ℝ) (p : m × n) :
    ∑ q, |Matrix.kroneckerMap (· * ·) (1 : Matrix m m ℝ) A p q| = ∑ q, |A p.2 q| := by
  sorry

/-- **The full quartic insertion.** With mode operators of row sums `≤ x` and couplings
`|Λ_{abcd}| ≤ 6U`, `v = Σ Λ_{abcd} y_a y_b y_c y_d` has row sums `≤ D⁴ (6U) x⁴`. -/
theorem quartic_rowsum {ι : Type*} [Fintype ι] (D : ℕ) (y : Fin D → Matrix ι ι ℝ)
    (Λ : Fin D → Fin D → Fin D → Fin D → ℝ) (U x : ℝ) (hx : 0 ≤ x)
    (hy : ∀ a p, ∑ q, |y a p q| ≤ x) (hΛ : ∀ a b c d, |Λ a b c d| ≤ 6 * U) :
    ∀ p, ∑ q, |(∑ a, ∑ b, ∑ c, ∑ d, Λ a b c d • (y a * y b * y c * y d)) p q|
      ≤ (D : ℝ) ^ 4 * (6 * U * x ^ 4) := by
  sorry

/-- **Chain terms on the full window.** With `v` of row sums `≤ V`, the propagator `G` diagonal
with entries in `[0, 1/Δ]` and `ε = V/Δ`,
`|(v (-G v)^{k+1} (G v))_{pq}| ≤ V ε^{k+2}`. -/
theorem window_terms {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι ℝ) (g : ι → ℝ)
    (V Δ : ℝ) (hV : 0 ≤ V) (hΔ : 0 < Δ) (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ 1 / Δ)
    (hv : ∀ p, ∑ q, |v p q| ≤ V) (k : ℕ) (p q : ι) :
    |(v * (-(Matrix.diagonal g * v)) ^ (k + 1) * (Matrix.diagonal g * v)) p q|
      ≤ V * (V / Δ) ^ (k + 2) := by
  sorry

/-- **Remainder on the full window.** For `ε = V/Δ < 1` the terms of degree three and higher are
summable with sum `≤ V ε²/(1 - ε)`. -/
theorem window_remainder {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι ℝ) (g : ι → ℝ)
    (V Δ : ℝ) (hV : 0 ≤ V) (hΔ : 0 < Δ) (hg0 : ∀ i, 0 ≤ g i) (hg : ∀ i, g i ≤ 1 / Δ)
    (hv : ∀ p, ∑ q, |v p q| ≤ V) (hε : V / Δ < 1) (p q : ι) :
    Summable (fun k : ℕ =>
      (v * (-(Matrix.diagonal g * v)) ^ (k + 1) * (Matrix.diagonal g * v)) p q) ∧
    |∑' k : ℕ, (v * (-(Matrix.diagonal g * v)) ^ (k + 1) * (Matrix.diagonal g * v)) p q|
      ≤ V * (V / Δ) ^ 2 / (1 - V / Δ) := by
  sorry

/-- **The full window at the carrier point.** With `D = 42` fast oscillators, mode row sums
`x² ≤ 100`, `U ≤ 5·10⁻⁹⁵` and fast gap `Δ ≥ 2`, the single-insertion factor is
`ε = 6·42⁴ U x⁴/Δ ≤ 4.7·10⁻⁸⁴`, and the relative remainder satisfies
`𝔎 (6·42⁴ x⁴) ε²/(1 - ε) ≤ 10⁻¹²⁰` for every `𝔎 ≤ 10³⁰`. -/
theorem window_carrier (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 100) (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ ≤ 4.7e-84 ∧
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ^ 2 /
      (1 - (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ≤ 1e-120 := by
  sorry

end QEG.Gravity.FastWindow




namespace QEG.Gravity.Cayley

open Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Cayley transfer of a rank-one positive generator.** With `Σ x = ⟨u, x⟩ u` and
`C x = x - (2z/(1 + z⟨u,u⟩)) ⟨u, x⟩ u`, one has `C (x + z Σ x) = x - z Σ x`; and `x + z Σ x = 0`
forces `x = 0` for `z ≥ 0`. -/
theorem cayley_transfer (u x : E) (z : ℝ) (hz : 0 ≤ z) :
    let s := 2 * z / (1 + z * ⟪u, u⟫)
    let y := x + (z * ⟪u, x⟫) • u
    (y - (s * ⟪u, y⟫) • u = x - (z * ⟪u, x⟫) • u) ∧ (y = 0 → x = 0) := by
  sorry

/-- **Spectral return.** Read on the retained trace `b` (`⟨b,b⟩ = 1`), the Cayley transfer of the
enlarged generator `u = b + w`, `w ⟂ b`, `q = ⟨u,u⟩`, is `1 - 2z/(1 + qz)`. -/
theorem cayley_readout (b w : E) (z : ℝ) (hb : ⟪b, b⟫ = 1) (hbw : ⟪b, w⟫ = 0) :
    let u := b + w
    let q := ⟪u, u⟫
    ⟪b, b - (2 * z / (1 + z * q) * ⟪u, b⟫) • u⟫ = 1 - 2 * z / (1 + q * z) ∧
      q = 1 + ⟪w, w⟫ := by
  sorry

/-- **Primitive value.** With no fast image the readout is `(1 - z)/(1 + z)`. -/
theorem cayley_primitive (z : ℝ) (hz : 0 ≤ z) : 1 - 2 * z / (1 + 1 * z) = (1 - z) / (1 + z) := by
  sorry

/-- **Gram moment.** With the trace Gram norm `(u_{ττ}²/2) J_τ(ε)`, the shear Gram norm
`(5u_{τS}²/8) J_S(ε)`, the physical trace vertex three times the unit one and the normalization
`N₀ = (u_{ττ}²/2) J_τ(0)`, the normalized fast image has
`‖w‖² = 9 J_τ(ε)/J_τ(0) + (5/4)(u_{τS}/u_{ττ})² J_S(ε)/J_τ(0)`; on the ray `u_{τS} = (2/3)u_{ττ}`
and at `J_S = J_τ = J`, `q = 1 + ‖w‖² = 1 + (86/9) J(ε)/J(0)`. -/
theorem gram_moment (utt uts Jt Js Jt0 J J0 : ℝ) (hu : utt ≠ 0) (h0 : Jt0 ≠ 0) (hJ0 : J0 ≠ 0) :
    (9 * (utt ^ 2 / 2 * Jt) + 5 * uts ^ 2 / 8 * Js) / (utt ^ 2 / 2 * Jt0)
      = 9 * Jt / Jt0 + 5 / 4 * (uts / utt) ^ 2 * Js / Jt0 ∧
    1 + (9 * J / J0 + 5 / 4 * (2 / 3) ^ 2 * J / J0) = 1 + 86 / 9 * (J / J0) := by
  sorry

/-- **The fine-structure return from the Cayley transfer.** With `z = (1/16π)√(5/(12π))`,
`ε = 4π²(1 - e^{-z})`, `q = 1 + (86/9)R(ε)`, the spectral return `r = 1 - 2z/(1 + qz)` read from
the Cayley transfer and the renewal `α = z/(1 - z r)`, one has `137.035998 ≤ α⁻¹ ≤ 137.036`. -/
theorem alpha_from_cayley (z ε q : ℝ) (hz : z = 1 / (16 * π) * √(5 / (12 * π)))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))) :
    137.035998 ≤ 1 / (z / (1 - z * (1 - 2 * z / (1 + q * z)))) ∧
    1 / (z / (1 - z * (1 - 2 * z / (1 + q * z)))) ≤ 137.036 := by
  sorry

end QEG.Gravity.Cayley




namespace QEG.Gravity.RemainderTransfer

/-- **One-insertion factor at the carrier point.** -/
theorem insertion_value (U : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 4.7049e-95) :
    0 ≤ 54 * 9 ^ 2 * U * (7 / 512) ∧ 54 * 9 ^ 2 * U * (7 / 512) ≤ 2.814e-93 := by
  sorry

/-- **Per-step remainder of degree three and higher.** `η₃ ≤ 𝔎₀ ε₁²/(1 - ε₁)` is at most
`7.92·10⁻¹⁸⁶` for `𝔎₀ ≤ 1` and at most `10⁻¹²⁰` for `𝔎₀ ≤ 10³⁰`. -/
theorem eta3_carrier (U K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 4.7049e-95) (hK0 : 0 ≤ K) :
    (K ≤ 1 → K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512))
      ≤ 7.92e-186) ∧
    (K ≤ 1e30 → K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512))
      ≤ 1e-120) := by
  sorry

/-- **Shift of the Cayley generator.** With `q = 1 + δ₂/2` and `δ₂ = -δu/(𝒥 u²)`, adding `R` to
the second-depth coefficient `δu` changes `q` by `-R/(2𝒥u²)`. -/
theorem moment_shift (δu R J u : ℝ) (hJ : J ≠ 0) (hu : u ≠ 0) :
    (1 + (-(δu + R) / (J * u ^ 2)) / 2) - (1 + (-δu / (J * u ^ 2)) / 2)
      = -R / (2 * J * u ^ 2) := by
  sorry

/-- **Shift of the closed return.** -/
theorem return_shift (z q q' : ℝ) (hq : 0 < 1 + z * q) (hq' : 0 < 1 + z * q') :
    (1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))
      = 2 * z ^ 2 * (q - q') / ((1 + z * q) * (1 + z * q')) := by
  sorry

/-- **Moment shift at the carrier point.** `η₃/(𝒥_τ(0) U₀) < 2.1·10⁻⁸⁹` for `η₃ ≤ 7.92·10⁻¹⁸⁶`,
`𝒥_τ(0) ≥ 8.3·10⁻³` and `U₀ ≥ 4.7·10⁻⁹⁵`. -/
theorem moment_carrier (η J U : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 7.92e-186) (hJ : 8.3e-3 ≤ J)
    (hU : 4.7e-95 ≤ U) : η / (J * U) < 2.1e-89 := by
  sorry

/-- **Remainder of the fine-structure return at the carrier point.** With
`0.0072451868 ≤ z ≤ 0.0072451869`, `q ≥ 11.975` and `|q' - q| ≤ 2.1·10⁻⁸⁹`,
`|α⁻¹(q') - α⁻¹(q)| < 1.9·10⁻⁹³`. -/
theorem alpha_remainder_carrier (z q q' : ℝ) (hz1 : 0.0072451868 ≤ z) (hz2 : z ≤ 0.0072451869)
    (hq : 11.975 ≤ q) (hδ : |q' - q| ≤ 2.1e-89) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 1.9e-93 := by
  sorry

end QEG.Gravity.RemainderTransfer




namespace QEG.Gravity.Alpha

open Real MeasureTheory Finset

/-- **Homogeneous order-zero profile.** On a finite measure space of total volume `V > 0`, a
square-integrable profile of total weight `Q` satisfies `∫ρ² = Q²/V + ∫(ρ - Q/V)²`. -/
theorem uniform_minimizer {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ρ : X → ℝ) (hρ : Integrable ρ μ) (hρ2 : Integrable (fun x => ρ x ^ 2) μ)
    (V Q : ℝ) (hV : V = μ.real Set.univ) (hV0 : 0 < V) (hQ : ∫ x, ρ x ∂μ = Q) :
    ∫ x, ρ x ^ 2 ∂μ = Q ^ 2 / V + ∫ x, (ρ x - Q / V) ^ 2 ∂μ := by
  sorry

/-- **The surface shell is outside the storage domain.** A profile of weight `Q` carried by the
annulus `R - ε < |x| < R` has storage `≥ Q²/vol(A_ε) ≥ Q²/(4π R² ε)` for `0 < ε ≤ R`. -/
theorem shell_norm_bound (Q R ε S : ℝ) (hε : 0 < ε) (hεR : ε ≤ R)
    (hS : Q ^ 2 / (4 * π / 3 * (R ^ 3 - (R - ε) ^ 3)) ≤ S) :
    Q ^ 2 / (4 * π * R ^ 2 * ε) ≤ S := by
  sorry

/-- **Spherical capacitance residue.** The shell-assembly work of the homogeneous ball,
`∫₀ᴿ Q(r)/(4πκ r) dQ(r)` with `Q(r) = Q (r/R)³`, is `(3/5) Q²/(4πκR)`. -/
theorem shell_assembly (Q R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) :
    ∫ r in (0 : ℝ)..R, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
      = 3 / 5 * (Q ^ 2 / (4 * π * κ * R)) := by
  sorry

/-- **Seed factorization.** `N_g N_Δ N_C^{-1/2} = (1/16π)√(5/(12π))` with `N_g = 1/4`,
`N_Δ = 1/4π`, `N_C = σ_C/N_Δ`, `σ_C = 3/5`. -/
theorem seed_factorization :
    (1 / 4) * (1 / (4 * π)) * (1 / √((3 / 5) / (1 / (4 * π))))
      = 1 / (16 * π) * √(5 / (12 * π)) := by
  sorry

/-- Weight of a binary string of `{0,1}³`. -/
def wt (σ : Fin 3 → Bool) : ℕ := ∑ i, if σ i then 1 else 0

/-- **Canonical atlas.** The characters of `{0,1}³` of weight `k = 1, 2, 3` number
`(3, 3, 1) = (C(3,1), C(3,2), C(3,3))`. -/
theorem atlas_multiplicities :
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 1)).card = Nat.choose 3 1 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 2)).card = Nat.choose 3 2 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 3)).card = Nat.choose 3 3 := by
  sorry

/-- Walsh character `w_σ(c) = ∏ᵢ (-1)^{σᵢ cᵢ}` (unnormalized). -/
def walsh (σ c : Fin 3 → Bool) : ℝ := ∏ i, if σ i && c i then -1 else 1

/-- Flip of the `i`-th endpoint. -/
def flipAt (c : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool := Function.update c i (!c i)

/-- **Primitive spectrum.** The three odd projectors `(P_{-,i} f)(c) = (f(c) - f(cⁱ))/2` add up
to `|σ|` on the character `w_σ`. -/
theorem walsh_eigen (σ c : Fin 3 → Bool) :
    ∑ i, (walsh σ c - walsh σ (flipAt c i)) / 2 = (wt σ : ℝ) * walsh σ c := by
  sorry

/-- **Source ray.** `Q₂ = 3τ² + |S|²` gives `Q₂² = 9τ⁴ + 6τ²|S|² + |S|⁴`, with
`u_{τS}/u_{ττ} = 2/3`. -/
theorem source_ray (τ s : ℝ) :
    (3 * τ ^ 2 + s) ^ 2 = 9 * τ ^ 4 + 6 * τ ^ 2 * s + 1 * s ^ 2 ∧ (6 : ℝ) / 9 = 2 / 3 := by
  sorry

/-- **Second-depth moment.** With the second Feshbach term `δu_{ττ} = -18 J u_{ττ}² - (5/2) J u_{τS}²`
on the ray `u_{τS} = (2/3) u_{ττ}`, the moment is `δ₂ = 18 + 10/9`, and the Cayley generator
`q = 1 + δ₂/2` has coefficient `86/9`. -/
theorem second_depth_moment (u J : ℝ) (hu : u ≠ 0) (hJ : J ≠ 0) :
    -(-18 * J * u ^ 2 - 5 / 2 * J * (2 / 3 * u) ^ 2) / (u ^ 2 * J) = 18 + 10 / 9 ∧
    1 + (18 + 10 / 9) / 2 * 1 = 1 + (86 : ℝ) / 9 * 1 := by
  sorry

/-- **Bubble over the atlas.** Summing `f(|σ|)` over the seven eliminated characters gives
`3 f(1) + 3 f(2) + f(3)`. -/
theorem atlas_sum (f : ℕ → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0), f (wt σ) = 3 * f 1 + 3 * f 2 + f 3 := by
  sorry

/-- **Energy-dependent bubble ratio.** With frequencies `ω_σ = √|σ|`, the bubble
`Σ_{σ≠0} 1/(ω_σ²(2ω_σ - ε))`, normalized by its zero-energy value, is the ratio `R(ε)` of
`alpha_window`. -/
theorem bubble_ratio (ε : ℝ) :
    (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
        1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε))) /
      (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
        1 / ((wt σ : ℝ) * (2 * √(wt σ) - 0)))
    = (3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) := by
  sorry

/-- **The fine-structure return from the structural data.** With the seed
`z = N_g N_Δ N_C^{-1/2}`, the moment `q = 1 + δ₂/2 · R(ε)` with `δ₂ = 18 + (5/2)(2/3)²` and
`R(ε)` the bubble over the eliminated characters of `{0,1}³`, `ε = 4π²(1 - e^{-z})` and
`a = z⁻¹ - 1 + 2z/(1 + zq)`, one has `137.035998 ≤ a ≤ 137.036`. -/
theorem alpha_from_atlas (z ε q a : ℝ)
    (hz : z = (1 / 4) * (1 / (4 * π)) * (1 / √((3 / 5) / (1 / (4 * π)))))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + (18 + 5 / 2 * (2 / 3) ^ 2) / 2 *
      ((∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
          1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε))) /
        (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
          1 / ((wt σ : ℝ) * (2 * √(wt σ) - 0)))))
    (ha : a = 1 / z - 1 + 2 * z / (1 + z * q)) :
    137.035998 ≤ a ∧ a ≤ 137.036 ∧ 7.2973e-3 ≤ 1 / a ∧ 1 / a ≤ 7.2974e-3 := by
  sorry

end QEG.Gravity.Alpha




namespace QEG.Gravity.Master

open QEG.Gravity

/-- **Master theorem at the carrier point (v1).** With the certified ranges of the computed
inputs [input], the small-cell condition holds for every extraction norm `𝔎 ≤ 10³⁰`, the
majorant `𝔍₁ = 7/512` and the ratio `R₀ = 9` are derived, and the scale range exceeds the
`143` pair-blocks between the cell and the Hubble length. -/
theorem master_carrier_point (B μ U K γ : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 7e-46)
    (hμ : 6.5e-52 ≤ μ) (hU0 : 0 < U) (hU : U ≤ 5e-95) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hγ : 0 < γ) :
    (5 * B < 1 ∧ K * 9 * U * (7 / 512) / 27 < 1 ∧ 4 * K * B ^ 2 / ((1 - B) * μ) < 1) ∧
    (∀ μa μb : ℝ, 0 ≤ μa → 0 ≤ μb → Shell.shell μa μb ≤ 7 / 512) ∧
    (max (9 * γ) (max (6 * γ) γ) / min (9 * γ) (min (6 * γ) γ) = 9) ∧
    143 ≤ ⌊1 / (108 * 9 ^ 2 * U * (7 / 512))⌋₊ := by
  sorry

/-! ## Version 2 -/

/-- The running quartic ratios. -/
noncomputable def ratio (u : Fin 3 → ℕ → ℝ) (i : Fin 3) (n : ℕ) : ℝ := u i n / u i 0

/-- Upper envelope of the running quartic form, in units of its initial scale `g₀`. -/
noncomputable def gUp (u : Fin 3 → ℕ → ℝ) (g₀ : ℝ) (n : ℕ) : ℝ :=
  g₀ * max (max (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n)

/-- Lower envelope of the running quartic form. -/
noncomputable def gLo (u : Fin 3 → ℕ → ℝ) (g₀ : ℝ) (n : ℕ) : ℝ :=
  g₀ * min (min (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n)

/-- **Master theorem, flow sector (v2).** The mixing bound and the Schur bound are now derived:
the retained–fast bound is the explicit `B_N` of Paper V evaluated on the envelopes of the
running quartic form, and the quartic window is derived from the beta map. -/
theorem master_flow_v2
    -- quartics: one-step window form [derived: `QuarticBeta.beta_relative`, `drift_constant`];
    -- upper side monotone [Paper V: the higher-order remainder is dominated by the quadratic
    -- decrease; with a symmetric remainder the bound is `U₀(1+η)ⁿ`, see `quartic_window`]
    (u : Fin 3 → ℕ → ℝ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (hustep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n)
    (N : ℕ) (hN : (N + 1 : ℕ) * (δ + η) ≤ 1 / 2)
    -- the explicit retained–fast bound `B_N` [definition: Paper V eq. BN]
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀)
    -- trace flow [derived: `CanonicalStep.canonical_scaling`, `tadpole_nonneg`]
    (μ t s : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n, 0 ≤ t n)
    -- Schur correction [derived: `Sandwich.schur_sandwich`; `𝔎` is the extraction norm]
    (hs : ∀ n, |s n| ≤ K * Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2)
    -- small-cell condition [derived at the carrier point: `master_carrier_point`]
    (h5 : 5 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    -- irrelevant coordinates: affine step [derived structure: `Irrelevant.irrelevant_lipschitz`;
    -- source bound: Paper V]
    (r : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ n, r (n + 1) ≤ r n / 4 +
      C * (Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2 /
        (1 - Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n)))) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ u i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ≤
      Real.sqrt 2 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, r n ≤ r 0 / 4 ^ n + 80 / 9 * C * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  sorry

open Matrix QEG.PaperII in
/-- **Master theorem, kinematic sector (v2).** One phase space, one action unit, unitary and
gapped-pole-preserving finite-resolution dynamics, the invariant quantum-gravitational area, the
cosmological term as the vacuum channel of the trace, and the tensor speed. Each clause is
proved in this formalization with no hypothesis beyond the definitions of its objects. -/
theorem master_kinematic :
    -- one phase space: the symplectic current of every quadratic action with symmetric
    -- coefficients (the Fierz–Pauli action included, `cfp_symm`) is conserved
    (∀ (C : Fin 4 × Fin 4 → Fin 4 → Fin 4 × Fin 4 → Fin 4 → ℝ),
      (∀ a ρ b σ, C a ρ b σ = C b σ a ρ) →
      ∀ (u v : Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ), (∀ a, ContDiff ℝ 2 (u a)) →
      (∀ a, ContDiff ℝ 2 (v a)) → (∀ a x, EL C u a x = 0) → (∀ a x, EL C v a x = 0) →
      ∀ x, ∑ ρ, dd (omega C u v ρ) ρ x = 0) ∧
    -- one action unit: two sectors with the same phase law have the same `ħ`
    (∀ ħ ħ' : ℝ, 0 < ħ → 0 < ħ' →
      (∀ A : ℝ, Complex.exp (Complex.I * ((A / ħ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((A / ħ' : ℝ) : ℂ))) → ħ' = ħ) ∧
    -- the invariant quantum-gravitational area `ħ/(16πζ) = ħG/c³`
    (∀ ħ ζ c : ℝ, 0 < ζ → 0 < c →
      Consequences.qgArea ħ ζ = ħ * Consequences.newtonOf ζ c / c ^ 3) ∧
    -- finite resolution: the evolution of a real symmetric Hessian is unitary
    (∀ (k : ℕ) (K : Matrix (Fin k) (Fin k) ℝ), Kᵀ = K → ∀ t : ℝ,
      (evol (K.map (fun r : ℝ => (r : ℂ))) t)ᴴ * evol (K.map (fun r : ℝ => (r : ℂ))) t = 1) ∧
    -- Gaussian blocking keeps the pole
    (∀ (p q : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
      (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ), IsUnit D.det →
      ((Matrix.fromBlocks A B C D).det = 0 ↔ (blocked A B C D).det = 0)) ∧
    -- only the trace channel is rotation invariant
    (∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R * M * Rᵀ = M) →
      M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    -- the cosmological term is the vacuum channel
    (∀ G c ρ Λ : ℝ, 0 < G → 0 < c →
      ((c ^ 3 / (16 * Real.pi * G)) * (-2 * Λ) = -ρ / c ↔ Λ = 8 * Real.pi * G * ρ / c ^ 4)) ∧
    -- the tensor speed is `c`
    (∀ (ω c : ℝ) (k : Fin 3 → ℝ), 0 < c → 0 ≤ ω →
      (Consequences.ksq ![ω / c, k 0, k 1, k 2] = 0 ↔
        ω = c * Real.sqrt (∑ i, k i ^ 2))) := by
  sorry

end QEG.Gravity.Master

/-! ## Version 3: no domination hypothesis, vector form of the irrelevant step -/

namespace QEG.Gravity.Master

open QEG.Gravity

/-- The Schur correction stays below a quarter of the running trace mass when the mixing bound
carries an extra factor `ζ` with `2ζ²(1-B₀) ≤ 3(1-2B₀)`. -/
theorem schur_quarter_zeta (K B₀ μ₀ Bn μn ζ : ℝ) (hK : 0 ≤ K) (h5 : 5 * B₀ < 1) (_hB0 : 0 ≤ B₀)
    (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ₀) (hBn : Bn ≤ 2 * B₀)
    (hBn2 : Bn ^ 2 ≤ 2 * ζ ^ 2 * B₀ ^ 2) (hζ : 2 * ζ ^ 2 * (1 - B₀) ≤ 3 * (1 - 2 * B₀))
    (hμ : 3 * μ₀ ≤ μn) :
    K * Bn ^ 2 / (1 - Bn) ≤ μn / 4 := by
  sorry

/-- The mixing bound with an upper envelope `g_up ≤ ζ g₀`. -/
theorem BN_window_zeta {K Y2 Y3 Y4 c nN g₀ g_up g_lo ζ : ℝ} (hK : 0 ≤ K) (hY2 : 0 ≤ Y2)
    (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4) (hc : 0 < c) (hn : 0 ≤ nN) (hg₀ : 0 < g₀) (hζ : 1 ≤ ζ)
    (hup0 : 0 ≤ g_up) (hup : g_up ≤ ζ * g₀) (hlo : g₀ / 2 ≤ g_lo) :
    Mixing.BN K Y2 Y3 Y4 c nN g_up g_lo ≤ ζ * (Real.sqrt 2 * Mixing.BN K Y2 Y3 Y4 c nN g₀ g₀) := by
  sorry

/-- **Master theorem, flow sector (v3).** No domination hypothesis on the quartic remainder: the
remainder is bounded by a relative `η` in both directions and its accumulated effect enters
through `ζ ≥ (1+η)^{N+1}`. The irrelevant step is derived from the vector form of the block map
(diagonal linear part `≤ 1/4`, generated source bounded by the Schur remainder). -/
theorem master_flow_v3
    -- quartics [derived: `QuarticBeta.beta_relative`, `drift_constant`; the relative bound `η`
    -- of the degree-three remainder is Paper V, eq. `qegalphaeta3`]
    (u : Fin 3 → ℕ → ℝ) (δ η ζ : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (hustep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η))
    (N : ℕ) (hN : (N + 1 : ℕ) * (δ + η) ≤ 1 / 2) (hζη : (1 + η) ^ (N + 1) ≤ ζ)
    (hζ2 : ζ ≤ 11 / 10)
    -- the explicit retained–fast bound `B_N` [definition: Paper V eq. BN]
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀)
    -- trace flow [derived: `CanonicalStep.canonical_scaling`, `tadpole_nonneg`]
    (μ t s : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n, 0 ≤ t n)
    -- Schur correction [derived: `Sandwich.schur_sandwich`; `𝔎` is the extraction norm]
    (hs : ∀ n, |s n| ≤ K * Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2)
    -- small-cell condition [derived at the carrier point: `master_carrier_point`]
    (h5 : 10 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    -- irrelevant coordinates in vector form [derived: `Irrelevant.irrelevant_lipschitz`,
    -- `engineering_diag`; source = Schur remainder, extraction norm `C`]
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ≤
      2 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  sorry

end QEG.Gravity.Master


namespace QEG.Gravity.SelfConsistent

/-- **Existence and uniqueness of the self-consistent bounded orbit.** -/
theorem self_consistent_orbit (f : ℝ → ℝ) (F γ : ℝ) (L : NNReal) (hγ : 0 ≤ γ)
    (hf : ∀ t, |f t| ≤ F) (hL : LipschitzWith L f) (hK : 4 / 3 * γ * L < 1) :
    ∃ x : ℕ → ℝ, (∃ M, ∀ n, |x n| ≤ M) ∧ (∀ n, x (n + 1) = 4 * (x n + γ * f (x n))) ∧
      ∀ y : ℕ → ℝ, (∃ M, ∀ n, |y n| ≤ M) → (∀ n, y (n + 1) = 4 * (y n + γ * f (y n))) →
        y = x := by
  sorry

/-- **At the carrier point.** -/
theorem self_consistent_carrier (f : ℝ → ℝ) (F γ : ℝ) (L : NNReal) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 5.228e-96) (hf : ∀ t, |f t| ≤ F) (hL : LipschitzWith L f) (hL2 : (L : ℝ) ≤ 2) :
    ∃ x : ℕ → ℝ, (∃ M, ∀ n, |x n| ≤ M) ∧ (∀ n, x (n + 1) = 4 * (x n + γ * f (x n))) ∧
      ∀ y : ℕ → ℝ, (∃ M, ∀ n, |y n| ≤ M) → (∀ n, y (n + 1) = 4 * (y n + γ * f (y n))) →
        y = x := by
  sorry

end QEG.Gravity.SelfConsistent


namespace QEG

open Function

/-! ## Stages and the principle of generation -/

/-- The recorded data of a stage, seen through its automorphism group acting on
a space `X` of objects (presentations, increments, candidate realizations, ...).
The only thing PG uses is which transformations of `X` preserve every recorded
relation. -/
structure Stage (G : Type*) [Group G] where
  /-- The automorphisms of the complete recorded data. -/
  Aut : Subgroup G

variable {G : Type*} [Group G]

/-- **Principle of generation.** An object of `X` is *physical* at a stage when
every automorphism of the recorded data fixes it. -/
def Physical {X : Type*} [MulAction G X] (S : Stage G) (x : X) : Prop :=
  ∀ g ∈ S.Aut, g • x = x

/-! ## Proposition 3.2: before any change the substrate is uniform -/

section Uniform

variable {P : Type*}

/-- A function on presentations, acted on by relabellings of the presentations. -/
instance instMulActionPermForall_qEG {Y : Type*} : MulAction (Equiv.Perm P) (P → Y) where
  smul g f := fun p => f (g⁻¹ p)
  one_smul f := by funext p; rfl
  mul_smul g h f := by funext p; simp [HSMul.hSMul, SMul.smul, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Before any change nothing is recorded, so every relabelling of the
presentations is an automorphism of the (empty) recorded data. -/
def initialStage (P : Type*) : Stage (Equiv.Perm P) := ⟨⊤⟩

end Uniform

section Parity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Increments form a real vector space (composition of changes and exact refinement) and are acted on by its automorphisms; comparisons
`F : V → ℝ` are acted on by precomposition. -/
instance instMulActionLinearEquivRealIdForall_qEG : MulAction (V ≃ₗ[ℝ] V) (V → ℝ) where
  smul g F := fun v => F (g.symm v)
  one_smul F := by funext v; rfl
  mul_smul g h F := by funext v; rfl

/-- Reversal of every increment, `v ↦ -v`. -/
def reversal : V ≃ₗ[ℝ] V := LinearEquiv.neg ℝ

end Parity

end QEG

namespace QEG.PaperII.Quartic

open RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Riesz vector `D*1` of the determination. -/
noncomputable def rieszVec (D : StrongDual ℝ H) : H := (InnerProductSpace.toDual ℝ H).symm D

/-- The source compliance `DD* = ‖D*1‖²`. -/
noncomputable def DDstar (D : StrongDual ℝ H) : ℝ := ‖rieszVec D‖ ^ 2

/-- The minimum-storage section `B = D*(DD*)⁻¹`. -/
noncomputable def B (D : StrongDual ℝ H) (a : ℝ) : H := (a / DDstar D) • rieszVec D

end QEG.PaperII.Quartic




namespace QEG.Gravity.Selection

open Real Finset InnerProductSpace QEG.Gravity.Packing QEG.PaperII.Quartic

/-! ## Equal weights from uniformity before any change -/

/-- **Equal weights.** A normalized weight on the `m` lines of a shell that is physical at the
stage where the lines are not yet distinguished is `1/m` on every line. -/
theorem shell_weights_uniform (m : ℕ) (w : Fin m → ℝ)
    (hw : QEG.Physical (QEG.initialStage (Fin m)) w) (hsum : ∑ a, w a = 1) :
    0 < m ∧ ∀ a, w a = 1 / (m : ℝ) := by
  sorry

theorem weighted_sum_uniform (m : ℕ) (w : Fin m → ℝ)
    (hw : QEG.Physical (QEG.initialStage (Fin m)) w) (hsum : ∑ a, w a = 1) (f : Fin m → ℝ) :
    ∑ a, w a * f a = (1 / (m : ℝ)) * ∑ a, f a := by
  sorry

/-- **Least cardinality from the principle of generation.** A shell of `m` unit lines with a
physical normalized weight that reproduces the rank-two carrier Hessian has `m ≥ 6`. -/
theorem shell_card_generated (m : ℕ) (u : Fin m → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (w : Fin m → ℝ) (hw : QEG.Physical (QEG.initialStage (Fin m)) w) (hsum : ∑ a, w a = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      ∑ a, w a * (rd (u a) S * rd (u a) T) = (tr S * tr T + 2 * frob S T) / 15) :
    6 ≤ m := by
  sorry

/-- **Equiangularity from the principle of generation.** A six-line shell with a physical
normalized weight that reproduces the carrier Hessian is equiangular, `(u_a·u_b)² = 1/5`. -/
theorem shell_equiangular_generated (u : Fin 6 → Fin 3 → ℝ) (hu : ∀ a, dot (u a) (u a) = 1)
    (w : Fin 6 → ℝ) (hw : QEG.Physical (QEG.initialStage (Fin 6)) w) (hsum : ∑ a, w a = 1)
    (hH : ∀ S T : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) → (∀ i j, T i j = T j i) →
      ∑ a, w a * (rd (u a) S * rd (u a) T) = (tr S * tr T + 2 * frob S T) / 15) :
    ∀ a b, a ≠ b → dot (u a) (u b) ^ 2 = 1 / 5 := by
  sorry

/-! ## Lines from unmarked reversal -/

/-- **Odd moments vanish.** Under unmarked reversal, a physical weight on a reversal-closed finite
configuration of increments has vanishing odd moments: `Σ_v W v · ℓ v = 0` for linear `ℓ`. -/
theorem odd_moment_vanishes {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V]
    (S : QEG.Stage (V ≃ₗ[ℝ] V)) (hrev : (QEG.reversal : V ≃ₗ[ℝ] V) ∈ S.Aut)
    (W : V → ℝ) (hW : QEG.Physical S W) (A : Finset V) (hA : ∀ v ∈ A, -v ∈ A)
    (ℓ : V →ₗ[ℝ] ℝ) : ∑ v ∈ A, W v * ℓ v = 0 := by
  sorry

/-! ## The retained trace from the Riesz storage law -/

section Storage

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

theorem norm_B_pos {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0) : 0 < ‖B D a‖ := by
  sorry

/-- **Unit source direction.** The normalized minimum-storage section `b = B a/‖B a‖` has
`⟨b, b⟩ = 1`, and every preparation `v` of the datum `a` splits as `v = ‖B a‖ b + w` with
`D w = 0` and `⟨b, w⟩ = 0`. -/
theorem source_unit {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0) {v : H}
    (hv : D v = a) :
    let c := ‖B D a‖
    let b := c⁻¹ • B D a
    let w := v - B D a
    ⟪b, b⟫ = 1 ∧ D w = 0 ∧ ⟪b, w⟫ = 0 ∧ v = c • b + w := by
  sorry

omit [CompleteSpace H] in
/-- **The readout is scale free.** For a linear transfer `C`, the readout ratio
`⟨x, C x⟩/⟨x, x⟩` is unchanged by `x ↦ s x`, `s ≠ 0`: the unit normalization of the retained
trace carries no datum. -/
theorem readout_scale_free (C : H →ₗ[ℝ] H) (x : H) {s : ℝ} (hs : s ≠ 0) :
    ⟪s • x, C (s • x)⟫ / ⟪s • x, s • x⟫ = ⟪x, C x⟫ / ⟪x, x⟫ := by
  sorry

/-- **Spectral return from the storage law.** For a preparation `v` of the datum `a`, the
normalized preparation `u = v/‖B a‖ = b + w/‖B a‖` read on the unit source direction `b` returns
`1 - 2z/(1 + qz)`, and `q = ⟨u,u⟩` is the storage ratio `‖v‖²/‖B a‖²`. -/
theorem cayley_from_storage {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0) {v : H}
    (hv : D v = a) (z : ℝ) :
    let c := ‖B D a‖
    let b := c⁻¹ • B D a
    let u := c⁻¹ • v
    let q := ⟪u, u⟫
    ⟪b, b - (2 * z / (1 + z * q) * ⟪u, b⟫) • u⟫ = 1 - 2 * z / (1 + q * z) ∧
      q = ‖v‖ ^ 2 / ‖B D a‖ ^ 2 := by
  sorry

/-- **Primitive return from the storage law.** The unmarked preparation (fixed by every isometry
fixing the determination) is the minimum-storage section, has `q = 1`, and returns
`(1 - z)/(1 + z)`. -/
theorem primitive_return_from_storage {D : StrongDual ℝ H} (hD : D ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {v : H} (hv : D v = a)
    (hinv : ∀ R : H ≃ₗᵢ[ℝ] H, R (rieszVec D) = rieszVec D → R v = v) (z : ℝ) (hz : 0 ≤ z) :
    let c := ‖B D a‖
    let b := c⁻¹ • B D a
    let u := c⁻¹ • v
    ⟪u, u⟫ = 1 ∧ ⟪b, b - (2 * z / (1 + z * ⟪u, u⟫) * ⟪u, b⟫) • u⟫ = (1 - z) / (1 + z) := by
  sorry

end Storage

end QEG.Gravity.Selection




namespace QEG.Gravity.StorageDomain

open Finset

/-- **Ultralocal storage.** A quadratic storage `S f = Σ_{ij} f_i M_{ij} f_j` of order zero
(`M` diagonal) whose self-storage coefficient `i ↦ M i i` is physical at the stage where the cells
are not yet distinguished is `c Σ f_i²`, with `c` the common self-storage coefficient. -/
theorem ultralocal_storage (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i j, i ≠ j → M i j = 0)
    (hphys : QEG.Physical (QEG.initialStage (Fin n)) (fun i => M i i)) (i₀ : Fin n)
    (f : Fin n → ℝ) :
    ∑ i, ∑ j, f i * M i j * f j = M i₀ i₀ * ∑ i, f i ^ 2 := by
  sorry

/-- **Refinement.** Splitting each of the `n` cells of measure `w` into `k` cells of measure
`w/k` that carry the same density leaves the storage unchanged. -/
theorem storage_refinement (n k : ℕ) (hk : 0 < k) (w : ℝ) (ρ : Fin n → ℝ) :
    ∑ i, ∑ _j : Fin k, (w / k) * ρ i ^ 2 = ∑ i, w * ρ i ^ 2 := by
  sorry

/-- **Storage profile.** With `Q = Σ w ρ_i` and `V = n w`,
`Σ w ρ_i² = Q²/V + Σ w (ρ_i - Q/V)²`. -/
theorem storage_profile (n : ℕ) (hn : 0 < n) (w : ℝ) (hw : 0 < w) (ρ : Fin n → ℝ) :
    ∑ i, w * ρ i ^ 2 =
      (∑ i, w * ρ i) ^ 2 / (n * w) + ∑ i, w * (ρ i - (∑ j, w * ρ j) / (n * w)) ^ 2 := by
  sorry

/-- **The uniform profile is the unique minimizer.** At fixed charge `Q`, every profile stores at
least `Q²/V`, with equality exactly for the uniform profile `ρ_i = Q/V`. -/
theorem uniform_profile_unique (n : ℕ) (hn : 0 < n) (w : ℝ) (hw : 0 < w) (ρ : Fin n → ℝ) :
    (∑ i, w * ρ i) ^ 2 / (n * w) ≤ ∑ i, w * ρ i ^ 2 ∧
      (∑ i, w * ρ i ^ 2 = (∑ i, w * ρ i) ^ 2 / (n * w) ↔
        ∀ i, ρ i = (∑ j, w * ρ j) / (n * w)) := by
  sorry

end QEG.Gravity.StorageDomain




namespace QEG.Gravity.Atlas

open Finset QEG.Gravity.Alpha

/-- **Endpoint form.** On one endpoint pair, a quadratic form invariant under the endpoint
exchange that vanishes on the constant vector is `(K f)(x) = a (f x - f x̄)`, `a = K₁₁`. -/
theorem endpoint_form (K : Matrix Bool Bool ℝ) (hex : ∀ x y, K (!x) (!y) = K x y)
    (hconst : ∀ x, K x true + K x false = 0) (f : Bool → ℝ) (x : Bool) :
    K.mulVec f x = K true true * (f x - f (!x)) := by
  sorry

/-- Apply the exchange of the `i`-th endpoints when `b` is true. -/
def flipIf (b : Bool) (i : Fin 3) (c : Fin 3 → Bool) : Fin 3 → Bool := if b then flipAt c i else c

/-- **The three exchanges reach every cell.** -/
theorem flips_reach (c d : Fin 3 → Bool) :
    ∃ a b e : Bool, flipIf a 2 (flipIf b 1 (flipIf e 0 c)) = d := by
  sorry

/-- **A nonempty block closed under the exchanges is the whole cube.** -/
theorem closed_flips_univ (S : Set (Fin 3 → Bool)) (hS : ∀ c ∈ S, ∀ i, flipAt c i ∈ S)
    {c : Fin 3 → Bool} (hc : c ∈ S) (d : Fin 3 → Bool) : d ∈ S := by
  sorry

/-- One-direction character `(-1)^{s b}`. -/
def chi (s b : Bool) : ℝ := if s && b then -1 else 1

/-- **Tensor factorization.** The Walsh character is the product of the one-direction
characters. -/
theorem walsh_factor (σ c : Fin 3 → Bool) : walsh σ c = ∏ i, chi (σ i) (c i) := by
  sorry

theorem chi_sum (s t : Bool) : ∑ b, chi s b * chi t b = if s = t then 2 else 0 := by
  sorry

/-- **Orthogonality of the Walsh characters.** `Σ_c w_σ(c) w_τ(c) = 8 δ_{στ}`: the eight
characters are an orthogonal basis of the functions on the cube, which are the tensor product of
the functions on the three endpoint pairs. -/
theorem walsh_orthogonal (σ τ : Fin 3 → Bool) :
    ∑ c, walsh σ c * walsh τ c = if σ = τ then 8 else 0 := by
  sorry

/-- **Primitive generator on the atlas.** With incidence coefficients `κᵢ` physical before the
directions are distinguished, `Σᵢ κᵢ (w_σ(c) - w_σ(cⁱ)) = 2κ|σ| w_σ(c)`. -/
theorem atlas_generator (κ : Fin 3 → ℝ) (hphys : QEG.Physical (QEG.initialStage (Fin 3)) κ)
    (σ c : Fin 3 → Bool) :
    ∑ i, κ i * (walsh σ c - walsh σ (flipAt c i)) = 2 * κ 0 * (wt σ : ℝ) * walsh σ c := by
  sorry

end QEG.Gravity.Atlas




namespace QEG.Gravity.PositiveRemainder

open Real InnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- A symmetric operator. -/
def Symm (T : E →ₗ[ℝ] E) : Prop := ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫

/-- A positive operator. -/
def Pos (T : E →ₗ[ℝ] E) : Prop := ∀ x, 0 ≤ ⟪x, T x⟫

/-- **Cauchy–Schwarz for a positive symmetric operator.** -/
theorem psd_cauchy_schwarz (B : E →ₗ[ℝ] E) (hs : Symm B) (hp : Pos B) (u z : E) :
    ⟪u, B z⟫ ^ 2 ≤ ⟪u, B u⟫ * ⟪z, B z⟫ := by
  sorry

/-- **The inverse of a symmetric operator is symmetric.** -/
theorem inverse_symm (T R : E →ₗ[ℝ] E) (hs : Symm T) (hR : ∀ x, T (R x) = x) :
    Symm R := by
  sorry

/-- **The inverse of a positive operator is positive.** -/
theorem inverse_nonneg (T R : E →ₗ[ℝ] E) (hp : Pos T) (hs : Symm T) (hR : ∀ x, T (R x) = x) :
    Pos R := by
  sorry

/-- **Resolvent identities.** `R₀ x = R x + R₀ (B (R x))` and `R₀ x = R x + R (B (R₀ x))`. -/
theorem resolvent_identity (A B R R₀ : E →ₗ[ℝ] E)
    (hR : ∀ x, (A + B) (R x) = x) (hR' : ∀ x, R ((A + B) x) = x)
    (hR₀ : ∀ x, A (R₀ x) = x) (hR₀' : ∀ x, R₀ (A x) = x) (x : E) :
    R₀ x = R x + R₀ (B (R x)) ∧ R₀ x = R x + R (B (R₀ x)) := by
  sorry

/-- **Exact two-step resolvent identity.** `R = R₀ - R₀BR₀ + R₀BRBR₀`. -/
theorem resolvent_two_step (A B R R₀ : E →ₗ[ℝ] E)
    (hR : ∀ x, (A + B) (R x) = x) (hR' : ∀ x, R ((A + B) x) = x)
    (hR₀ : ∀ x, A (R₀ x) = x) (hR₀' : ∀ x, R₀ (A x) = x) (x : E) :
    R x = R₀ x - R₀ (B (R₀ x)) + R₀ (B (R (B (R₀ x)))) := by
  sorry

/-- **Schur quotient.** For `A ≥ 0`, `B ≥ 0` symmetric and `R = (A + B)⁻¹`,
`⟨Bu, R Bu⟩ ≤ ⟨u, Bu⟩`. -/
theorem schur_quotient_le (A B R : E →ₗ[ℝ] E) (hAs : Symm A) (hAp : Pos A) (hBs : Symm B)
    (hBp : Pos B) (hR : ∀ x, (A + B) (R x) = x) (u : E) :
    ⟪B u, R (B u)⟫ ≤ ⟪u, B u⟫ := by
  sorry

/-- **Third-order remainder.** `0 ≤ ⟨v, R₀BRBR₀ v⟩ ≤ ⟨R₀ v, B R₀ v⟩`. -/
theorem third_order_remainder (A B R R₀ : E →ₗ[ℝ] E) (hAs : Symm A) (hAp : Pos A)
    (hBs : Symm B) (hBp : Pos B) (hR : ∀ x, (A + B) (R x) = x) (hR₀ : ∀ x, A (R₀ x) = x)
    (v : E) :
    0 ≤ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ∧ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ≤ ⟪R₀ v, B (R₀ v)⟫ := by
  sorry

/-- **Resolvent norm.** If `⟨x, A x⟩ ≥ Δ‖x‖²` with `Δ > 0`, then `‖R₀ v‖ ≤ ‖v‖/Δ`. -/
theorem resolvent_norm (A R₀ : E →ₗ[ℝ] E) (Δ : ℝ) (hΔ : 0 < Δ)
    (hA : ∀ x, Δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hR₀ : ∀ x, A (R₀ x) = x) (v : E) :
    ‖R₀ v‖ ≤ ‖v‖ / Δ := by
  sorry

/-- **Third-order bound.** If the quadratic form of `B` is at most `V_B` on `R₀ v`, the remainder
is at most `V_B ‖v‖²/Δ²`. -/
theorem third_order_bound (A B R R₀ : E →ₗ[ℝ] E) (hAs : Symm A) (hBs : Symm B) (hBp : Pos B)
    (hR : ∀ x, (A + B) (R x) = x) (hR₀ : ∀ x, A (R₀ x) = x) (Δ VB : ℝ) (hΔ : 0 < Δ)
    (hVB : 0 ≤ VB) (hA : ∀ x, Δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (v : E)
    (hB : ⟪R₀ v, B (R₀ v)⟫ ≤ VB * ‖R₀ v‖ ^ 2) :
    0 ≤ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ∧ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ≤ VB * ‖v‖ ^ 2 / Δ ^ 2 := by
  sorry

end Abstract

/-! ## Number of fast quanta -/

section Quanta

variable {ι : Type*} [Fintype ι]

/-- **A diagonal propagator keeps the number of quanta.** -/
theorem diag_support [DecidableEq ι] (N : ι → ℕ) (k : ℕ) (g v : ι → ℝ)
    (hv : ∀ p, k < N p → v p = 0) : ∀ p, k < N p → (Matrix.diagonal g).mulVec v p = 0 := by
  sorry

/-- **An insertion of degree `s` raises the number of quanta by at most `s`.** -/
theorem shift_support (N : ι → ℕ) (k s : ℕ) (W : Matrix ι ι ℝ) (v : ι → ℝ)
    (hW : ∀ p q, W p q ≠ 0 → N p ≤ N q + s) (hv : ∀ q, k < N q → v q = 0) :
    ∀ p, k + s < N p → W.mulVec v p = 0 := by
  sorry

/-- **Schur test.** The quadratic form of a symmetric matrix with row sums at most `V` is at most
`V‖x‖²`. -/
theorem schur_test (M : Matrix ι ι ℝ) (hM : ∀ p q, M p q = M q p) (V : ℝ)
    (hrow : ∀ p, ∑ q, |M p q| ≤ V) (x : ι → ℝ) :
    ∑ p, x p * ∑ q, M p q * x q ≤ V * ∑ p, x p ^ 2 := by
  sorry

end Quanta

/-! ## The carrier point -/

/-- **Third-order remainder at the carrier point.** With `D = 42` fast oscillators, mode
operators of row sum `x` with `x² ≤ 18` (nine levels per mode, which carry the at most eight
quanta reached by the vectors of the remainder, at fast frequency `ω ≥ 1`), `U ≤ 5·10⁻⁹⁵` and `Δ ≥ 2`, the
single-insertion factor is `ε = V/Δ ≤ 1.6·10⁻⁸⁴`, `V = 6D⁴Ux⁴`, the remainder `V ε²` is at most
`8·10⁻²⁵²`, and the relative remainder `𝔎 (V/U) ε²` is at most `10⁻¹²⁰` for `𝔎 ≤ 10³⁰`. -/
theorem third_order_carrier (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ ≤ 1.6e-84 ∧
    (42 : ℝ) ^ 4 * (6 * U * x ^ 4) * ((42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ^ 2 ≤ 8e-252 ∧
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ^ 2 ≤ 1e-120 := by
  sorry

end QEG.Gravity.PositiveRemainder




namespace QEG.Gravity.FlowContraction

open Finset

section Schur

variable {𝓡 : Type*} [NormedRing 𝓡]

/-- **Resolvent difference.** `G r - G s = G r (A s - A r) G s` when `G r A r = 1` and
`A s G s = 1`. -/
theorem resolvent_difference (Ar As Gr Gs : 𝓡) (h1 : Gr * Ar = 1) (h2 : As * Gs = 1) :
    Gr - Gs = Gr * (As - Ar) * Gs := by
  sorry

/-- **Lipschitz bound of the Schur source.** Let the couplings `r` enter `A`, `B`, `C` with
sensitivities `a`, `b`, `c`, let `‖B‖ ≤ β`, `‖C‖ ≤ γ`, and let `G = A⁻¹` with `‖G‖ ≤ 1/Δ`. Then
`g = B G C` satisfies `‖g r - g s‖ ≤ (b γ/Δ + β a γ/Δ² + β c/Δ) ‖r - s‖`. -/
theorem schur_source_lipschitz {X : Type*} [NormedAddCommGroup X]
    (A B C G : X → 𝓡) (a b c β γ Δ : ℝ) (hΔ : 0 < Δ) (hb0 : 0 ≤ b) (ha0 : 0 ≤ a)
    (hβ0 : 0 ≤ β) (_hγ0 : 0 ≤ γ)
    (hA : ∀ r s, ‖A r - A s‖ ≤ a * ‖r - s‖) (hB : ∀ r s, ‖B r - B s‖ ≤ b * ‖r - s‖)
    (hC : ∀ r s, ‖C r - C s‖ ≤ c * ‖r - s‖)
    (hBn : ∀ r, ‖B r‖ ≤ β) (hCn : ∀ r, ‖C r‖ ≤ γ) (hGn : ∀ r, ‖G r‖ ≤ 1 / Δ)
    (hGA : ∀ r, G r * A r = 1) (hAG : ∀ r, A r * G r = 1) (r s : X) :
    ‖B r * G r * C r - B s * G s * C s‖ ≤
      (b * γ / Δ + β * a * γ / Δ ^ 2 + β * c / Δ) * ‖r - s‖ := by
  sorry

end Schur

section Trajectories

variable {X : Type*} [NormedAddCommGroup X]

/-- **Step map.** If `‖J x - J y‖ ≤ ‖x - y‖/4` and `g` is `L`-Lipschitz, then `r ↦ J r + g r` is
`(1/4 + L)`-Lipschitz. -/
theorem step_lipschitz (J g : X → X) (L : ℝ) (hJ : ∀ x y, ‖J x - J y‖ ≤ (1 / 4) * ‖x - y‖)
    (hg : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖) (x y : X) :
    ‖(J x + g x) - (J y + g y)‖ ≤ (1 / 4 + L) * ‖x - y‖ := by
  sorry

/-- **Contraction of differences.** Two flows `r_{n+1} = T_n r_n`, `r'_{n+1} = T_n r'_n` with step
maps of Lipschitz constant `κ ≥ 0` satisfy `‖r_n - r'_n‖ ≤ κⁿ ‖r₀ - r'₀‖`. -/
theorem trajectory_contraction (T : ℕ → X → X) (κ : ℝ) (hκ : 0 ≤ κ)
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ κ * ‖x - y‖) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = T n (r n)) (hr' : ∀ n, r' (n + 1) = T n (r' n)) (n : ℕ) :
    ‖r n - r' n‖ ≤ κ ^ n * ‖r 0 - r' 0‖ := by
  sorry

/-- **Comparison of flows with different sources.** If `r_{n+1} = J r_n + g_n`,
`r'_{n+1} = J r'_n + g'_n` with `J` linear of norm at most `κ` and `‖g_j - g'_j‖ ≤ d_j`, then
`‖r_n - r'_n‖ ≤ κⁿ‖r₀ - r'₀‖ + Σ_{j<n} κ^{n-1-j} d_j`. -/
theorem trajectory_comparison (J : X → X) (κ : ℝ) (hκ : 0 ≤ κ)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ κ * ‖x - y‖) (g g' : ℕ → X) (d : ℕ → ℝ)
    (hd : ∀ j, ‖g j - g' j‖ ≤ d j) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (n : ℕ) :
    ‖r n - r' n‖ ≤ κ ^ n * ‖r 0 - r' 0‖ + ∑ j ∈ range n, κ ^ (n - 1 - j) * d j := by
  sorry

end Trajectories

/-- **Lipschitz constant at the carrier point.** With retained–fast vertices of norm at most
`β ≤ 2·10⁻⁴⁴`, fast floor `Δ ≥ 1/2` and coupling sensitivities `a, b, c ≤ 10³⁰`, the Lipschitz
constant of the Schur source is below `10⁻¹³`, and the step maps contract with `1/4 + L ≤ 1/2`. -/
theorem source_lipschitz_carrier (a b c β Δ : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1e30) (_hb0 : 0 ≤ b)
    (hb : b ≤ 1e30) (hc0 : 0 ≤ c) (hc : c ≤ 1e30) (hβ0 : 0 ≤ β) (hβ : β ≤ 2e-44)
    (hΔ : 1 / 2 ≤ Δ) :
    b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ ≤ 1e-13 ∧
      1 / 4 + (b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ) ≤ 1 / 2 := by
  sorry

section Fourth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Fourth-order remainder.** If `⟨x, T x⟩ ≥ Δ‖x‖²` for `T = A + B` with inverse `R`, then
`0 ≤ ⟨w, R w⟩ ≤ ‖w‖²/Δ`. With `w = B A⁻¹ v` this is the remainder of the Feshbach operator after
third order, of fourth order in the insertion. -/
theorem fourth_order_remainder (T R : E →ₗ[ℝ] E) (Δ : ℝ) (hΔ : 0 < Δ)
    (hT : ∀ x, Δ * ‖x‖ ^ 2 ≤ ⟪x, T x⟫)
    (hR : ∀ x, T (R x) = x) (w : E) :
    0 ≤ ⟪w, R w⟫ ∧ ⟪w, R w⟫ ≤ ‖w‖ ^ 2 / Δ := by
  sorry

end Fourth

/-- **Fourth-order remainder at the carrier point.** With `‖w‖ ≤ V‖A⁻¹ v‖ ≤ V²/Δ` for a normalized
retained state, `V = 6D⁴Ux⁴`, `D = 42`, `x² ≤ 18`, `U ≤ 5·10⁻⁹⁵`, `Δ ≥ 2`, the remainder is at most
`V⁴/Δ³ = V ε³ ≤ 3.03·10⁻⁸⁵ · (1.6·10⁻⁸⁵)³ < 1.3·10⁻³³⁸`. -/
theorem fourth_order_carrier (U x Δ : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) :
    ((42 : ℝ) ^ 4 * (6 * U * x ^ 4)) ^ 4 / Δ ^ 3 ≤ 3.03e-85 * (1.6e-85) ^ 3 := by
  sorry

end QEG.Gravity.FlowContraction




namespace QEG.Gravity.SelectionLocality

open Finset QEG.Gravity.Alpha QEG.Gravity.Atlas

/-- Quadratic storage of a symmetric matrix. -/
def quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ := ∑ i, ∑ j, f i * M i j * f j

/-- **Additivity over disjoint supports gives a diagonal storage.** -/
theorem additive_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (hsym : ∀ i j, M i j = M j i)
    (hadd : ∀ f g : ι → ℝ, (∀ i, f i = 0 ∨ g i = 0) → quad M (f + g) = quad M f + quad M g)
    (i j : ι) (hij : i ≠ j) : M i j = 0 := by
  sorry

/-- **Ultralocal storage from locality.** An additive quadratic storage with a self-storage
coefficient physical before the cells are distinguished is `c Σ f_i²`. -/
theorem ultralocal_additive (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, M i j = M j i)
    (hadd : ∀ f g : Fin n → ℝ, (∀ i, f i = 0 ∨ g i = 0) → quad M (f + g) = quad M f + quad M g)
    (hphys : QEG.Physical (QEG.initialStage (Fin n)) (fun i => M i i)) (i₀ : Fin n)
    (f : Fin n → ℝ) :
    quad M f = M i₀ i₀ * ∑ i, f i ^ 2 := by
  sorry

/-- **No origin: an endpoint form unchanged by a common shift has zero row sums.** -/
theorem endpoint_shift (K : Matrix Bool Bool ℝ) (hsym : ∀ x y, K x y = K y x)
    (hshift : ∀ (f : Bool → ℝ) (t : ℝ), quad K (fun x => f x + t) = quad K f) :
    ∀ x, K x true + K x false = 0 := by
  sorry

/-- **Endpoint form from exchange invariance and the absence of an origin.** -/
theorem endpoint_from_shift (K : Matrix Bool Bool ℝ) (hsym : ∀ x y, K x y = K y x)
    (hex : ∀ x y, K (!x) (!y) = K x y)
    (hshift : ∀ (f : Bool → ℝ) (t : ℝ), quad K (fun x => f x + t) = quad K f)
    (f : Bool → ℝ) (x : Bool) :
    K.mulVec f x = K true true * (f x - f (!x)) := by
  sorry

/-- **The endpoint exchanges act freely.** A composite of exchanges that is not the identity
moves every cell. -/
theorem flips_free (a b e : Bool) (h : a = true ∨ b = true ∨ e = true) (c : Fin 3 → Bool) :
    flipIf a 2 (flipIf b 1 (flipIf e 0 c)) ≠ c := by
  sorry

/-- **Antipodal pairs of equal weight.** Under unmarked reversal a physical weight on the
increments satisfies `W(-v) = W(v)`. -/
theorem antipodal_weight {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : QEG.Stage (V ≃ₗ[ℝ] V)) (hrev : (QEG.reversal : V ≃ₗ[ℝ] V) ∈ S.Aut)
    (W : V → ℝ) (hW : QEG.Physical S W) (v : V) : W (-v) = W v := by
  sorry

end QEG.Gravity.SelectionLocality




namespace QEG.Gravity.ReturnPositivity

/-- The coefficient `c = 6D⁴x⁴` of the insertion bound `V = cU`, `D = 42`, `x² ≤ 18`. -/
theorem coeff_bound (x : ℝ) (hx : x ^ 2 ≤ 18) :
    0 ≤ (42 : ℝ) ^ 4 * (6 * x ^ 4) ∧ (42 : ℝ) ^ 4 * (6 * x ^ 4) ≤ 6.05e9 := by
  sorry

/-- **Relative remainder for the flow.** `𝔎 (V/U)(V/Δ)³ ≤ 10⁻¹²⁰` for `𝔎 ≤ 10³⁰`. -/
theorem positive_flow_eta (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (hx : x ^ 2 ≤ 18)
    (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 3 ≤ 1e-120 := by
  sorry

/-- **The flow window from the complete remainder.** -/
theorem carrier_flow_positive (U x Δ K η : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) (hη0 : 0 ≤ η)
    (hη : η ≤ K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 3) :
    ∃ M : ℕ, 143 ≤ M ∧ (M : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ M ≤ 11 / 10 := by
  sorry

/-- **Moment shift from the complete remainder.** With `|R| ≤ 𝔎₀ V⁴/Δ³`, `V = cU`, `𝔎₀ ≤ 1`,
`𝒥 ≥ 8.3·10⁻³`, `4.7·10⁻⁹⁵ ≤ U ≤ 5·10⁻⁹⁵`, `Δ ≥ 2`: `|R|/(2𝒥U²) < 2.6·10⁻¹⁴⁹`. -/
theorem positive_moment_carrier (U x Δ J K₀ R : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (hJ : 8.3e-3 ≤ J) (_hK0 : 0 ≤ K₀) (hK : K₀ ≤ 1)
    (hR : |R| ≤ K₀ * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U) ^ 4 / Δ ^ 3) :
    |R| / (2 * J * U ^ 2) < 2.6e-149 := by
  sorry

/-- **Return from the complete remainder.** With `0.0072451868 ≤ z ≤ 0.0072451869`, `q ≥ 11.975`
and `|q' - q| ≤ 2.6·10⁻¹⁴⁹`, `|α⁻¹(q') - α⁻¹(q)| < 2.4·10⁻¹⁵³`. -/
theorem positive_alpha_carrier (z q q' : ℝ) (hz1 : 0.0072451868 ≤ z) (hz2 : z ≤ 0.0072451869)
    (hq : 11.975 ≤ q) (hδ : |q' - q| ≤ 2.6e-149) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 2.4e-153 := by
  sorry

end QEG.Gravity.ReturnPositivity




namespace QEG.Gravity.WindowSuppression

/-- **Linear bound of a power.** `(1 + x)ⁿ ≤ 1 + 2nx` for `x ≥ 0` and `2nx ≤ 1`. -/
theorem pow_le_linear (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : 2 * (n : ℝ) * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + 2 * (n : ℝ) * x := by
  sorry

/-- **Quadratic suppression on the window.** For `0 ≤ L ≤ 10⁻¹³` and `n ≤ 143`,
`(1/4 + L)ⁿ ≤ (1 + 1.2·10⁻¹⁰) · (1/4)ⁿ`. -/
theorem window_quadratic (L : ℝ) (hL0 : 0 ≤ L) (hL : L ≤ 1e-13) (n : ℕ) (hn : n ≤ 143) :
    (1 / 4 + L) ^ n ≤ (1 + 1.2e-10) * (1 / 4) ^ n := by
  sorry

end QEG.Gravity.WindowSuppression




namespace QEG.Gravity.CanonicalBridge

open Real InnerProductSpace Finset

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Signed remainder after second order.** `0 ≤ ⟨v, R₀ v⟩ - ⟨v, R v⟩ ≤ ⟨R₀ v, B R₀ v⟩`. -/
theorem second_order_remainder (A B R R₀ : E →ₗ[ℝ] E)
    (hAs : PositiveRemainder.Symm A) (hAp : PositiveRemainder.Pos A)
    (hBs : PositiveRemainder.Symm B) (hBp : PositiveRemainder.Pos B)
    (hR : ∀ x, (A + B) (R x) = x) (hR' : ∀ x, R ((A + B) x) = x)
    (hR₀ : ∀ x, A (R₀ x) = x) (hR₀' : ∀ x, R₀ (A x) = x) (v : E) :
    0 ≤ ⟪v, R₀ v⟫ - ⟪v, R v⟫ ∧ ⟪v, R₀ v⟫ - ⟪v, R v⟫ ≤ ⟪R₀ v, B (R₀ v)⟫ := by
  sorry

end Abstract

/-! ## The carrier point -/

/-- **Relative remainder after second order.** `𝔎 (V/U)(V/Δ)² ≤ 1.6·10⁻¹³⁰` for `𝔎 ≤ 10³⁰`. -/
theorem second_order_carrier (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (hx : x ^ 2 ≤ 18)
    (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 2 ≤ 1.6e-130 := by
  sorry

/-- **Window from the signed remainder.** -/
theorem carrier_flow_second (U x Δ K η : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30) (hη0 : 0 ≤ η)
    (hη : η ≤ K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧ (M : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ M ≤ 11 / 10 := by
  sorry

/-- **Shift of the Cayley generator.** A remainder `|R| ≤ 𝔎₀ V³/Δ²`, `𝔎₀ ≤ 1`, of the trace
quartic coefficient shifts the generator by `|R|/(2𝒥U²) < 1.7·10⁻⁶⁴`. -/
theorem second_order_moment (U x Δ J K₀ R : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (hJ : 8.3e-3 ≤ J) (_hK0 : 0 ≤ K₀) (hK : K₀ ≤ 1)
    (hR : |R| ≤ K₀ * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U) ^ 3 / Δ ^ 2) :
    |R| / (2 * J * U ^ 2) < 1.7e-64 := by
  sorry

/-- **The closed return under the complete remainder after second order.** -/
theorem second_order_alpha (z q q' : ℝ) (hz1 : 0.0072451868 ≤ z) (hz2 : z ≤ 0.0072451869)
    (hq : 11.975 ≤ q) (hδ : |q' - q| ≤ 1.7e-64) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 1.6e-68 := by
  sorry

/-! ## Extraction of the covariant coefficients -/

section Extraction

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

/-- **The extracted coefficients inherit the Lipschitz bound.** If the generated source is
`L`-Lipschitz and the extraction `E` is linear with `‖E y‖ ≤ 𝔎 ‖y‖`, the covariant
coefficients `E (g r)` are `𝔎 L`-Lipschitz. -/
theorem extraction_lipschitz (E : Y →+ Y) (K L : ℝ) (hK : ∀ y, ‖E y‖ ≤ K * ‖y‖) (hK0 : 0 ≤ K)
    (g : X → Y) (hg : ∀ r s, ‖g r - g s‖ ≤ L * ‖r - s‖) (r s : X) :
    ‖E (g r) - E (g s)‖ ≤ K * L * ‖r - s‖ := by
  sorry

end Extraction

/-- **Lipschitz constant of the covariant coefficients at the carrier point.** With extraction
norm `𝔎 ≤ 10³⁰`, sensitivities to the normalized coefficients at most one, vertices of norm at most
`2·10⁻⁴⁴` and fast floor `Δ ≥ 1/2`, the constant is below `10⁻¹³` and the step contracts with
`1/4 + L ≤ 1/2`. -/
theorem extraction_carrier (K a b c β Δ : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30) (ha0 : 0 ≤ a)
    (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) (hc0 : 0 ≤ c) (hc : c ≤ 1) (hβ0 : 0 ≤ β)
    (hβ : β ≤ 2e-44) (hΔ : 1 / 2 ≤ Δ) :
    K * (b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ) ≤ 1e-13 ∧
      1 / 4 + K * (b * β / Δ + β * a * β / Δ ^ 2 + β * c / Δ) ≤ 1 / 2 := by
  sorry

/-! ## Spatial inversion -/

/-- **The inversion is a symmetry of the cell Laplacian.** On the six faces of the cube, with
faces `2k` and `2k+1` opposite, the Laplacian of the dual octahedron has `4` on the diagonal, `0`
between opposite faces and `-1` between adjacent faces; the inversion exchanges opposite faces and
leaves it invariant. -/
theorem octahedral_inversion (L : Fin 6 → Fin 6 → ℤ)
    (hL : ∀ i j, L i j = if i = j then 4 else if i.val / 2 = j.val / 2 then 0 else -1)
    (σ : Fin 6 → Fin 6) (hσ : ∀ i : Fin 6, (σ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1)
    (i j : Fin 6) : L (σ i) (σ j) = L i j := by
  sorry

/-- **The inversion is an involution without fixed faces.** -/
theorem inversion_involution (σ : Fin 6 → Fin 6)
    (hσ : ∀ i : Fin 6, (σ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1) (i : Fin 6) :
    σ (σ i) = i ∧ σ i ≠ i := by
  sorry

section Ring

variable {𝓡 : Type*} [Ring 𝓡]

/-- **A symmetry of a block commutes with its inverse.** -/
theorem inverse_commute (u A G : 𝓡) (hu : u * A = A * u) (h1 : G * A = 1) (h2 : A * G = 1) :
    u * G = G * u := by
  sorry

/-- **A Feshbach step preserves a reducing symmetry.** If the symmetry commutes with the fast
block and with the two vertices, it commutes with the generated term `B A⁻¹ C`. -/
theorem schur_commute (u A G B C : 𝓡) (hA : u * A = A * u) (hB : u * B = B * u)
    (hC : u * C = C * u) (h1 : G * A = 1) (h2 : A * G = 1) :
    u * (B * G * C) = B * G * C * u := by
  sorry

end Ring

/-! ## The canonical trajectory -/

/-- **Mismatch of the sources at the carrier point.** Two presentations with sources of norm at
most `C B_j² ≤ 4 C B₀²` differ by at most `8 C B₀² < 10⁻⁵⁹` for `C ≤ 10³⁰`, `B₀ ≤ 7·10⁻⁴⁶`. -/
theorem mismatch_carrier (C B₀ : ℝ) (_hC0 : 0 ≤ C) (hC : C ≤ 1e30) (hB0 : 0 ≤ B₀)
    (hB : B₀ ≤ 7e-46) : 2 * (4 * C * B₀ ^ 2) < 1e-59 := by
  sorry

/-- **Geometric sum at contraction one half.** `∑_{j<n} κ^(n-1-j) d ≤ 2 d` for `κ ≤ 1/2`. -/
theorem geometric_half (κ d : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 1 / 2) (hd : 0 ≤ d) (n : ℕ) :
    ∑ j ∈ range n, κ ^ (n - 1 - j) * d ≤ 2 * d := by
  sorry

section Trajectory

variable {X : Type*} [NormedAddCommGroup X]

/-- **Comparison with the canonical trajectory.** If the step maps `T n` are `κ`-Lipschitz and
differ from `T' n` by at most `d n` at every point, the trajectories satisfy
`‖r n - r' n‖ ≤ κⁿ‖r 0 - r' 0‖ + ∑_{j<n} κ^(n-1-j) d j`. -/
theorem trajectory_step (T T' : ℕ → X → X) (κ : ℝ) (hκ : 0 ≤ κ)
    (hT : ∀ n x y, ‖T n x - T n y‖ ≤ κ * ‖x - y‖) (d : ℕ → ℝ)
    (hd : ∀ n x, ‖T n x - T' n x‖ ≤ d n) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = T n (r n)) (hr' : ∀ n, r' (n + 1) = T' n (r' n)) (n : ℕ) :
    ‖r n - r' n‖ ≤ κ ^ n * ‖r 0 - r' 0‖ + ∑ j ∈ range n, κ ^ (n - 1 - j) * d j := by
  sorry

end Trajectory

end QEG.Gravity.CanonicalBridge




namespace QEG.Gravity.DirectStability

open Finset

/-- **Geometric sum at contraction one quarter.** -/
theorem geometric_quarter (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - 1 - j) ≤ 4 / 3 := by
  sorry

section Comparison

variable {X : Type*} [NormedAddCommGroup X]

/-- **Direct comparison of two presentations.** With `J` of Lipschitz constant `1/4` and
sources of norm at most `γ`, `‖r n - r' n‖ ≤ (1/4)ⁿ ‖r 0 - r' 0‖ + (4/3)(2γ)`. -/
theorem direct_comparison (J : X → X) (hJ : ∀ x y, ‖J x - J y‖ ≤ (1 / 4) * ‖x - y‖)
    (g g' : ℕ → X) (γ : ℝ) (hg : ∀ j, ‖g j‖ ≤ γ) (hg' : ∀ j, ‖g' j‖ ≤ γ) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (n : ℕ) :
    ‖r n - r' n‖ ≤ (1 / 4) ^ n * ‖r 0 - r' 0‖ + 4 / 3 * (2 * γ) := by
  sorry

end Comparison

/-- **Residual at the carrier point.** `(4/3)·2·(4 C B₀²) < 5.3·10⁻⁶⁰` for `C ≤ 10³⁰`,
`B₀ ≤ 7·10⁻⁴⁶`. -/
theorem direct_carrier (C B₀ : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 1e30) (hB0 : 0 ≤ B₀)
    (hB : B₀ ≤ 7e-46) : 4 / 3 * (2 * (4 * C * B₀ ^ 2)) < 5.3e-60 := by
  sorry

section Canonical

variable {X : Type*} [NormedAddCommGroup X]

/-- **Size of the canonical trajectory.** With `J 0 = 0`, `J` of Lipschitz constant `1/4`,
`r 0 = 0` and sources of norm at most `γ`, every `‖r n‖ ≤ (4/3) γ`. -/
theorem canonical_size (J : X → X) (hJ : ∀ x y, ‖J x - J y‖ ≤ (1 / 4) * ‖x - y‖)
    (hJ0 : J 0 = 0) (g : ℕ → X) (γ : ℝ) (hg : ∀ j, ‖g j‖ ≤ γ) (r : ℕ → X) (hr0 : r 0 = 0)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (n : ℕ) : ‖r n‖ ≤ 4 / 3 * γ := by
  sorry

end Canonical

/-- **Canonical coefficients at the carrier point.** `(4/3)(4 C B₀²) < 2.7·10⁻⁶⁰` for
`C ≤ 10³⁰`, `B₀ ≤ 7·10⁻⁴⁶`. -/
theorem canonical_carrier (C B₀ : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 1e30) (hB0 : 0 ≤ B₀)
    (hB : B₀ ≤ 7e-46) : 4 / 3 * (4 * C * B₀ ^ 2) < 2.7e-60 := by
  sorry

section Ring

variable {𝓡 : Type*} [Ring 𝓡]

/-- **The block projector carries the symmetry to the blocks.** If `u` commutes with the
Hamiltonian `H` and with the retained projector `P`, it commutes with the fast block
`(1-P) H (1-P)` and with the vertices `P H (1-P)` and `(1-P) H P`. -/
theorem block_commute (u H P : 𝓡) (hH : u * H = H * u) (hP : u * P = P * u) :
    u * ((1 - P) * H * (1 - P)) = (1 - P) * H * (1 - P) * u ∧
      u * (P * H * (1 - P)) = P * H * (1 - P) * u ∧
      u * ((1 - P) * H * P) = (1 - P) * H * P * u := by
  sorry

end Ring

end QEG.Gravity.DirectStability

namespace QEG.Gravity.CoeffSource

/-- **Coefficient-level mixing at the carrier point.** With the dressed fast vacuum the largest
vacuum norm of a fast factor is that of the cubic factor: `𝒦_q γ Y₃/√8 ≤ 1.72·10⁻⁹³`. -/
theorem beta0_range (γ K Y3 : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 5.228e-96) (_hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) (hY0 : 0 ≤ Y3) (hY : Y3 ≤ 103.1) :
    K * γ * (Y3 / Real.sqrt 8) ≤ 1.72e-93 := by
  sorry

/-- **The constant of the generated coefficients.** For a fast gap `Δ ≥ 1 - 10⁻²⁰` and an
order `j ≤ 3` of the imaginary-time expansion (Leibniz weight `4^j`, six factorizations),
`6·4^j/Δ^{2j+1} ≤ 384.0001`; with the orders three to six below `10⁻²⁶` the constant is
`C_g = 385`. -/
theorem coeff_constant (Δ : ℝ) (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (j : ℕ) (hj : j ≤ 3) :
    6 * 4 ^ j / Δ ^ (2 * j + 1) ≤ 384.0001 ∧ (384.0001 : ℝ) + 1 / 10 ^ 26 ≤ 385 := by
  sorry

/-- **Carrier-point bounds with `C_g = 385`.** For `β₀ ≤ 1.72·10⁻⁹³`:
`(16/3)·385·β₀² < 6.1·10⁻¹⁸³`, `(32/3)·385·β₀² < 1.3·10⁻¹⁸²` and `8·385·β₀² < 6.5·10⁻⁵²`. -/
theorem canonical_coeff_carrier (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) :
    16 / 3 * 385 * β ^ 2 < 6.1e-183 ∧ 32 / 3 * 385 * β ^ 2 < 1.3e-182 ∧
      8 * 385 * β ^ 2 < 6.5e-52 := by
  sorry

/-- **Relative change of the quartics and the scale window.** With `C_g = 385`, `ϑ = 11/10`,
`β₀ ≤ 1.72·10⁻⁹³` and least initial quartic `γ₄ ≥ 5.227·10⁻⁹⁶`, the second-order change
`δ = 2 C_g ϑ² β₀²/γ₄ < 5.3·10⁻⁸⁸` and the change of orders three to six
`χ = 2 ϑ² β₀² 10⁻²⁶/γ₄ < 1.4·10⁻¹¹⁶`; the window holds for every `N ≤ 10⁸⁵`. -/
theorem drift_window (β γ : ℝ) (N : ℕ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93)
    (hγ : 5.227e-96 ≤ γ) (hN : N ≤ 10 ^ 85) :
    2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ < 5.3e-88 ∧
      2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ < 1.4e-116 ∧
      ((N : ℝ) + 1) * (2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ +
        2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ) ≤ 1 / 2 ∧
      (1 + (2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ +
        2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ)) ^ (N + 1) ≤ 11 / 10 := by
  sorry

/-- **Two-sided quartic relation.** If every step changes a positive quartic by a relative
amount at most `η` in either direction and `n η ≤ 1/2`, then `λ₀/2 ≤ λₙ ≤ (1+η)ⁿ λ₀`. -/
theorem quartic_two_sided (lam : ℕ → ℝ) (η : ℝ) (n : ℕ) (hη : 0 ≤ η) (h0 : 0 < lam 0)
    (hlo : ∀ k, lam k * (1 - η) ≤ lam (k + 1)) (hhi : ∀ k, lam (k + 1) ≤ lam k * (1 + η))
    (hn : (n : ℝ) * η ≤ 1 / 2) :
    lam 0 / 2 ≤ lam n ∧ lam n ≤ (1 + η) ^ n * lam 0 := by
  sorry

/-- **Coefficient-level mixing under the window.** `β_n = 𝒦_q κₙ⁺ c` with `κₙ⁺ ≤ ϑ γ₄` obeys
`β_n ≤ ϑ β₀`. -/
theorem beta_window (K c γ κ ϑ : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hκ : κ ≤ ϑ * γ) :
    K * κ * c ≤ ϑ * (K * γ * c) := by
  sorry

end QEG.Gravity.CoeffSource
