module

public import Mathlib

/-!
# Paper IV: matrix functions and the finite spectral kit

* Spectral determinant of the matrix exponential: `det_exp_symm` (`det e^A = e^{tr A}` for
  symmetric `A`), `det_one_add_smul_eig`.
* Affine compression and the isochoric exponential path (Supplement): `exp_path_isochoric`,
  `affine_strict_compression`, `exp_affine_paths` (same tangent, second-order gap `S A² S`).
* Second-order eigenvalue coefficient with spectral-gap denominators (Supplement):
  `second_order_eigenvalue`, `lowest_mode_mixing_sign`, `half_slope`.
* Complete isotropic scalar invariants (main text): `tf_invariants`, `power_sums_of_invariants`,
  `newton_three`, `eigen_multiset`, `reversal_invariants`, `volume_invariant`, `symmetric_factor`,
  `factor_through_invariants`.
* Longitudinal projector identity, frequency slope (Supplement): `projector_slope`.
* Affine scalar-port curvature, positivity on symmetric variations (Supplement):
  `affine_port_positive`.
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace QEG.PaperIV

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `det e^A = e^{tr A}` for a symmetric real matrix (spectral theorem). -/
theorem det_exp_symm (A : Matrix n n ℝ) (hA : A.IsHermitian) :
    (NormedSpace.exp A).det = Real.exp A.trace := by
  have hs0 := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hs0
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hUu : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUu' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUu
  have hdet : U.det * (star U).det = 1 := by rw [← det_mul, hUu', det_one]
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_exists_inv.mpr ⟨_, hdet⟩)
  set d : n → ℝ := RCLike.ofReal ∘ hA.eigenvalues with hd
  have hs : A = U * diagonal d * U⁻¹ := by rw [hinv]; exact hs0
  rw [hs, Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal, det_mul, det_mul, det_diagonal,
    trace_mul_cycle, hinv, hUu, one_mul, trace_diagonal, Real.exp_sum]
  rw [mul_comm, ← mul_assoc, mul_comm (star U).det, hdet, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]


/-- Isochoric exponential path: `det (S e^{tA} S) = det (S S)` for traceless symmetric `A`. -/
theorem exp_path_isochoric (A S : Matrix n n ℝ) (hA : A.IsHermitian) (htr : A.trace = 0) (t : ℝ) :
    (S * NormedSpace.exp (t • A) * S).det = (S * S).det := by
  have hH : (t • A).IsHermitian := by
    unfold Matrix.IsHermitian at *; rw [conjTranspose_smul, hA]; simp
  rw [det_mul, det_mul, det_exp_symm _ hH, trace_smul, htr, smul_zero, Real.exp_zero, mul_one, det_mul]

/-- Spectral form of `det (1 + tA)`. -/
lemma det_one_add_smul_eig (A : Matrix n n ℝ) (hA : A.IsHermitian) (t : ℝ) :
    (1 + t • A).det = ∏ i, (1 + t * hA.eigenvalues i) := by
  have hs0 := hA.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at hs0
  set U : Matrix n n ℝ := (hA.eigenvectorUnitary : Matrix n n ℝ) with hU
  have hUu' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hdet : U.det * (star U).det = 1 := by rw [← det_mul, hUu', det_one]
  set d : n → ℝ := RCLike.ofReal ∘ hA.eigenvalues with hd
  have : 1 + t • A = U * diagonal (fun i => 1 + t * d i) * star U := by
    rw [hs0]
    have : diagonal (fun i => 1 + t * d i) = 1 + t • diagonal d := by
      ext i j; by_cases h : i = j <;> simp [diagonal, h]
    rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUu', Matrix.mul_smul, Matrix.smul_mul]
  rw [this, det_mul, det_mul, det_diagonal, mul_comm, ← mul_assoc, mul_comm (star U).det, hdet, one_mul]
  rfl

/-- Strict affine compression: for a nonzero traceless symmetric `A` and `t ≠ 0` on the
interval where `1 + tA` is positive definite, `det (1 + tA) < 1`, i.e. `I₁` strictly drops. -/
theorem affine_strict_compression (A : Matrix n n ℝ) (hA : A.IsHermitian) (htr : A.trace = 0)
    (hA0 : A ≠ 0) {t : ℝ} (ht : t ≠ 0) (hpos : (1 + t • A).PosDef) :
    (1 + t • A).det < 1 := by
  set ev := hA.eigenvalues
  have hpos' : ∀ i, 0 < 1 + t * ev i := by
    intro i
    set v := hA.eigenvectorBasis i
    have hv0 : (⇑v : n → ℝ) ≠ 0 := by
      intro h; apply (hA.eigenvectorBasis).orthonormal.ne_zero i
      exact (WithLp.ofLp_injective (p := 2)) (by simpa using h)
    have hv := hpos.dotProduct_mulVec_pos hv0
    have hmv : (1 + t • A) *ᵥ ⇑v = (1 + t * ev i) • ⇑v := by
      rw [add_mulVec, one_mulVec, smul_mulVec, hA.mulVec_eigenvectorBasis, smul_smul, add_smul,
        one_smul]
    rw [hmv, dotProduct_smul, smul_eq_mul] at hv
    have hc : 0 ≤ star (⇑v : n → ℝ) ⬝ᵥ ⇑v := dotProduct_star_self_nonneg _
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hv with h | h
    · exact h.1
    · exact absurd h.2 (not_lt.mpr hc)
  have hsum : ∑ i, ev i = 0 := by
    have := hA.trace_eq_sum_eigenvalues; simpa [htr] using this.symm
  have hne : ∃ i, ev i ≠ 0 := by
    by_contra h; push Not at h; apply hA0
    have hs0 := hA.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply] at hs0
    rw [hs0]; have : (RCLike.ofReal ∘ hA.eigenvalues : n → ℝ) = 0 := by funext i; simpa using h i
    rw [this]; simp
  rw [det_one_add_smul_eig A hA t]
  obtain ⟨j, hj⟩ := hne
  have hlog : ∑ i, Real.log (1 + t * ev i) < ∑ i, t * ev i := by
    apply Finset.sum_lt_sum
    · intro i _; have := Real.log_le_sub_one_of_pos (hpos' i); linarith
    · refine ⟨j, Finset.mem_univ _, ?_⟩
      have := Real.log_lt_sub_one_of_pos (hpos' j) (by
        intro h; apply hj; have : t * ev j = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h'; exact absurd h' ht; exact h')
      linarith
  rw [← Finset.mul_sum, hsum, mul_zero] at hlog
  rw [← Real.exp_log (Finset.prod_pos fun i _ => hpos' i), Real.log_prod (fun i _ => (hpos' i).ne')]
  calc Real.exp (∑ i, Real.log (1 + t * ev i)) < Real.exp 0 := Real.exp_lt_exp.mpr hlog
    _ = 1 := Real.exp_zero


/-- Same tangent and the second-order gap `S A² S` between the exponential and the affine paths. -/
theorem exp_affine_paths (A S : Matrix n n ℝ) :
    HasDerivAt (fun t : ℝ => S * NormedSpace.exp (t • A) * S) (S * A * S) 0 ∧
    HasDerivAt (fun t : ℝ => S * (NormedSpace.exp (t • A) * A) * S) (S * (A * A) * S) 0 ∧
    HasDerivAt (fun t : ℝ => S * (1 + t • A) * S) (S * A * S) 0 ∧
    HasDerivAt (fun _ : ℝ => S * A * S) 0 0 := by
  let _ := Matrix.linftyOpNormedRing (n := n) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := n) (R := ℝ) (α := ℝ)
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0:ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  refine ⟨?_, ?_, ?_, hasDerivAt_const _ _⟩
  · exact (h1.const_mul S).mul_const S
  · have h2 := ((h1.mul_const A).const_mul S).mul_const S
    exact h2
  · have h3 : HasDerivAt (fun t : ℝ => (1 : Matrix n n ℝ) + t • A) A 0 := by
      have := ((hasDerivAt_id (0:ℝ)).smul_const A).const_add (1 : Matrix n n ℝ)
      rw [one_smul] at this; exact this
    exact (h3.const_mul S).mul_const S


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- Second-order Rayleigh–Schrödinger coefficient (finite dimension, `M = 1`). -/
theorem second_order_eigenvalue (K₀ V₁ V₂ : E →ₗ[ℝ] E) (hK : K₀.IsSymmetric)
    (b : OrthonormalBasis ι ℝ E) (ev : ι → ℝ) (hb : ∀ i, K₀ (b i) = ev i • b i) (i₀ : ι)
    (hsimple : ∀ i, i ≠ i₀ → ev i ≠ ev i₀)
    (u₁ u₂ : E) (l₁ l₂ : ℝ)
    (h1 : V₁ (b i₀) + K₀ u₁ = l₁ • b i₀ + ev i₀ • u₁)
    (h2 : V₂ (b i₀) + V₁ u₁ + K₀ u₂ = l₂ • b i₀ + l₁ • u₁ + ev i₀ • u₂)
    (hV₁ : V₁.IsSymmetric) (horth : ⟪b i₀, u₁⟫_ℝ = 0) :
    l₂ = ⟪b i₀, V₂ (b i₀)⟫_ℝ +
      ∑ i ∈ Finset.univ.erase i₀, ⟪b i, V₁ (b i₀)⟫_ℝ ^ 2 / (ev i₀ - ev i) := by
  set u₀ := b i₀
  have hn : ⟪u₀, u₀⟫_ℝ = 1 := by simp [u₀]
  -- pair the second-order equation with u₀
  have e2 := congrArg (fun x => ⟪u₀, x⟫_ℝ) h2
  simp only [inner_add_right, inner_smul_right] at e2
  have hKu₂ : ⟪u₀, K₀ u₂⟫_ℝ = ev i₀ * ⟪u₀, u₂⟫_ℝ := by
    rw [← hK, hb, inner_smul_left]; simp [u₀]
  rw [hKu₂, hn, horth] at e2
  have hl₂ : l₂ = ⟪u₀, V₂ u₀⟫_ℝ + ⟪u₀, V₁ u₁⟫_ℝ := by linarith
  -- coefficients of u₁ from the first-order equation
  have hc : ∀ i, i ≠ i₀ → ⟪b i, u₁⟫_ℝ = ⟪b i, V₁ u₀⟫_ℝ / (ev i₀ - ev i) := by
    intro i hi
    have e1 := congrArg (fun x => ⟪b i, x⟫_ℝ) h1
    simp only [inner_add_right, inner_smul_right] at e1
    have hKu : ⟪b i, K₀ u₁⟫_ℝ = ev i * ⟪b i, u₁⟫_ℝ := by
      rw [← hK, hb, inner_smul_left]; simp
    have h0 : ⟪b i, u₀⟫_ℝ = 0 := by
      simp [u₀, hi]
    rw [hKu, h0, mul_zero] at e1
    have hd : ev i₀ - ev i ≠ 0 := sub_ne_zero.mpr (hsimple i hi).symm
    field_simp; linarith
  rw [hl₂, ← hV₁, ← b.sum_inner_mul_inner (V₁ u₀) u₁, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)
]
  have h0 : ⟪b i₀, u₁⟫_ℝ = 0 := horth
  rw [h0, mul_zero, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc i (Finset.ne_of_mem_erase hi), real_inner_comm]; ring

/-- For the lowest mode every mixing term is nonpositive: `λ₂ ≤ ⟨u₀, V₂ u₀⟩`. -/
theorem lowest_mode_mixing_sign (b : ι → ℝ) (ev : ι → ℝ) (i₀ : ι)
    (hlow : ∀ i, i ≠ i₀ → ev i₀ < ev i) :
    ∑ i ∈ Finset.univ.erase i₀, b i ^ 2 / (ev i₀ - ev i) ≤ 0 := by
  apply Finset.sum_nonpos
  intro i hi
  exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [hlow i (Finset.ne_of_mem_erase hi)])

/-- Half-slope of the square root: a relative stiffness derivative `8/5` with vanishing rate
derivative gives the frequency slope `4/5`. -/
theorem half_slope : (1 / 2 : ℝ) * (8 / 5) = 4 / 5 := by norm_num


/-- Trace-free invariants in terms of power sums: `I₂ = p₂ - p₁²/3`, `I₃ = p₃ - p₁p₂ + 2p₁³/9`. -/
theorem tf_invariants (E : Matrix (Fin 3) (Fin 3) ℝ) :
    let F := E - (E.trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    (F * F).trace = (E * E).trace - E.trace ^ 2 / 3 ∧
    (F * F * F).trace = (E * E * E).trace - E.trace * (E * E).trace + 2 * E.trace ^ 3 / 9 := by
  intro F
  simp only [F, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.diag]
  simp
  constructor <;> ring

/-- The invariants determine the power sums back: the change `(p₁,p₂,p₃) ↔ (I₁,I₂,I₃)` is a
polynomial bijection. -/
theorem power_sums_of_invariants (p1 p2 p3 : ℝ) :
    let I1 := p1
    let I2 := p2 - p1 ^ 2 / 3
    let I3 := p3 - p1 * p2 + 2 * p1 ^ 3 / 9
    p1 = I1 ∧ p2 = I2 + I1 ^ 2 / 3 ∧ p3 = I3 + I1 * (I2 + I1 ^ 2 / 3) - 2 * I1 ^ 3 / 9 := by
  intro I1 I2 I3
  refine ⟨rfl, by simp only [I1, I2]; ring, by simp only [I1, I2, I3]; ring⟩

/-- Newton's identities in three variables: equal power sums give equal characteristic
polynomials, hence the same multiset of eigenvalues. -/
theorem newton_three {a b c a' b' c' : ℝ}
    (h1 : a + b + c = a' + b' + c') (h2 : a ^ 2 + b ^ 2 + c ^ 2 = a' ^ 2 + b' ^ 2 + c' ^ 2)
    (h3 : a ^ 3 + b ^ 3 + c ^ 3 = a' ^ 3 + b' ^ 3 + c' ^ 3) :
    ∀ x : ℝ, (x - a) * (x - b) * (x - c) = (x - a') * (x - b') * (x - c') := by
  intro x
  have e2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a' := by
    have k1 : 2 * (a * b + b * c + c * a) = (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    have k2 : 2 * (a' * b' + b' * c' + c' * a') = (a' + b' + c') ^ 2 - (a' ^ 2 + b' ^ 2 + c' ^ 2) := by
      ring
    rw [h1, h2] at k1; linarith
  have e3 : a * b * c = a' * b' * c' := by
    have : 3 * (a * b * c) = 3 * (a' * b' * c') := by
      have k : ∀ u v w : ℝ, 3 * (u * v * w) = u ^ 3 + v ^ 3 + w ^ 3 -
          (u + v + w) * (u ^ 2 + v ^ 2 + w ^ 2) + (u + v + w) * (u * v + v * w + w * u) := by
        intros; ring
      rw [k, k, h1, h2, h3, e2]
    linarith
  have hx : ∀ u v w : ℝ, (x - u) * (x - v) * (x - w) =
      x ^ 3 - (u + v + w) * x ^ 2 + (u * v + v * w + w * u) * x - u * v * w := by intros; ring
  rw [hx, hx, h1, e2, e3]

/-- Equal invariants force a permutation of the eigenvalues; hence a permutation-symmetric scalar
of the eigenvalue triple is a function of `(I₁, I₂, I₃)`. -/
theorem eigen_multiset {a b c a' b' c' : ℝ}
    (h1 : a + b + c = a' + b' + c') (h2 : a ^ 2 + b ^ 2 + c ^ 2 = a' ^ 2 + b' ^ 2 + c' ^ 2)
    (h3 : a ^ 3 + b ^ 3 + c ^ 3 = a' ^ 3 + b' ^ 3 + c' ^ 3) :
    (a = a' ∨ a = b' ∨ a = c') ∧ (a' = a ∨ a' = b ∨ a' = c) := by
  have hp := newton_three h1 h2 h3
  constructor
  · have := hp a; simp at this
    rcases this with ((h | h) | h) <;> [left; (right; left); (right; right)] <;> linarith
  · have := (hp a').symm; simp at this
    rcases this with ((h | h) | h) <;> [left; (right; left); (right; right)] <;> linarith

/-- Reversal acts as `(I₁, I₂, I₃) ↦ (-I₁, I₂, -I₃)` under `E ↦ -O E Oᵀ` with `O` orthogonal. -/
theorem reversal_invariants (E O : Matrix (Fin 3) (Fin 3) ℝ) (hO : Oᵀ * O = 1) :
    let E' := -(O * E * Oᵀ)
    E'.trace = -E.trace ∧ (E' * E').trace = (E * E).trace ∧
    (E' * E' * E').trace = -(E * E * E).trace := by
  intro E'
  have hc : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, (O * M * Oᵀ).trace = M.trace := by
    intro M; rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hO, Matrix.mul_one]
  have hm : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, (O * X * Oᵀ) * (O * Y * Oᵀ) = O * (X * Y) * Oᵀ := by
    intro X Y
    rw [show O * X * Oᵀ * (O * Y * Oᵀ) = O * X * (Oᵀ * O) * Y * Oᵀ by simp only [Matrix.mul_assoc],
      hO, Matrix.mul_one, Matrix.mul_assoc O X Y]
  have m2 := hm E E
  have m3 : (O * E * Oᵀ) * (O * E * Oᵀ) * (O * E * Oᵀ) = O * (E * E * E) * Oᵀ := by
    rw [hm, hm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [E', trace_neg, hc]
  · simp only [E', neg_mul_neg]; rw [m2, hc]
  · have : E' * E' * E' = -(O * (E * E * E) * Oᵀ) := by
      simp only [E']; rw [neg_mul_neg, mul_neg, m3]
    rw [this, trace_neg, hc]

/-- `I₁ = tr E = log det R` for `R = e^E`, and `2 log (dμ_G/dμ_Ḡ) = log det R` for volumes
proportional to `√det`. -/
theorem volume_invariant {k : Type*} [Fintype k] [DecidableEq k] (E : Matrix k k ℝ)
    (hE : E.IsHermitian) {dG dGb : ℝ} (h1 : 0 < dG) (h2 : 0 < dGb) :
    Real.log (NormedSpace.exp E).det = E.trace ∧
    2 * Real.log (√dG / √dGb) = Real.log (dG / dGb) := by
  refine ⟨by rw [det_exp_symm E hE, Real.log_exp], ?_⟩
  rw [← Real.sqrt_div h1.le, Real.log_sqrt (div_pos h1 h2).le]; ring


lemma two_var_roots {b c b' c' : ℝ} (h1 : b + c = b' + c') (h2 : b ^ 2 + c ^ 2 = b' ^ 2 + c' ^ 2) :
    (b = b' ∧ c = c') ∨ (b = c' ∧ c = b') := by
  have hp : b * c = b' * c' := by
    have k1 : 2 * (b * c) = (b + c) ^ 2 - (b ^ 2 + c ^ 2) := by ring
    have k2 : 2 * (b' * c') = (b' + c') ^ 2 - (b' ^ 2 + c' ^ 2) := by ring
    rw [h1, h2] at k1; linarith
  have : (b - b') * (b - c') = 0 := by
    have : (b - b') * (b - c') = b ^ 2 - b * (b' + c') + b' * c' := by ring
    rw [this, ← h1, ← hp]; ring
  rcases mul_eq_zero.mp this with h | h
  · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- A permutation-symmetric scalar of the eigenvalue triple takes equal values on triples with equal
power sums, hence factors through `(I₁, I₂, I₃)`. -/
theorem symmetric_factor (f : ℝ → ℝ → ℝ → ℝ) (hs12 : ∀ x y z, f x y z = f y x z)
    (hs23 : ∀ x y z, f x y z = f x z y) {a b c a' b' c' : ℝ}
    (h1 : a + b + c = a' + b' + c') (h2 : a ^ 2 + b ^ 2 + c ^ 2 = a' ^ 2 + b' ^ 2 + c' ^ 2)
    (h3 : a ^ 3 + b ^ 3 + c ^ 3 = a' ^ 3 + b' ^ 3 + c' ^ 3) : f a b c = f a' b' c' := by
  have e2 : a * b + b * c + c * a = a' * b' + b' * c' + c' * a' := by
    have k1 : 2 * (a * b + b * c + c * a) = (a + b + c) ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2) := by ring
    have k2 : 2 * (a' * b' + b' * c' + c' * a') = (a' + b' + c') ^ 2 - (a' ^ 2 + b' ^ 2 + c' ^ 2) := by
      ring
    rw [h1, h2] at k1; linarith
  have e3 : a * b * c = a' * b' * c' := by
    have k : ∀ u v w : ℝ, 3 * (u * v * w) = u ^ 3 + v ^ 3 + w ^ 3 -
        (u + v + w) * (u ^ 2 + v ^ 2 + w ^ 2) + (u + v + w) * (u * v + v * w + w * u) := by
      intros; ring
    have := k a b c; rw [h1, h2, h3, e2, ← k] at this; linarith
  -- a is a root of the primed cubic
  have hroot : (a - a') * (a - b') * (a - c') = 0 := by
    have : (a - a') * (a - b') * (a - c') = a ^ 3 - (a' + b' + c') * a ^ 2 +
        (a' * b' + b' * c' + c' * a') * a - a' * b' * c' := by ring
    rw [this, ← h1, ← e2, ← e3]; ring
  rcases mul_eq_zero.mp hroot with h | h
  · rcases mul_eq_zero.mp h with h | h
    · have ha : a = a' := by linarith
      subst ha
      rcases two_var_roots (b := b) (c := c) (b' := b') (c' := c') (by linarith) (by nlinarith) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hs23 _ _ _
    · have ha : a = b' := by linarith
      subst ha
      rw [hs12 a' a c']
      rcases two_var_roots (b := b) (c := c) (b' := a') (c' := c') (by linarith) (by nlinarith) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact hs23 _ _ _
  · have ha : a = c' := by linarith
    subst ha
    rw [hs23 a' b' a, hs12 a' a b']
    rcases two_var_roots (b := b) (c := c) (b' := a') (c' := b') (by linarith) (by nlinarith) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hs23 _ _ _

/-- Factorization through the invariants: there is `F` with `f a b c = F (I₁, I₂, I₃)`. -/
theorem factor_through_invariants (f : ℝ → ℝ → ℝ → ℝ) (hs12 : ∀ x y z, f x y z = f y x z)
    (hs23 : ∀ x y z, f x y z = f x z y) :
    ∃ F : ℝ × ℝ × ℝ → ℝ, ∀ a b c, f a b c =
      F (a + b + c, (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 / 3,
        (a ^ 3 + b ^ 3 + c ^ 3) - (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) + 2 * (a + b + c) ^ 3 / 9) := by
  classical
  let I : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t =>
    (t.1 + t.2.1 + t.2.2, (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) - (t.1 + t.2.1 + t.2.2) ^ 2 / 3,
      (t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3) - (t.1 + t.2.1 + t.2.2) * (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) +
        2 * (t.1 + t.2.1 + t.2.2) ^ 3 / 9)
  refine ⟨fun J => if h : ∃ t, I t = J then f h.choose.1 h.choose.2.1 h.choose.2.2 else 0, ?_⟩
  intro a b c
  have hex : ∃ t, I t = I (a, b, c) := ⟨_, rfl⟩
  show f a b c = (if h : ∃ t, I t = I (a, b, c) then f h.choose.1 h.choose.2.1 h.choose.2.2 else 0)
  rw [dif_pos hex]
  have hspec := hex.choose_spec
  set t := hex.choose
  simp only [I, Prod.mk.injEq] at hspec
  obtain ⟨p1, p2, p3⟩ := hspec
  have q2 : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by rw [p1] at p2; linarith
  have q3 : t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 := by
    rw [p1, q2] at p3; linarith
  exact (symmetric_factor f hs12 hs23 p1.symm q2.symm q3.symm)


/-- Longitudinal projector identity, frequency slope: with `H₀^{1/2} ψ = s ψ`, `K_Σ'(0) = -2/5 + 2P`
and a residual `r = ⟨ψ,(R₀' - λ₀N₀')ψ⟩`, the logarithmic slope is `-1/5 + ‖Pψ‖² + r/(2λ₀)`; the
quotient has slope `4/5` iff `‖Pψ‖² + r/(2λ₀) = 1`, and with `r = 0` iff `Pψ = ψ`. -/
theorem projector_slope (T P : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (hP : P.IsSymmetric)
    (hP2 : ∀ x, P (P x) = P x) (ψ : E) (hψ : ‖ψ‖ = 1) {s r : ℝ} (hs : 0 < s)
    (hTψ : T ψ = s • ψ) :
    let Kp : E → E := fun x => (-(2 / 5 : ℝ)) • x + (2 : ℝ) • P x
    let slope := (⟪ψ, T (Kp (T ψ))⟫_ℝ + r) / (2 * s ^ 2)
    slope = -1 / 5 + ‖P ψ‖ ^ 2 + r / (2 * s ^ 2) ∧
    (slope = 4 / 5 ↔ ‖P ψ‖ ^ 2 + r / (2 * s ^ 2) = 1) ∧
    (r = 0 → (slope = 4 / 5 ↔ P ψ = ψ)) := by
  intro Kp slope
  have hn : ⟪ψ, ψ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hψ]; norm_num
  have hPP : ⟪ψ, P ψ⟫_ℝ = ‖P ψ‖ ^ 2 := by
    rw [← hP2 ψ, ← hP, hP2, real_inner_self_eq_norm_sq]
  have hmain : ⟪ψ, T (Kp (T ψ))⟫_ℝ = s ^ 2 * (-(2 / 5) + 2 * ‖P ψ‖ ^ 2) := by
    rw [← hT, hTψ]
    simp only [Kp, hTψ, map_smul, inner_smul_left, inner_smul_right, inner_add_right, hn, hPP]
    simp; ring
  have h1 : slope = -1 / 5 + ‖P ψ‖ ^ 2 + r / (2 * s ^ 2) := by
    simp only [slope]; rw [hmain]; field_simp
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]; constructor <;> intro h <;> linarith
  · intro hr
    rw [h1, hr, zero_div, add_zero]
    have hpy : ‖ψ‖ ^ 2 = ‖P ψ‖ ^ 2 + ‖ψ - P ψ‖ ^ 2 := by
      have horth : ⟪P ψ, ψ - P ψ⟫_ℝ = 0 := by
        rw [inner_sub_right, hP ψ ψ, hP ψ (P ψ), hP2, sub_self]
      have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P ψ) (ψ - P ψ) horth
      rw [add_sub_cancel] at this
      rw [sq, sq, sq]; exact this
    rw [hψ] at hpy
    constructor
    · intro h
      have : ‖ψ - P ψ‖ ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      rw [norm_eq_zero, sub_eq_zero] at this; exact this.symm
    · intro h; rw [h, hψ]; norm_num

/-- Affine scalar-port curvature: for `f'' > 0`, `-f' > 0`, an invertible symmetric whitening `S`
(`S² = G⁻¹`) and a nonzero symmetric variation `h`, the Hessian form
`f'' (tr(S h S))² - f' tr((S h S)²)` is positive. -/
theorem affine_port_positive {n : Type*} [Fintype n] [DecidableEq n] (S h : Matrix n n ℝ)
    (hS : Sᵀ = S) (hSi : IsUnit S.det) (hh : hᵀ = h) (h0 : h ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : 0 < a * (S * h * S).trace ^ 2 + b * ((S * h * S) * (S * h * S)).trace := by
  set M := S * h * S
  have hM : Mᵀ = M := by simp only [M, transpose_mul, hS, hh, Matrix.mul_assoc]
  have hM0 : M ≠ 0 := by
    intro hz
    apply h0
    have e : h = S⁻¹ * M * S⁻¹ := by
      simp only [M, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSi, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSi, Matrix.mul_one]
    rw [e, hz]; simp
  have htr : (M * M).trace = ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have : M j i = M i j := by have := congr_fun (congr_fun hM i) j; simpa using this
    rw [this]; ring
  have hpos : 0 < (M * M).trace := by
    rw [htr]
    obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
      by_contra hc; push Not at hc; exact hM0 (Matrix.ext hc)
    have hle : M i j ^ 2 ≤ ∑ j, M i j ^ 2 :=
      Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hle2 : ∑ j, M i j ^ 2 ≤ ∑ i, ∑ j, M i j ^ 2 :=
      Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have := pow_pos (abs_pos.mpr hij) 2
    rw [sq_abs] at this; linarith
  have := sq_nonneg M.trace
  positivity

end QEG.PaperIV
