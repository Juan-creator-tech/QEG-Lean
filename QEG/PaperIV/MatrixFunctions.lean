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

end QEG.PaperIV
