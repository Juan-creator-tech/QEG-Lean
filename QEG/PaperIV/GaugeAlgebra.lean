module

public import Mathlib

/-!
# Paper IV: vacuum angle, compact dual and weak quotient

Theorem `thm:qegIVthetabar`, Theorem `thm:su3`, Theorem `thm:u2`:

* `frame_change_trace`, `rest_energy_trace`, `hypercharge_axial`: an admissible deformation of the
  carrier data (frame change plus real rest energies) has `Im Tr(M⁻¹δM) = 0`;
* `axial_phase_zero`: integrating Jacobi's formula (cited) from formation, `arg det M_q = 0`;
* `ckm_compatible`: every CKM matrix is compatible with a positive quark determinant;
* `su_decomposition`: `𝔰𝔲(n) = 𝔰𝔬(n) ⊕ i Sym₀(n, ℝ)`;
* `u2_cocycle`, `u2_kernel`: the products `yλ` form a `U(2)` cocycle, `det(yλ) = y²`, and the kernel of
  `(λ, y) ↦ yλ` is `{(1, 1), (-1, -1)}`.
-/

@[expose] public section

namespace QEG.PaperIV.GaugeAlgebra
open Matrix Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Vacuum angle of the carrier (Thm. `thm:qegIVthetabar`) -/

/-- **Frame changes carry no axial phase**: for `δM = -X_LM + MX_R`,
`Tr(M⁻¹δM) = Tr X_R − Tr X_L`, which vanishes by the rigidity step. -/
theorem frame_change_trace (M XL XR : Matrix n n ℂ) (hM : IsUnit M.det) :
    trace (M⁻¹ * (-XL * M + M * XR)) = trace XR - trace XL := by
  have h1 : trace (M⁻¹ * (-XL * M)) = -trace XL := by
    rw [trace_mul_comm, mul_assoc, mul_nonsing_inv _ hM, mul_one, trace_neg]
  have h2 : trace (M⁻¹ * (M * XR)) = trace XR := by
    rw [← mul_assoc, nonsing_inv_mul _ hM, one_mul]
  rw [mul_add, trace_add, h1, h2]; ring

/-- **Rest energies are real**: a change of the positive rest energies contributes
`Tr(D⁻¹δD) = Σ δm_k/m_k ∈ ℝ`. -/
theorem rest_energy_trace (m dm : n → ℝ) (hm : ∀ k, m k ≠ 0) :
    trace ((diagonal fun k => (m k : ℂ))⁻¹ * diagonal fun k => (dm k : ℂ)) =
      ((∑ k, dm k / m k : ℝ) : ℂ) := by
  have hinv : (diagonal fun k => (m k : ℂ))⁻¹ = diagonal fun k => ((m k : ℂ))⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]; congr 1; funext k
    exact inv_mul_cancel₀ (by exact_mod_cast hm k)
  rw [hinv, diagonal_mul_diagonal, trace_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_inv_mul]

/-- **Hypercharge rotations carry no axial phase**: `2Y_Q − Y_u − Y_d = 0` for
`(Y_Q, Y_u, Y_d) = (1/6, 2/3, -1/3)`. -/
theorem hypercharge_axial (ng β : ℚ) : ng * β * (2 * (1 / 6) - 2 / 3 - (-1 / 3)) = 0 := by ring

/-- **The axial phase is conserved and vanishes**: if `d/dt det M_q = det M_q · g(t)` with `g` real
(Jacobi's formula with `Im Tr(M⁻¹δM) = 0`) and `det M_q` is real positive at formation, it stays real
positive: `arg det M_q = 0` along the history. -/
theorem axial_phase_zero (f : ℝ → ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (hf : ∀ t, HasDerivAt f (f t * g t) t) (h0 : 0 < (f 0).re) (h0' : (f 0).im = 0) (t : ℝ) :
    0 < (f t).re ∧ (f t).im = 0 := by
  set G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, g u with hG
  have hGd : ∀ s, HasDerivAt G (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  set F : ℝ → ℂ := fun s => f s * Complex.exp (-(G s : ℂ)) with hF
  have hFd : ∀ s, HasDerivAt F 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => -(G s : ℂ)) (-(g s : ℂ)) s := (hGd s).ofReal_comp.neg
    have := (hf s).mul h1.cexp
    convert this using 1; ring
  have hc : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun x => (hFd x).differentiableAt) (fun x => (hFd x).deriv) t 0
  have hG0 : G 0 = 0 := by simp [hG]
  have hft : f t = f 0 * Complex.exp (G t : ℂ) := by
    have : f t * Complex.exp (-(G t : ℂ)) = f 0 := by simpa [hF, hG0] using hc
    rw [← this, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hre : f 0 = ((f 0).re : ℂ) := Complex.ext (by simp) (by simp [h0'])
  rw [hft, hre, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  exact mul_pos h0 (Real.exp_pos _)

/-- **Every CKM matrix is compatible** with `arg det M_q = 0`: for `det V = 1` and positive masses,
`det(diag m_u)·det(V diag m_d) = Π m_u Π m_d > 0`. -/
theorem ckm_compatible (V : Matrix n n ℂ) (hV : V.det = 1) (mu md : n → ℝ) :
    (diagonal fun k => (mu k : ℂ)).det * (V * diagonal fun k => (md k : ℂ)).det =
      (((∏ k, mu k) * ∏ k, md k : ℝ) : ℂ) := by
  rw [det_mul, hV, one_mul, det_diagonal, det_diagonal]; push_cast; ring

/-! ### The compact dual of the comparison algebra (Thm. `thm:su3`) -/

omit [DecidableEq n] in
/-- **`𝔰𝔲(3) = 𝔰𝔬(3) ⊕ i Sym₀(3,ℝ)`**: a complex matrix is traceless skew-Hermitian exactly when its
real part is skew and its imaginary part symmetric and traceless. -/
theorem su_decomposition (X : Matrix n n ℂ) :
    (Xᴴ = -X ∧ X.trace = 0) ↔
      ((X.map re)ᵀ = -(X.map re) ∧ (X.map im)ᵀ = X.map im ∧ (X.map im).trace = 0) := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      have := congrFun (congrFun hs j) i
      simp only [conjTranspose_apply, RCLike.star_def] at this
      have h := congrArg re this; simp at h; simp; linarith
    · ext i j
      have := congrFun (congrFun hs j) i
      simp only [conjTranspose_apply, RCLike.star_def] at this
      have h := congrArg im this; simp at h; simp; linarith
    · have := congrArg im ht
      simpa [trace, Complex.im_sum] using this
  · rintro ⟨ha, hs, ht⟩
    refine ⟨?_, ?_⟩
    · ext i j
      have h1 := congrFun (congrFun ha i) j
      have h2 := congrFun (congrFun hs i) j
      simp only [transpose_apply, map_apply] at h1 h2
      apply Complex.ext <;> simp [h1, h2]
    · have hdiag : ∀ i, (X i i).re = 0 := fun i => by
        have := congrFun (congrFun ha i) i
        simp at this; linarith
      apply Complex.ext
      · simp [trace, Complex.re_sum, hdiag]
      · simpa [trace, Complex.im_sum] using ht

/-! ### The weak quotient (Thm. `thm:u2`) -/

/-- **The products `y λ` form a `U(2)` cocycle**: with central scalars, `λ₁λ₂λ₃ = ζ1` and
`y₁y₂y₃ = ζ⁻¹` give `(y₁λ₁)(y₂λ₂)(y₃λ₃) = 1`. -/
theorem u2_cocycle (l1 l2 l3 : Matrix (Fin 2) (Fin 2) ℂ) (y1 y2 y3 ζ : ℂ) (hζ : ζ ≠ 0)
    (hl : l1 * l2 * l3 = ζ • 1) (hy : y1 * y2 * y3 = ζ⁻¹) :
    (y1 • l1) * (y2 • l2) * (y3 • l3) = 1 := by
  rw [smul_mul_smul, smul_mul_smul, hl, smul_smul, hy, inv_mul_cancel₀ hζ, one_smul]

/-- **Kernel and determinant of `(λ, y) ↦ yλ`**: `det(yλ) = y²` for `det λ = 1`, and `yλ = 1` forces
`y = ±1`, so the kernel is `{(1,1), (-1,-1)}` and `U(2) ≃ (SU(2) × U(1))/ℤ₂`. -/
theorem u2_kernel (l : Matrix (Fin 2) (Fin 2) ℂ) (hl : l.det = 1) (y : ℂ) :
    (y • l).det = y ^ 2 ∧ (y • l = 1 → y = 1 ∨ y = -1) := by
  refine ⟨by rw [det_smul, hl]; simp, fun h => ?_⟩
  have : y ^ 2 = 1 := by
    have := congrArg det h; rw [det_smul, hl] at this; simpa using this
  have h2 : (y - 1) * (y + 1) = 0 := by linear_combination this
  rcases mul_eq_zero.mp h2 with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

end QEG.PaperIV.GaugeAlgebra
