module

public import Mathlib

/-!
# Paper IV: generalized masses of a reducing block

Theorem `thm:massmatrix`. For a reducing multiplet with kinetic matrix `K = SᵀS > 0` and Hessian
`H`:

* `generalized_det`, `generalized_eigen_iff`: `det(H - μ²K) = det(S)² det(M² - μ²)` with
  `M² = S⁻ᵀHS⁻¹` (`S = K^{1/2}` gives `M² = K^{-1/2}HK^{-1/2}`), so the squared inverse-Compton
  scales are the roots of `det(H - μ²K) = 0`;
* `mass_psd_iff`: all of them are nonnegative exactly when `H ≥ 0`;
* `coordinate_invariance`: a nonsingular field-coordinate change multiplies `det(H - μ²K)` by
  `det(T)²` and leaves the generalized eigenvalues unchanged.

The static Yukawa kernels `e^{-μr}/(4πr)` of the eigenfields are `QEG.PaperIV.green_lap_Ym`.
-/

@[expose] public section

namespace QEG.PaperIV.GeneralizedMasses

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Generalized masses of a reducing block** (Thm. `thm:massmatrix`): if the kinetic matrix
factors as `K = Sᵀ S` with `S` invertible (for instance `S = K^{1/2}`), the mass matrix
`M² = S⁻ᵀ H S⁻¹` satisfies `det(H - μ²K) = det(S)² det(M² - μ²)`, so the squared inverse-Compton
scales are the generalized eigenvalues `det(H - μ²K) = 0`. -/
theorem generalized_det (H K S : Matrix n n ℝ) (hS : IsUnit S.det) (hK : K = Sᵀ * S) (μ2 : ℝ) :
    (H - μ2 • K).det = S.det ^ 2 * ((S⁻¹)ᵀ * H * S⁻¹ - μ2 • (1 : Matrix n n ℝ)).det := by
  have hSi : S * S⁻¹ = 1 := mul_nonsing_inv S hS
  have hSti : Sᵀ * (S⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul S hS, transpose_one]
  have e : H - μ2 • K = Sᵀ * ((S⁻¹)ᵀ * H * S⁻¹ - μ2 • (1 : Matrix n n ℝ)) * S := by
    rw [hK, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hSti, Matrix.one_mul, Matrix.mul_assoc,
        nonsing_inv_mul S hS, Matrix.mul_one]
    · simp
  rw [e, det_mul, det_mul, det_transpose]; ring

theorem generalized_eigen_iff (H K S : Matrix n n ℝ) (hS : IsUnit S.det) (hK : K = Sᵀ * S)
    (μ2 : ℝ) :
    (H - μ2 • K).det = 0 ↔ ((S⁻¹)ᵀ * H * S⁻¹ - μ2 • (1 : Matrix n n ℝ)).det = 0 := by
  rw [generalized_det H K S hS hK μ2]
  have : S.det ^ 2 ≠ 0 := pow_ne_zero 2 (isUnit_iff_ne_zero.mp hS)
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left this
  · intro h; rw [h, mul_zero]

/-- **Stability**: the generalized squared masses are all nonnegative exactly when `H ≥ 0`, since
`M² = S⁻ᵀ H S⁻¹` is congruent to `H`. -/
theorem mass_psd_iff (H S : Matrix n n ℝ) (hS : IsUnit S.det) :
    ((S⁻¹)ᵀ * H * S⁻¹).PosSemidef ↔ H.PosSemidef := by
  have hSti : Sᵀ * (S⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul S hS, transpose_one]
  have e : Sᵀ * ((S⁻¹)ᵀ * H * S⁻¹) * S = H := by
    rw [show Sᵀ * ((S⁻¹)ᵀ * H * S⁻¹) * S = (Sᵀ * (S⁻¹)ᵀ) * H * (S⁻¹ * S) by
      simp only [Matrix.mul_assoc], hSti, nonsing_inv_mul S hS, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro h
    have := h.conjTranspose_mul_mul_same S
    rwa [conjTranspose_eq_transpose_of_trivial, e] at this
  · intro h
    have := h.conjTranspose_mul_mul_same (S⁻¹)
    rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- **Coordinate independence**: under a nonsingular field-coordinate change `σ = Tσ'`,
`H' = TᵀHT`, `K' = TᵀKT`, and `det(H' - μ²K') = det(T)² det(H - μ²K)`, so the generalized
eigenvalues are unchanged. -/
theorem coordinate_invariance (H K T : Matrix n n ℝ) (μ2 : ℝ) :
    (Tᵀ * H * T - μ2 • (Tᵀ * K * T)).det = T.det ^ 2 * (H - μ2 • K).det := by
  have e : Tᵀ * H * T - μ2 • (Tᵀ * K * T) = Tᵀ * (H - μ2 • K) * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [e, det_mul, det_mul, det_transpose]; ring

end QEG.PaperIV.GeneralizedMasses
