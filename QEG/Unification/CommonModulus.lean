module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: one modulus for every block

The second variation of the carrier is `K = κ • K̂` with one positive modulus `κ`.

* `pullback_modulus`: the restriction of `K` to any block (the pullback along an inclusion
  `ι`) is `κ` times the restriction of `K̂`; the tensor and phase blocks carry the same `κ`.
* `block_modulus_unique`: if a block is written as `κ' • K̂_b` with `K̂_b ≠ 0`, then `κ' = κ`;
  no block acquires a modulus of its own.
* `inverse_modulus`: the inverse response of `κ • A` is `κ⁻¹ • A⁻¹`.
* `schur_modulus`: the Schur complement of `κ • [[A, B], [C, D]]` is `κ` times the Schur
  complement of `[[A, B], [C, D]]`.
* `alpha_invariant`: the phase coefficient `α = ħ / (4π Z)` is unchanged when the action
  element `ħ` and the phase stiffness `Z` are rescaled together.
-/

namespace QEG.Unification

variable {E W : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W] [Module ℝ W]

theorem pullback_modulus (κ : ℝ) (K : LinearMap.BilinForm ℝ E) (ι : W →ₗ[ℝ] E) :
    (κ • K).compl₁₂ ι ι = κ • K.compl₁₂ ι ι := by
  ext x y; simp

theorem block_modulus_unique {κ κ' : ℝ} (K : LinearMap.BilinForm ℝ E) (ι : W →ₗ[ℝ] E)
    {Kb : LinearMap.BilinForm ℝ W} (hb : K.compl₁₂ ι ι = Kb) (hne : Kb ≠ 0)
    (h : (κ • K).compl₁₂ ι ι = κ' • Kb) : κ' = κ := by
  rw [pullback_modulus, hb] at h
  by_contra hk
  apply hne
  ext x y
  have e := LinearMap.congr_fun₂ h x y
  simp only [LinearMap.smul_apply, smul_eq_mul] at e
  have : (κ - κ') * Kb x y = 0 := by rw [sub_mul, e, sub_self]
  simpa using (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hk))

theorem inverse_modulus {n : Type*} [Fintype n] [DecidableEq n] {κ : ℝ} (hκ : κ ≠ 0)
    (A : Matrix n n ℝ) : (κ • A)⁻¹ = κ⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · have := Matrix.inv_smul' A (Units.mk0 κ hκ) h
    simpa [Units.smul_def] using this
  · have h' : ¬ IsUnit (κ • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero]
      rw [isUnit_iff_ne_zero, not_not] at h
      simp [h]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h', Matrix.nonsing_inv_apply_not_isUnit _ h,
      smul_zero]

theorem schur_modulus {m n : Type*} [Fintype n] [DecidableEq n] {κ : ℝ} (hκ : κ ≠ 0)
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    κ • A - (κ • B) * (κ • D)⁻¹ * (κ • C) = κ • (A - B * D⁻¹ * C) := by
  rw [inverse_modulus hκ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  congr 2
  field_simp

theorem alpha_invariant {ħ Z lam : ℝ} (hl : lam ≠ 0) :
    (lam * ħ) / (4 * Real.pi * (lam * Z)) = ħ / (4 * Real.pi * Z) := by
  by_cases hZ : Z = 0
  · simp [hZ]
  · field_simp

end QEG.Unification
