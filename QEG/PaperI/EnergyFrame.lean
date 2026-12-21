module

public import Mathlib

/-!
# Paper I, Proposition «Represented field state is the Fock vacuum»: the energy frame from `Ω_red`

The block carries the reduced symplectic form `Ω_c` (antisymmetric, invertible, from the covariant
symplectic structure) and the positive energy form `E`; the flow is Hamilton's `ż = Ω_c⁻¹ E z`.
In the energy frame `x = S z`, `S` symmetric, `S² = E`:

* `energy_frame_of_symplectic`: the generator `B = S Ω_c⁻¹ S` is skew and invertible, it conjugates the flow
  (`S (Ω_c⁻¹ E) S⁻¹ = B`), the energy form becomes the identity, and the symplectic form becomes
  `S⁻¹ Ω_c S⁻¹ = B⁻¹`. This is the frame (`Ω = B⁻¹`, `g = 1`) used by `FieldState` and by the
  dilation covariance, obtained here from `Ω_red` and the energy instead of being chosen.
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **The energy frame of a block, from its reduced symplectic form and energy.** -/
theorem energy_frame_of_symplectic (Ωc E S : Matrix n n ℝ) (hΩa : Ωcᵀ = -Ωc) (hΩu : IsUnit Ωc)
    (hS : Sᵀ = S) (hSu : IsUnit S) (hSE : S * S = E) :
    let B := S * Ωc⁻¹ * S
    Bᵀ = -B ∧ IsUnit B ∧ S * (Ωc⁻¹ * E) * S⁻¹ = B ∧ (S⁻¹)ᵀ * E * S⁻¹ = 1 ∧
      (S⁻¹)ᵀ * Ωc * S⁻¹ = B⁻¹ := by
  intro B
  have hSd : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hSu
  have hΩd : IsUnit Ωc.det := (isUnit_iff_isUnit_det Ωc).mp hΩu
  have hSS : S * S⁻¹ = 1 := mul_nonsing_inv S hSd
  have hSS' : S⁻¹ * S = 1 := nonsing_inv_mul S hSd
  have hΩΩ : Ωc * Ωc⁻¹ = 1 := mul_nonsing_inv Ωc hΩd
  have hΩΩ' : Ωc⁻¹ * Ωc = 1 := nonsing_inv_mul Ωc hΩd
  have hSit : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hS]
  have hΩit : (Ωc⁻¹)ᵀ = -Ωc⁻¹ := by
    rw [transpose_nonsing_inv, hΩa]
    exact Matrix.inv_eq_left_inv (by rw [neg_mul_neg, hΩΩ'])
  -- the inverse of `B`
  have hBinv : (S⁻¹ * Ωc * S⁻¹) * B = 1 := by
    simp only [B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S⁻¹ S, hSS', Matrix.one_mul, ← Matrix.mul_assoc Ωc Ωc⁻¹, hΩΩ,
      Matrix.one_mul, hSS']
  have hBu : IsUnit B := by
    have hd : (S⁻¹ * Ωc * S⁻¹).det * B.det = 1 := by rw [← det_mul, hBinv, det_one]
    exact (isUnit_iff_isUnit_det B).mpr (IsUnit.of_mul_eq_one (a := B.det) _ (by rw [mul_comm]; exact hd))
  refine ⟨?_, hBu, ?_, ?_, ?_⟩
  · simp only [B, transpose_mul, hS, hΩit, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · rw [← hSE]
    simp only [B, Matrix.mul_assoc]
    rw [hSS, Matrix.mul_one]
  · rw [hSit, ← hSE, ← Matrix.mul_assoc S⁻¹ S, hSS', Matrix.one_mul, hSS]
  · rw [hSit]
    exact (Matrix.inv_eq_left_inv hBinv).symm

end QEG.PaperI.FieldFock
