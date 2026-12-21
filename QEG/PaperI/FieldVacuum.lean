module

public import QEG.PaperI.FieldComplexStructure

/-!
# Paper I, Proposition «The represented field state is the Fock vacuum», finite family of modes

In the energy frame (`R(t) = exp(tB)`, `B` skew-symmetric and invertible):

* `linear_term_vanishes`: a linear term `ℓ` of a return-invariant generating functional satisfies
  `ℓ ∘ (R(t) − 1) = 0`, hence `ℓ ∘ B = 0`, hence `ℓ = 0` (`ker A = 0`);
* `covariance_commutes`: a return-invariant covariance `T` (`R(t)ᵀ T R(t) = T`) commutes with `B`,
  with `|B|` and with `J = B|B|⁻¹`, so it is `J`-linear.

A `J`-linear covariance defines a state exactly when `T = 1 + 2N` with `N ≥ 0` (Bratteli–Robinson),
and `N = 0` is the Fock vacuum.
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A linear term of an invariant state vanishes.** -/
theorem linear_term_vanishes (B : Matrix n n ℝ) (hu : IsUnit B) (ℓ : n → ℝ)
    (h : ∀ (t : ℝ) x, ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x - x) = 0) : ℓ = 0 := by
  -- differentiate `t ↦ ℓ · exp(tB) x` at `0`
  have hB : ∀ x, ℓ ⬝ᵥ (B *ᵥ x) = 0 := by
    intro x
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) (NormedSpace.exp ((0 : ℝ) • B) * B)
        0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
    have hlin : HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x))
        (ℓ ⬝ᵥ ((NormedSpace.exp ((0 : ℝ) • B) * B) *ᵥ x)) 0 := by
      let Φ : Matrix n n ℝ →L[ℝ] ℝ :=
        { toFun := fun M => ℓ ⬝ᵥ (M *ᵥ x)
          map_add' := fun M N => by simp [add_mulVec, dotProduct_add]
          map_smul' := fun c M => by simp [smul_mulVec, dotProduct_smul]
          cont := by
            apply Continuous.dotProduct continuous_const
            exact (continuous_id.matrix_mulVec continuous_const) }
      exact Φ.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hd
    have hconst : HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x)) 0 0 := by
      have : (fun t : ℝ => ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x)) = fun _ => ℓ ⬝ᵥ x := by
        funext t
        have := h t x
        rw [dotProduct_sub, sub_eq_zero] at this
        exact this
      rw [this]; exact hasDerivAt_const _ _
    have := hlin.unique hconst
    simpa using this
  -- `B` is invertible: take `x = B⁻¹ y`
  funext i
  have := hB (B⁻¹ *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hu), one_mulVec] at this
  simpa using this

/-- **An invariant covariance commutes with the generator, with `|B|` and with `J`.** -/
theorem covariance_commutes (B T : Matrix n n ℝ) (hB : Bᵀ = -B)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B) = T) :
    Commute T B ∧ Commute T (CFC.sqrt (Bᵀ * B)) ∧
      Commute T (B * (CFC.sqrt (Bᵀ * B))⁻¹) := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) (NormedSpace.exp ((0 : ℝ) • B) * B)
      0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
  have hdT : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ)
      ((NormedSpace.exp ((0 : ℝ) • B) * B)ᵀ) 0 := by
    have := (Matrix.transposeLinearEquiv n n ℝ ℝ).toContinuousLinearEquiv.hasFDerivAt
      (x := NormedSpace.exp ((0 : ℝ) • B))
    exact this.comp_hasDerivAt (x := (0 : ℝ)) hd
  have hprod := (hdT.mul_const T).mul hd
  have hconst : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ * T *
      NormedSpace.exp (t • B)) 0 0 := by
    rw [show (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B)) =
      fun _ => T from funext h]
    exact hasDerivAt_const _ _
  have heq := hprod.unique hconst
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, transpose_one, Matrix.mul_one,
    Matrix.one_mul] at heq
  rw [hB, Matrix.neg_mul] at heq
  have hTB : Commute T B := by
    show T * B = B * T
    have : -(B * T) + T * B = 0 := heq
    linear_combination (norm := module) this
  refine ⟨hTB, ?_, ?_⟩
  · have hc : Commute (Bᵀ * B) T := by
      rw [hB, Matrix.neg_mul]
      exact ((hTB.symm.mul_left hTB.symm)).neg_left
    rw [CFC.sqrt_eq_cfc]
    exact (hc.cfc_nnreal _).symm
  · have hP : Commute T (CFC.sqrt (Bᵀ * B)) := by
      have hc : Commute (Bᵀ * B) T := by
        rw [hB, Matrix.neg_mul]
        exact ((hTB.symm.mul_left hTB.symm)).neg_left
      rw [CFC.sqrt_eq_cfc]
      exact (hc.cfc_nnreal _).symm
    have hPinv : Commute T (CFC.sqrt (Bᵀ * B))⁻¹ := by
      set P := CFC.sqrt (Bᵀ * B)
      by_cases hu : IsUnit P.det
      · show T * P⁻¹ = P⁻¹ * T
        calc T * P⁻¹ = P⁻¹ * P * T * P⁻¹ := by rw [nonsing_inv_mul _ hu, Matrix.one_mul]
          _ = P⁻¹ * (T * P) * P⁻¹ := by
              rw [hP.eq, Matrix.mul_assoc (P⁻¹) P T]
          _ = P⁻¹ * T := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu,
              Matrix.mul_one]
      · rw [nonsing_inv_apply_not_isUnit _ hu]; exact Commute.zero_right _
    exact hTB.mul_right hPinv

end QEG.PaperI.FieldFock
