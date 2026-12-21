module

public import QEG.PaperI.FieldVacuum

/-!
# Paper I, Proposition «Dilation covariance of the quantum kinematics», in the energy frame

On a finite family of modes in the energy frame (generator `B` skew and invertible, reduced
symplectic form `Ω = B⁻¹`, complex structure `J = B|B|⁻¹`), let `σ` be the carrier dilation acting
on the reduced space. Degree two of the action gives `σᵀ Ω σ = λ² Ω`; time translation of a dilated
solution is the dilation of the translation by `t/λ`, so `B σ = λ⁻¹ σ B`. Then `σ` is `√λ` times an
orthogonal map (`σᵀσ = λ`), commutes with `J` (by uniqueness of the positive-frequency complex
structure, `J_unique`), conjugates `R(t)` into `R(t/λ)`, and scales the frequency metric
`g_𝒵 = Ω(·, J·)` by `λ²` (`dilation_covariance_frame`).
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Proposition «Dilation covariance of the quantum kinematics»**, energy frame. -/
theorem dilation_covariance_frame (B σ : Matrix n n ℝ) (hB : Bᵀ = -B) (hu : IsUnit B)
    (lam : ℝ) (hl : 0 < lam)
    (hΩ : σᵀ * B⁻¹ * σ = lam ^ 2 • B⁻¹) (hR : B * σ = lam⁻¹ • (σ * B)) :
    σᵀ * σ = lam • (1 : Matrix n n ℝ) ∧
      σ * (B * (CFC.sqrt (Bᵀ * B))⁻¹) = (B * (CFC.sqrt (Bᵀ * B))⁻¹) * σ ∧
      (∀ t : ℝ, NormedSpace.exp (t • B) * σ = σ * NormedSpace.exp ((t / lam) • B)) ∧
      σᵀ * (B⁻¹ * (B * (CFC.sqrt (Bᵀ * B))⁻¹)) * σ =
        lam ^ 2 • (B⁻¹ * (B * (CFC.sqrt (Bᵀ * B))⁻¹)) := by
  have hl0 : lam ≠ 0 := hl.ne'
  have hBi : B⁻¹ * B = 1 := nonsing_inv_mul B ((isUnit_iff_isUnit_det B).mp hu)
  have hBi' : B * B⁻¹ = 1 := mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hu)
  -- `B⁻¹ σ = λ σ B⁻¹`
  have h1 : B⁻¹ * σ = lam • (σ * B⁻¹) := by
    have e : lam • (B * σ) = σ * B := by rw [hR, smul_smul, mul_inv_cancel₀ hl0, one_smul]
    have := congrArg (fun X => B⁻¹ * X * B⁻¹) e
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hBi, Matrix.one_mul] at this
    rw [Matrix.mul_assoc (B⁻¹ * σ) B B⁻¹, hBi', Matrix.mul_one] at this
    exact this.symm
  -- `σᵀ σ = λ`
  have hss : σᵀ * σ = lam • (1 : Matrix n n ℝ) := by
    have e : (lam • (σᵀ * σ)) * B⁻¹ = (lam ^ 2 • (1 : Matrix n n ℝ)) * B⁻¹ := by
      rw [Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_smul,
        ← h1, ← Matrix.mul_assoc, hΩ, Matrix.smul_mul, Matrix.one_mul]
    have := congrArg (fun X => X * B) e
    simp only [Matrix.mul_assoc, hBi, Matrix.mul_one] at this
    have h2 : lam • (σᵀ * σ) = lam • (lam • (1 : Matrix n n ℝ)) := by
      rw [this, smul_smul, sq]
    exact smul_right_injective _ hl0 h2
  -- `τ = λ⁻¹ σᵀ` is the inverse of `σ`
  set τ := lam⁻¹ • σᵀ with hτ
  have hτσ : τ * σ = 1 := by rw [hτ, Matrix.smul_mul, hss, smul_smul, inv_mul_cancel₀ hl0, one_smul]
  have hστ : σ * τ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hτσ
  have hσinv : σ⁻¹ = τ := Matrix.inv_eq_left_inv hτσ
  have hσu : IsUnit σ := (Matrix.isUnit_iff_isUnit_det σ).2 (Matrix.isUnit_det_of_right_inverse hστ)
  -- `B τ = λ τ B` and `τ B σ = λ⁻¹ B`
  have hτB : τ * B = lam⁻¹ • (B * τ) := by
    calc τ * B = τ * B * (σ * τ) := by rw [hστ, Matrix.mul_one]
      _ = τ * (B * σ) * τ := by simp only [Matrix.mul_assoc]
      _ = lam⁻¹ • (τ * σ * B * τ) := by rw [hR]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = lam⁻¹ • (B * τ) := by rw [hτσ, Matrix.one_mul]
  have hBτ : B * τ = lam • (τ * B) := by rw [hτB, smul_smul, mul_inv_cancel₀ hl0, one_smul]
  obtain ⟨P, J, hPd, hJd, -, -, hJ2, hJB, -, -, hpos⟩ := field_J B hB hu
  rw [← hPd, ← hJd]
  -- the transported complex structure `J' = τ J σ`
  have hJ'2 : (τ * J * σ) * (τ * J * σ) = -1 := by
    calc (τ * J * σ) * (τ * J * σ) = τ * J * (σ * τ) * J * σ := by simp only [Matrix.mul_assoc]
      _ = -(τ * σ) := by rw [hστ, Matrix.mul_one, Matrix.mul_assoc τ J J, hJ2]; simp
      _ = -1 := by rw [hτσ]
  have hJ'B : Commute (τ * J * σ) B := by
    show τ * J * σ * B = B * (τ * J * σ)
    have e1 : σ * B = lam • (B * σ) := by rw [hR, smul_smul, mul_inv_cancel₀ hl0, one_smul]
    calc τ * J * σ * B = τ * J * (σ * B) := by simp only [Matrix.mul_assoc]
      _ = lam • (τ * (J * B) * σ) := by
          rw [e1]; simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = lam • (τ * (B * J) * σ) := by rw [hJB.eq]
      _ = (lam • (τ * B)) * J * σ := by simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = B * (τ * J * σ) := by rw [← hBτ]; simp only [Matrix.mul_assoc]
  have hJ'pos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ ((B⁻¹ * (τ * J * σ)) *ᵥ x) := by
    intro x hx
    have hBτ' : B⁻¹ * τ = lam⁻¹ • (τ * B⁻¹) := by
      have := congrArg (fun X => B⁻¹ * X * B⁻¹) hBτ
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hBi, Matrix.one_mul] at this
      rw [Matrix.mul_assoc (B⁻¹ * τ) B B⁻¹, hBi', Matrix.mul_one] at this
      rw [this, smul_smul, inv_mul_cancel₀ hl0, one_smul]
    have hσx : σ *ᵥ x ≠ 0 := by
      intro h0; apply hx
      have := congrArg (fun v => τ *ᵥ v) h0
      simpa [mulVec_mulVec, hτσ] using this
    have hM : B⁻¹ * (τ * J * σ) = (lam⁻¹ * lam⁻¹) • (σᵀ * (B⁻¹ * J) * σ) := by
      rw [show B⁻¹ * (τ * J * σ) = (B⁻¹ * τ) * J * σ by simp only [Matrix.mul_assoc], hBτ', hτ]
      simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    have key : x ⬝ᵥ ((σᵀ * (B⁻¹ * J) * σ) *ᵥ x) = (σ *ᵥ x) ⬝ᵥ ((B⁻¹ * J) *ᵥ (σ *ᵥ x)) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have e : x ⬝ᵥ ((B⁻¹ * (τ * J * σ)) *ᵥ x) =
        (lam⁻¹ * lam⁻¹) * ((σ *ᵥ x) ⬝ᵥ ((B⁻¹ * J) *ᵥ (σ *ᵥ x))) := by
      rw [hM, smul_mulVec, dotProduct_smul, smul_eq_mul, key]
    rw [e]
    exact mul_pos (mul_pos (inv_pos.2 hl) (inv_pos.2 hl)) (hpos _ hσx)
  have hJ' := J_unique B (τ * J * σ) hB hu hJ'2 hJ'B hJ'pos
  rw [← hPd, ← hJd] at hJ'
  have hσJ : σ * J = J * σ := by
    have := congrArg (fun X => σ * X) hJ'
    simp only [← Matrix.mul_assoc, hστ, Matrix.one_mul] at this
    exact this.symm
  refine ⟨hss, hσJ, fun t => ?_, ?_⟩
  · have hc : σ⁻¹ * (t • B) * σ = (t / lam) • B := by
      rw [hσinv, Matrix.mul_smul, Matrix.smul_mul, hτB, Matrix.smul_mul, Matrix.mul_assoc, hτσ,
        Matrix.mul_one, smul_smul, div_eq_mul_inv]
    have := exp_conj' σ (t • B) hσu
    rw [hc, hσinv] at this
    rw [this, ← Matrix.mul_assoc σ (τ * _) σ, ← Matrix.mul_assoc σ τ, hστ, Matrix.one_mul]
  · rw [show σᵀ * (B⁻¹ * J) * σ = σᵀ * B⁻¹ * (J * σ) by simp only [Matrix.mul_assoc], ← hσJ,
      show σᵀ * B⁻¹ * (σ * J) = σᵀ * B⁻¹ * σ * J by simp only [Matrix.mul_assoc], hΩ,
      Matrix.smul_mul]

end QEG.PaperI.FieldFock
