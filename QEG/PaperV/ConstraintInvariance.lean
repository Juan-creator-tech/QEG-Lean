module

public import Mathlib

/-!
# Paper V: constraint invariance of the Gaussian block map

Supplemental Theorem `qeguvtwostepgaussian` (constraint part; the exact composition
`R₂(R₂K) = 16[B₄K⁻¹B₄ᵀ]⁻¹` is `QEG.PaperV.two_step_composition`):

* `inv_commute`: the inverse of a matrix commutes with what the matrix commutes with;
* `block_step_invariant`: if the filter intertwines the symmetric quotient projectors and the kernel
  commutes with the fine projector, the blocked kernel `4[BK⁻¹Bᵀ]⁻¹` commutes with the coarse one;
* `two_step_invariant`: the same for the two-step map, so the Gauss and tensor constraints are
  preserved by the composition.
-/

@[expose] public section

namespace QEG.PaperV.ConstraintInvariance

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The nonsingular inverse commutes with every matrix that commutes with the matrix. -/
theorem inv_commute {A C : Matrix n n ℝ} (h : A * C = C * A) : A⁻¹ * C = C * A⁻¹ := by
  by_cases hA : IsUnit A.det
  · calc A⁻¹ * C = A⁻¹ * C * (A * A⁻¹) := by rw [mul_nonsing_inv A hA, Matrix.mul_one]
      _ = A⁻¹ * (A * C) * A⁻¹ := by rw [h]; simp only [Matrix.mul_assoc]
      _ = C * A⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul A hA, Matrix.one_mul]
  · rw [nonsing_inv_apply_not_isUnit A hA, Matrix.zero_mul, Matrix.mul_zero]

/-- **Constraint invariance of a Gaussian block step** (Supp. Thm. `qeguvtwostepgaussian`): if the
block filter intertwines the fine and coarse quotient projectors (`Π_c B = B Π_f`, both projectors
symmetric) and the kernel commutes with the fine projector, then the blocked kernel
`R(K) = 4 [B K⁻¹ Bᵀ]⁻¹` commutes with the coarse projector: the Gauss and tensor constraints are
preserved. -/
theorem block_step_invariant (B : Matrix m n ℝ) (K : Matrix n n ℝ) (Pc : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) (hc : Pcᵀ = Pc) (hf : Pfᵀ = Pf) (hB : Pc * B = B * Pf)
    (hK : K * Pf = Pf * K) :
    Pc * ((4 : ℝ) • (B * K⁻¹ * Bᵀ)⁻¹) = ((4 : ℝ) • (B * K⁻¹ * Bᵀ)⁻¹) * Pc := by
  have hBt : Bᵀ * Pc = Pf * Bᵀ := by
    have := congrArg Matrix.transpose hB
    simpa [Matrix.transpose_mul, hc, hf] using this
  have hKi : K⁻¹ * Pf = Pf * K⁻¹ := inv_commute hK
  have hM : (B * K⁻¹ * Bᵀ) * Pc = Pc * (B * K⁻¹ * Bᵀ) := by
    calc B * K⁻¹ * Bᵀ * Pc = B * K⁻¹ * (Bᵀ * Pc) := by simp only [Matrix.mul_assoc]
      _ = B * (K⁻¹ * Pf) * Bᵀ := by rw [hBt]; simp only [Matrix.mul_assoc]
      _ = (B * Pf) * K⁻¹ * Bᵀ := by rw [hKi]; simp only [Matrix.mul_assoc]
      _ = Pc * (B * K⁻¹ * Bᵀ) := by rw [← hB]; simp only [Matrix.mul_assoc]
  have hMi := inv_commute hM
  rw [Matrix.mul_smul, Matrix.smul_mul, hMi]

/-- Two steps: if each filter intertwines the projectors and the fine kernel commutes with the
fine projector, the two-step kernel `R₂(R₂K)` commutes with the coarsest projector. -/
theorem two_step_invariant {p : Type*} [Fintype p] [DecidableEq p]
    (B₁ : Matrix m n ℝ) (B₀ : Matrix n p ℝ) (K : Matrix p p ℝ) (P₂ : Matrix m m ℝ)
    (P₁ : Matrix n n ℝ) (P₀ : Matrix p p ℝ) (h2 : P₂ᵀ = P₂) (h1 : P₁ᵀ = P₁) (h0 : P₀ᵀ = P₀)
    (hB₁ : P₂ * B₁ = B₁ * P₁) (hB₀ : P₁ * B₀ = B₀ * P₀) (hK : K * P₀ = P₀ * K) :
    P₂ * ((4 : ℝ) • (B₁ * ((4 : ℝ) • (B₀ * K⁻¹ * B₀ᵀ)⁻¹)⁻¹ * B₁ᵀ)⁻¹)
      = ((4 : ℝ) • (B₁ * ((4 : ℝ) • (B₀ * K⁻¹ * B₀ᵀ)⁻¹)⁻¹ * B₁ᵀ)⁻¹) * P₂ := by
  have step0 := block_step_invariant B₀ K P₁ P₀ h1 h0 hB₀ hK
  exact block_step_invariant B₁ _ P₂ P₁ h2 h1 hB₁ step0.symm

end QEG.PaperV.ConstraintInvariance
