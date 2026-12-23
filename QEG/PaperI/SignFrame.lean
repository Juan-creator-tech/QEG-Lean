module

public import Mathlib

/-!
# Sylvester sign frames (moved from `PrimitiveBlock`, to be available to the flat chart)
-/

@[expose] public section

open Matrix

namespace QEG.PaperI.Block

/-- **Sign frames exist** for every nondegenerate symmetric comparison (spectral theorem and
rescaling by `|λ|^{-1/2}`): `Fᵀ G F = diag(σ)`, `σ = ±1`. -/
theorem exists_sign_frame {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℝ)
    (hs : Gᵀ = G) (hd : G.det ≠ 0) :
    ∃ F Finv : Matrix ι ι ℝ, ∃ σ : ι → ℝ, Finv * F = 1 ∧ (∀ μ, σ μ = 1 ∨ σ μ = -1) ∧
      Fᵀ * G * F = Matrix.diagonal σ := by
  have hH : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hs]
  obtain ⟨U, hU⟩ : ∃ U : Matrix ι ι ℝ, U = (hH.eigenvectorUnitary : Matrix ι ι ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ι → ℝ, l = hH.eigenvalues := ⟨_, rfl⟩
  have hspec : G = U * Matrix.diagonal l * Uᵀ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [hU, hl, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    convert this using 3
    congr 1
  have hUU : Uᵀ * U = 1 := by
    rw [hU, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hl0 : ∀ i, l i ≠ 0 := by
    intro i h0
    apply hd
    rw [hH.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [← hl, h0])
  have hsq : ∀ i, 0 < Real.sqrt |l i| := fun i => Real.sqrt_pos.2 (abs_pos.2 (hl0 i))
  refine ⟨U * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹),
    Matrix.diagonal (fun i => Real.sqrt |l i|) * Uᵀ, fun i => l i / |l i|, ?_, ?_, ?_⟩
  · calc Matrix.diagonal (fun i => Real.sqrt |l i|) * Uᵀ * (U * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹))
        = Matrix.diagonal (fun i => Real.sqrt |l i|) * (Uᵀ * U) * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1; funext i; exact mul_inv_cancel₀ (hsq i).ne'
  · intro μ
    rcases lt_or_gt_of_ne (hl0 μ) with h | h
    · right; show l μ / |l μ| = -1; rw [abs_of_neg h, div_neg, div_self (hl0 μ)]
    · left; show l μ / |l μ| = 1; rw [abs_of_pos h, div_self (hl0 μ)]
  · rw [hspec, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) * Uᵀ * (U * Matrix.diagonal l * Uᵀ) *
          (U * Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹))
        = Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) * (Uᵀ * U) * Matrix.diagonal l * (Uᵀ * U) *
          Matrix.diagonal (fun i => (Real.sqrt |l i|)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUU, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_mul_diagonal]
          congr 1; funext i
          have h1 := Real.mul_self_sqrt (abs_nonneg (l i))
          have h2 := (hsq i).ne'
          have h3 : Real.sqrt |l i| ^ 2 = |l i| := Real.sq_sqrt (abs_nonneg _)
          have h4 : |l i| ≠ 0 := abs_ne_zero.2 (hl0 i)
          field_simp
          rw [h3]; field_simp

end QEG.PaperI.Block
