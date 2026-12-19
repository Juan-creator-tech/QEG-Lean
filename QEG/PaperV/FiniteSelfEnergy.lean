module

public import Mathlib

/-!
# Paper V: spectral form of the finite-cell self-energy

Thm. `thm:qegVfiniteblockmemory`: `resolvent_sum` (`(z - K)·Σ E_j/(z - λ_j) = 1`),
`selfenergy_spectral` (`Σ_P(z) = Σ_j BE_jBᵀ/(z - λ_j)`), `residue_symmetric`, `selfenergy_symmetric`
(real symmetric boundary values away from the spectrum: atomic spectral measure).
-/

@[expose] public section
namespace QEG.PaperV.FiniteSelfEnergy
open Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- **The resolvent of the eliminated block** (Thm. `thm:qegVfiniteblockmemory`): if `K = Σλ_jE_j`
with orthogonal idempotents `E_iE_j = δ_{ij}E_i` resolving the identity, then for `z ∉ {λ_j}`,
`(z - K)·Σ_j E_j/(z - λ_j) = 1`. -/
theorem resolvent_sum (E : ι → Matrix n n ℝ) (lam : ι → ℝ)
    (horth : ∀ i j, E i * E j = if i = j then E i else 0) (hres : ∑ j, E j = 1)
    (z : ℝ) (hz : ∀ j, z ≠ lam j) :
    (z • (1 : Matrix n n ℝ) - ∑ j, lam j • E j) * ∑ j, (z - lam j)⁻¹ • E j = 1 := by
  have hz' : ∀ j, z - lam j ≠ 0 := fun j => sub_ne_zero.mpr (hz j)
  have hKE : ∀ j, (∑ i, lam i • E i) * E j = lam j • E j := by
    intro j
    rw [Finset.sum_mul]
    simp only [Matrix.smul_mul, horth]
    simp
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Finset.mul_sum]
  simp only [Matrix.mul_smul, hKE, smul_smul]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  conv_rhs => rw [← hres]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← sub_smul]
  have : z * (z - lam j)⁻¹ - (z - lam j)⁻¹ * lam j = 1 := by field_simp [hz' j]
  rw [this, one_smul]

/-- **Spectral form of the finite-cell self-energy**: `Σ_P(z) = B(z - K)⁻¹Bᵀ = Σ_j BE_jBᵀ/(z - λ_j)`,
and each residue is symmetric when the spectral projectors are, so `Σ_P(ω)` is real symmetric at
every real `ω` away from the spectrum (no absorptive part; atomic spectral measure). -/
theorem selfenergy_spectral {m : Type*} [Fintype m] (B : Matrix m n ℝ) (E : ι → Matrix n n ℝ)
    (lam : ι → ℝ) (z : ℝ) :
    B * (∑ j, (z - lam j)⁻¹ • E j) * Bᵀ = ∑ j, (z - lam j)⁻¹ • (B * E j * Bᵀ) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem residue_symmetric {m : Type*} [Fintype m] (B : Matrix m n ℝ) (E : Matrix n n ℝ)
    (hE : Eᵀ = E) : (B * E * Bᵀ)ᵀ = B * E * Bᵀ := by
  rw [transpose_mul, transpose_mul, transpose_transpose, hE, Matrix.mul_assoc]

theorem selfenergy_symmetric {m : Type*} [Fintype m] (B : Matrix m n ℝ) (E : ι → Matrix n n ℝ)
    (hE : ∀ j, (E j)ᵀ = E j) (lam : ι → ℝ) (z : ℝ) :
    (∑ j, (z - lam j)⁻¹ • (B * E j * Bᵀ))ᵀ = ∑ j, (z - lam j)⁻¹ • (B * E j * Bᵀ) := by
  rw [transpose_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [transpose_smul, residue_symmetric B _ (hE j)]

end QEG.PaperV.FiniteSelfEnergy
