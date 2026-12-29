module

public import QEG.PaperV.BlockFlow

/-!
# Finite Gaussian blocking and the physical pole (Paper V, Proposition 3.20; Supplemental Definition S1.34 and
Proposition S1.31)

The normalized average from a fine lattice to blocks with `c` sites each (`c = b³` for cubic blocks of linear size
`b`) is `(B f)_J = c^{-1/2} Σ_{i ∈ J} f_i` (`blockAvg`); it is a coisometry, `B Bᵀ = 1` (`blockAvg_mul_transpose`).
The canonically rescaled kernel after `n` pair-blocks is `R^{(n)}(K) = 4ⁿ [B K⁻¹ Bᵀ]⁻¹` (Definition
`def:qeguvcovarianceblock`, `canonBlock`). Then:

* `mass_block`: a quadratic internal mass `K = μ₀·1` is carried to `R^{(n)}(μ₀·1) = (4ⁿ μ₀)·1`, the running mass
  `μ_n = 4ⁿ μ₀` (with Theorem S1.35, `two_step_composition`, its two-step eigenvalue is `16`);
* `physical_pole`: with the block length `ℓ_n = 2ⁿ ℓ₀` of `n` pair-blocks, the physical pole
  `k_{*,n} = √(2μ_n)/ℓ_n = √(2μ₀)/ℓ₀` is independent of the blocking depth (`pole_invariant`).
-/

@[expose] public section

namespace QEG.PaperVN.BlockPole

open Matrix

variable {N c : ℕ}

/-- the normalized block average from `N` blocks of `c` fine sites to the `N` blocks -/
noncomputable def blockAvg (N c : ℕ) : Matrix (Fin N) (Fin N × Fin c) ℝ :=
  fun J i => if i.1 = J then 1 / Real.sqrt c else 0

/-- **The normalized average is a coisometry**, `B Bᵀ = 1`. -/
theorem blockAvg_mul_transpose (hc : 0 < c) : blockAvg N c * (blockAvg N c)ᵀ = 1 := by
  ext J J'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, blockAvg]
  by_cases h : J = J'
  · subst h
    rw [one_apply_eq, Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [one_div, ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg c)]
    field_simp
  · rw [one_apply_ne h]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases hb : b = J
    · subst hb; simp [h]
    · simp [hb]

/-- the canonically rescaled kernel after `n` pair-blocks, `R^{(n)}(K) = 4ⁿ [B K⁻¹ Bᵀ]⁻¹` -/
noncomputable def canonBlock {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (n : ℕ)
    (B : Matrix ι κ ℝ) (K : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  ((4 : ℝ) ^ n) • (B * K⁻¹ * Bᵀ)⁻¹

/-- **The running mass.** A quadratic internal mass `K = μ₀·1` blocked by a coisometry is the mass `4ⁿ μ₀`. -/
theorem mass_block {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (n : ℕ)
    {B : Matrix ι κ ℝ} (hB : B * Bᵀ = 1) {μ₀ : ℝ} (hμ : μ₀ ≠ 0) :
    canonBlock n B (μ₀ • (1 : Matrix κ κ ℝ)) = ((4 : ℝ) ^ n * μ₀) • 1 := by
  unfold canonBlock
  have hinv : (μ₀ • (1 : Matrix κ κ ℝ))⁻¹ = μ₀⁻¹ • 1 := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hC : B * (μ₀⁻¹ • (1 : Matrix κ κ ℝ)) * Bᵀ = μ₀⁻¹ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hB]
  have hinv2 : (μ₀⁻¹ • (1 : Matrix ι ι ℝ))⁻¹ = μ₀ • 1 := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  rw [hinv, hC, hinv2, smul_smul]

/-- **Proposition 3.20 (physical pole).** After `n` pair-blocks the block length is `ℓ_n = 2ⁿℓ₀` and a quadratic
internal mass is `μ_n = 4ⁿμ₀` (`mass_block`); the physical block pole `√(2μ_n)/ℓ_n` equals `√(2μ₀)/ℓ₀` at every
depth. -/
theorem physical_pole {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (n : ℕ)
    {B : Matrix ι κ ℝ} (hB : B * Bᵀ = 1) {μ₀ ℓ₀ : ℝ}
    (hμ : 0 < μ₀) (hℓ : 0 < ℓ₀) :
    ∃ μn ℓn : ℝ, canonBlock n B (μ₀ • (1 : Matrix κ κ ℝ)) = μn • 1 ∧ ℓn = 2 ^ n * ℓ₀ ∧
      Real.sqrt (2 * μn) / ℓn = Real.sqrt (2 * μ₀) / ℓ₀ :=
  ⟨4 ^ n * μ₀, 2 ^ n * ℓ₀, mass_block n hB hμ.ne', rfl, QEG.PaperV.BlockFlow.pole_invariant n hℓ⟩

/-- Proposition 3.20 for the normalized block average itself (`c` fine sites per block, `c > 0`). -/
theorem physical_pole_avg (n : ℕ) (hc : 0 < c) {μ₀ ℓ₀ : ℝ} (hμ : 0 < μ₀) (hℓ : 0 < ℓ₀) :
    ∃ μn ℓn : ℝ, canonBlock n (blockAvg N c) (μ₀ • (1 : Matrix (Fin N × Fin c) (Fin N × Fin c) ℝ)) = μn • 1 ∧
      ℓn = 2 ^ n * ℓ₀ ∧ Real.sqrt (2 * μn) / ℓn = Real.sqrt (2 * μ₀) / ℓ₀ :=
  physical_pole n (blockAvg_mul_transpose hc) hμ hℓ

end QEG.PaperVN.BlockPole
