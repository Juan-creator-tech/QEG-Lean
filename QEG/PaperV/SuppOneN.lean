module

public import Mathlib

/-!
# Paper V, Supplement S1: neutral pieces (Mathlib only)

* `character_gap`, `walsh_shells` (Thm S1.10): neutral copies of the `Certified` lemmas (the module
  `Certified` reaches the old layer).
* `source_ray` (Thm S1.12): `(3τ² + |S|²)² = 9τ⁴ + 6τ²|S|² + |S|⁴`, the source ray `(9, 6, 1)`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperV.SuppOneN

/-- **Quadratic character gap** (Thm S1.10): if `λ ≥ 0` bounds `A` from below and every nonzero
character weight is `≥ 1`, the fast Hessian `⊕_σ |σ| A` is bounded below by `λ`. -/
theorem character_gap {ι n : Type*} [Fintype ι] [Fintype n] (A : Matrix n n ℝ) (s : ι → ℝ)
    (hs : ∀ σ, 1 ≤ s σ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hA : ∀ v : n → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (x : ι → n → ℝ) :
    lam * ∑ σ, x σ ⬝ᵥ x σ ≤ ∑ σ, s σ * (x σ ⬝ᵥ (A *ᵥ x σ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 := hA (x σ)
  have h0 : 0 ≤ x σ ⬝ᵥ (A *ᵥ x σ) := le_trans (mul_nonneg hlam (by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)) h1
  nlinarith [hs σ]

/-- **Walsh shells of the cube** (Thm S1.10): seven nonzero characters, multiplicities
`(3, 3, 1)`; the fast subspace of the ten-component carrier has dimension `70`. -/
theorem walsh_shells :
    (Finset.univ.filter fun σ : Fin 3 → Bool => σ ≠ fun _ => false).card = 7 ∧
    (Finset.univ.filter fun σ : Fin 3 → Bool => (Finset.univ.filter fun i => σ i).card = 1).card = 3 ∧
    (Finset.univ.filter fun σ : Fin 3 → Bool => (Finset.univ.filter fun i => σ i).card = 2).card = 3 ∧
    (Finset.univ.filter fun σ : Fin 3 → Bool => (Finset.univ.filter fun i => σ i).card = 3).card = 1 ∧
    7 * 10 = 70 := by
  refine ⟨by decide, by decide, by decide, by decide, rfl⟩

/-- **Source ray** (Thm S1.12): `(3τ² + |S|²)² = 9τ⁴ + 6τ²|S|² + |S|⁴`. -/
theorem source_ray (τ s2 : ℝ) : (3 * τ ^ 2 + s2) ^ 2 = 9 * τ ^ 4 + 6 * τ ^ 2 * s2 + s2 ^ 2 := by
  ring

end QEG.PaperV.SuppOneN
