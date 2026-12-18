module

public import Mathlib

/-!
# Paper IV, Section 5: topological structure of particle-like states

* The orbit of an unoriented axis (charged coordinate, half-turn and quarter-turn):
  `director_charged_coordinate`.
* Flat unitary characters of a `ℤ₂` fundamental group: `z2_characters`.
-/

@[expose] public section

open Real

namespace QEG.PaperIV

/-- **Flat unitary characters of a `ℤ₂` fundamental group**: exactly `χ(g) = ±1`, and `χ(g²) = 1`. -/
theorem z2_characters (χ : Multiplicative (ZMod 2) →* ℂˣ) :
    ((χ (Multiplicative.ofAdd 1) : ℂ) = 1 ∨ (χ (Multiplicative.ofAdd 1) : ℂ) = -1) ∧
    χ (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) = 1 := by
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hsq : χ (Multiplicative.ofAdd 1) * χ (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, h2, map_one]
  refine ⟨?_, by rw [h2, map_one]⟩
  have : ((χ (Multiplicative.ofAdd 1) : ℂ)) * (χ (Multiplicative.ofAdd 1) : ℂ) = 1 := by
    rw [← Units.val_mul, hsq, Units.val_one]
  have := mul_self_eq_one_iff.mp this
  exact this

/-- **The orbit of an unoriented axis** (charged coordinate): reversing the transverse frame
conjugates `Y = S₁₁ − S₂₂ + 2I S₁₂`, and the half-turn `diag(1,−1)` anticommutes with the
quarter-turn `I`. -/
theorem director_charged_coordinate (S₁₁ S₂₂ S₁₂ : ℝ) :
    ((S₁₁ - S₂₂ : ℝ) + 2 * Complex.I * (-S₁₂ : ℝ)) = starRingEnd ℂ ((S₁₁ - S₂₂ : ℝ) + 2 * Complex.I * S₁₂) ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, -1; 1, 0]
      = -(!![0, -1; 1, 0] * !![1, 0; 0, -1]) := by
  constructor
  · apply Complex.ext <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

end QEG.PaperIV
