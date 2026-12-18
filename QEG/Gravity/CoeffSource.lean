module

public import Mathlib

/-!
# Quantum gravity, tanda 37: coefficient-level sources

The couplings of the block map are coefficients of normalized local monomials. The sources they
receive from one elimination of the fast block are bounded by the coefficient-level mixing
`β = 𝒦_q γ Y₄/4`, the largest vacuum norm of the fast factor of a normalized retained monomial
in the retained–fast vertex.

* `beta0_range`: at the carrier point `β₀ ≤ 5.95·10⁻⁹³`;
* `coeff_constant`: the imaginary-time expansion of the second-order term (orders `j ≤ 3`,
  Leibniz weights `2^{2j}`, six factorizations, fast gap `Δ ≥ 2`) gives the constant
  `6 (1/Δ + 4/Δ³ + 16/Δ⁵ + 64/Δ⁷) ≤ 12`;
* `canonical_coeff_carrier`: with `C_g = 13`, the canonical coefficients stay below
  `2.5·10⁻¹⁸³`, the residual below `5·10⁻¹⁸³`, and `8 C_g β₀² < μ₀`.
-/

@[expose] public section

namespace QEG.Gravity.CoeffSource

/-- **Coefficient-level mixing at the carrier point.** `𝒦_q γ Y₄/4 ≤ 5.95·10⁻⁹³`. -/
theorem beta0_range (γ K Y4 : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 5.228e-96) (_hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) (hY0 : 0 ≤ Y4) (hY : Y4 ≤ 505) : K * γ * (Y4 / 4) ≤ 5.95e-93 := by
  have h1 : K * γ ≤ 9.0001 * 5.228e-96 := mul_le_mul hK hγ hγ0 (by norm_num)
  have h2 : Y4 / 4 ≤ 505 / 4 := by linarith
  calc K * γ * (Y4 / 4) ≤ (9.0001 * 5.228e-96) * (505 / 4) :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ ≤ 5.95e-93 := by norm_num

/-- **The constant of the generated coefficients.** For a fast gap `Δ ≥ 2`,
`6 (1/Δ + 4/Δ³ + 16/Δ⁵ + 64/Δ⁷) ≤ 12`. -/
theorem coeff_constant (Δ : ℝ) (hΔ : 2 ≤ Δ) :
    6 * (1 / Δ + 4 / Δ ^ 3 + 16 / Δ ^ 5 + 64 / Δ ^ 7) ≤ 12 := by
  have h0 : (0 : ℝ) < 2 := by norm_num
  have h1 : 1 / Δ ≤ 1 / 2 := one_div_le_one_div_of_le h0 hΔ
  have h3 : 4 / Δ ^ 3 ≤ 4 / 2 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h0.le hΔ 3)
  have h5 : 16 / Δ ^ 5 ≤ 16 / 2 ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h0.le hΔ 5)
  have h7 : 64 / Δ ^ 7 ≤ 64 / 2 ^ 7 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h0.le hΔ 7)
  norm_num at h3 h5 h7
  linarith

/-- **Carrier-point bounds with `C_g = 13`.** For `β₀ ≤ 5.95·10⁻⁹³`:
`(16/3)·13·β₀² < 2.5·10⁻¹⁸³`, `(32/3)·13·β₀² < 5·10⁻¹⁸³` and `8·13·β₀² < 6.5·10⁻⁵²`. -/
theorem canonical_coeff_carrier (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 5.95e-93) :
    16 / 3 * 13 * β ^ 2 < 2.5e-183 ∧ 32 / 3 * 13 * β ^ 2 < 5e-183 ∧
      8 * 13 * β ^ 2 < 6.5e-52 := by
  have h : β ^ 2 ≤ (5.95e-93) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have a : (16 / 3 * 13 : ℝ) * (5.95e-93) ^ 2 < 2.5e-183 := by norm_num
  have b : (32 / 3 * 13 : ℝ) * (5.95e-93) ^ 2 < 5e-183 := by norm_num
  have c : (8 * 13 : ℝ) * (5.95e-93) ^ 2 < 6.5e-52 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

end QEG.Gravity.CoeffSource
