module

public import QEG.N.Gravity.FeshbachSeries

/-!
# Quantum gravity, tanda 24: transfer of the ultraviolet remainder (Paper V)

With the one-insertion factor `ε₁ = 54 R₀² U₀ 𝔍₁` (the relative size of one step of the quartic
beta map at second order, `R₀ = 9`, `𝔍₁ = 7/512`), `feshbach_higher_order` bounds the
degree-at-least-three fractional quartic remainder per block step by `η₃ ≤ 𝔎₀ ε₁²/(1 - ε₁)`.
This file evaluates the bound and its transfer to the fine-structure return:

* `insertion_value`: `ε₁ ≤ 2.814·10⁻⁹³` at the carrier point;
* `eta3_carrier`: `η₃ ≤ 7.92·10⁻¹⁸⁶` for `𝔎₀ ≤ 1`, and `η₃ ≤ 10⁻¹²⁰` for every `𝔎₀ ≤ 10³⁰`
  (the hypothesis of `carrier_window`);
* `moment_shift`: a remainder `R` of the trace quartic coefficient shifts the Cayley generator
  `q = 1 + δ₂/2`, `δ₂ = -δu/(𝒥 u²)`, by `|R|/(2𝒥u²)`;
* `moment_carrier`: the shift of `q` at the carrier point is below `2.1·10⁻⁸⁹`;
* `return_shift`: `α⁻¹(q') - α⁻¹(q) = 2z²(q - q')/((1 + zq)(1 + zq'))`;
* `alpha_remainder_carrier`: at the carrier point the remainder moves `α_ret⁻¹` by less than
  `1.9·10⁻⁹³`.
-/

@[expose] public section

namespace QEG.N.Gravity.RemainderTransfer

/-- **One-insertion factor at the carrier point.** -/
theorem insertion_value (U : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 4.7049e-95) :
    0 ≤ 54 * 9 ^ 2 * U * (7 / 512) ∧ 54 * 9 ^ 2 * U * (7 / 512) ≤ 2.814e-93 := by
  constructor
  · positivity
  · nlinarith

/-- **Per-step remainder of degree three and higher.** `η₃ ≤ 𝔎₀ ε₁²/(1 - ε₁)` is at most
`7.92·10⁻¹⁸⁶` for `𝔎₀ ≤ 1` and at most `10⁻¹²⁰` for `𝔎₀ ≤ 10³⁰`. -/
theorem eta3_carrier (U K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 4.7049e-95) (hK0 : 0 ≤ K) :
    (K ≤ 1 → K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512))
      ≤ 7.92e-186) ∧
    (K ≤ 1e30 → K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512))
      ≤ 1e-120) := by
  obtain ⟨e0, e1⟩ := insertion_value U hU0 hU
  set ε := 54 * 9 ^ 2 * U * (7 / 512) with hε
  have hden : (0.99 : ℝ) ≤ 1 - ε := by linarith
  have hd0 : 0 < 1 - ε := by linarith
  have hsq : ε ^ 2 ≤ 2.814e-93 ^ 2 := pow_le_pow_left₀ e0 e1 2
  constructor
  · intro hK
    rw [div_le_iff₀ hd0]
    have : K * ε ^ 2 ≤ 1 * 2.814e-93 ^ 2 := mul_le_mul hK hsq (sq_nonneg _) (by norm_num)
    nlinarith
  · intro hK
    rw [div_le_iff₀ hd0]
    have : K * ε ^ 2 ≤ 1e30 * 2.814e-93 ^ 2 := mul_le_mul hK hsq (sq_nonneg _) (by norm_num)
    nlinarith

/-- **Shift of the Cayley generator.** With `q = 1 + δ₂/2` and `δ₂ = -δu/(𝒥 u²)`, adding `R` to
the second-depth coefficient `δu` changes `q` by `-R/(2𝒥u²)`. -/
theorem moment_shift (δu R J u : ℝ) (hJ : J ≠ 0) (hu : u ≠ 0) :
    (1 + (-(δu + R) / (J * u ^ 2)) / 2) - (1 + (-δu / (J * u ^ 2)) / 2)
      = -R / (2 * J * u ^ 2) := by
  field_simp
  ring

/-- **Shift of the closed return.** -/
theorem return_shift (z q q' : ℝ) (hq : 0 < 1 + z * q) (hq' : 0 < 1 + z * q') :
    (1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))
      = 2 * z ^ 2 * (q - q') / ((1 + z * q) * (1 + z * q')) := by
  field_simp
  ring

/-- **Moment shift at the carrier point.** `η₃/(𝒥_τ(0) U₀) < 2.1·10⁻⁸⁹` for `η₃ ≤ 7.92·10⁻¹⁸⁶`,
`𝒥_τ(0) ≥ 8.3·10⁻³` and `U₀ ≥ 4.7·10⁻⁹⁵`. -/
theorem moment_carrier (η J U : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 7.92e-186) (hJ : 8.3e-3 ≤ J)
    (hU : 4.7e-95 ≤ U) : η / (J * U) < 2.1e-89 := by
  have hJU : 8.3e-3 * 4.7e-95 ≤ J * U := mul_le_mul hJ hU (by norm_num) (by linarith)
  have h0 : 0 < J * U := lt_of_lt_of_le (by norm_num) hJU
  rw [div_lt_iff₀ h0]
  nlinarith

/-- **Remainder of the fine-structure return at the carrier point.** With
`0.0072451868 ≤ z ≤ 0.0072451869`, `q ≥ 11.975` and `|q' - q| ≤ 2.1·10⁻⁸⁹`,
`|α⁻¹(q') - α⁻¹(q)| < 1.9·10⁻⁹³`. -/
theorem alpha_remainder_carrier (z q q' : ℝ) (hz1 : 0.0072451868 ≤ z) (hz2 : z ≤ 0.0072451869)
    (hq : 11.975 ≤ q) (hδ : |q' - q| ≤ 2.1e-89) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 1.9e-93 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hq' : 11.97 ≤ q' := by linarith
  have hz0 : 0 < z := by linarith
  have hA : 1.0867 ≤ 1 + z * q := by nlinarith
  have hB : 1.0867 ≤ 1 + z * q' := by nlinarith
  rw [return_shift z q q' (by linarith) (by linarith), abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * z ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + z * q) * (1 + z * q'))]
  have hAB : 1.0867 * 1.0867 ≤ (1 + z * q) * (1 + z * q') :=
    mul_le_mul hA hB (by norm_num) (by linarith)
  have hqq : |q - q'| ≤ 2.1e-89 := by rw [abs_sub_comm]; exact hδ
  have hz2' : z ^ 2 ≤ 0.0072451869 ^ 2 := pow_le_pow_left₀ hz0.le hz2 2
  rw [div_lt_iff₀ (by positivity)]
  have hnum : 2 * z ^ 2 * |q - q'| ≤ 2 * 0.0072451869 ^ 2 * 2.1e-89 := by
    have := mul_le_mul hz2' hqq (abs_nonneg _) (by positivity)
    nlinarith
  nlinarith

end QEG.N.Gravity.RemainderTransfer
