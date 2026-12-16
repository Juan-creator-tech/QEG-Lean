module

public import QEG.Gravity.RemainderTransfer
public import QEG.Gravity.Remainder

/-!
# Quantum gravity, tanda 33: the flow window and the return from the complete remainder

`FlowContraction.fourth_order_remainder` bounds the remainder of the Feshbach operator after third
order on the whole fast space by `V⁴/Δ³`, with `V = 6D⁴Ux⁴` the bound of the quartic insertion on
the states of at most eight fast quanta. This file uses that complete bound, which needs no
restriction to the pair channel, for the two places where the remainder enters.

* `positive_flow_eta`: the relative remainder `𝔎 (V/U) (V/Δ)³` is at most `10⁻¹²⁰` for every
  extraction norm `𝔎 ≤ 10³⁰`;
* `carrier_flow_positive`: with it, the window of `master_flow_v3` holds over `143` block steps;
* `positive_moment_carrier`: a remainder `|R| ≤ 𝔎₀ V⁴/Δ³`, `𝔎₀ ≤ 1`, of the trace quartic
  coefficient shifts the Cayley generator by `|R|/(2𝒥u²) < 2.6·10⁻¹⁴⁹`;
* `positive_alpha_carrier`: the closed return moves by less than `2.4·10⁻¹⁵³`.
-/

@[expose] public section

namespace QEG.Gravity.ReturnPositivity

/-- The coefficient `c = 6D⁴x⁴` of the insertion bound `V = cU`, `D = 42`, `x² ≤ 18`. -/
theorem coeff_bound (x : ℝ) (hx : x ^ 2 ≤ 18) :
    0 ≤ (42 : ℝ) ^ 4 * (6 * x ^ 4) ∧ (42 : ℝ) ^ 4 * (6 * x ^ 4) ≤ 6.05e9 := by
  have hx4 : x ^ 4 ≤ 324 := by nlinarith [sq_nonneg x]
  refine ⟨by positivity, ?_⟩
  have : (42 : ℝ) ^ 4 * (6 * x ^ 4) ≤ (42 : ℝ) ^ 4 * (6 * 324) := by gcongr
  linarith [show (42 : ℝ) ^ 4 * (6 * 324) ≤ 6.05e9 by norm_num]

/-- **Relative remainder for the flow.** `𝔎 (V/U)(V/Δ)³ ≤ 10⁻¹²⁰` for `𝔎 ≤ 10³⁰`. -/
theorem positive_flow_eta (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (hx : x ^ 2 ≤ 18)
    (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 3 ≤ 1e-120 := by
  obtain ⟨c0, c1⟩ := coeff_bound x hx
  set c := (42 : ℝ) ^ 4 * (6 * x ^ 4)
  have hΔ0 : 0 < Δ := by linarith
  have he : c * U / Δ ≤ 1.6e-85 := by
    rw [div_le_iff₀ hΔ0]
    have : c * U ≤ 6.05e9 * 5e-95 := mul_le_mul c1 hU hU0 (by norm_num)
    nlinarith
  have he0 : 0 ≤ c * U / Δ := by positivity
  have he3 : (c * U / Δ) ^ 3 ≤ (1.6e-85) ^ 3 := pow_le_pow_left₀ he0 he 3
  calc K * c * (c * U / Δ) ^ 3 ≤ 1e30 * 6.05e9 * (1.6e-85) ^ 3 := by
        apply mul_le_mul (mul_le_mul hK c1 c0 (by norm_num)) he3 (by positivity) (by positivity)
    _ ≤ 1e-120 := by norm_num

/-- **The flow window from the complete remainder.** -/
theorem carrier_flow_positive (U x Δ K η : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) (hη0 : 0 ≤ η)
    (hη : η ≤ K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U / Δ) ^ 3) :
    ∃ M : ℕ, 143 ≤ M ∧ (M : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ M ≤ 11 / 10 :=
  Remainder.carrier_window U η hUlo hU hη0
    (hη.trans (positive_flow_eta U x Δ K (by linarith) hU hx hΔ _hK0 hK))

/-- **Moment shift from the complete remainder.** With `|R| ≤ 𝔎₀ V⁴/Δ³`, `V = cU`, `𝔎₀ ≤ 1`,
`𝒥 ≥ 8.3·10⁻³`, `4.7·10⁻⁹⁵ ≤ U ≤ 5·10⁻⁹⁵`, `Δ ≥ 2`: `|R|/(2𝒥U²) < 2.6·10⁻¹⁴⁹`. -/
theorem positive_moment_carrier (U x Δ J K₀ R : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (hJ : 8.3e-3 ≤ J) (_hK0 : 0 ≤ K₀) (hK : K₀ ≤ 1)
    (hR : |R| ≤ K₀ * ((42 : ℝ) ^ 4 * (6 * x ^ 4) * U) ^ 4 / Δ ^ 3) :
    |R| / (2 * J * U ^ 2) < 2.6e-149 := by
  obtain ⟨c0, c1⟩ := coeff_bound x hx
  set c := (42 : ℝ) ^ 4 * (6 * x ^ 4)
  have hU0 : 0 < U := by linarith
  have hΔ0 : 0 < Δ := by linarith
  have hJ0 : 0 < J := by linarith
  have hD : 0 < 2 * J * U ^ 2 := by positivity
  -- `(cU)⁴/Δ³ / (2JU²) = c⁴ U² / (2 J Δ³)`
  have heq : K₀ * (c * U) ^ 4 / Δ ^ 3 / (2 * J * U ^ 2) = K₀ * c ^ 4 * U ^ 2 / (2 * J * Δ ^ 3) := by
    field_simp
  have h1 : |R| / (2 * J * U ^ 2) ≤ K₀ * c ^ 4 * U ^ 2 / (2 * J * Δ ^ 3) := by
    rw [← heq]; exact div_le_div_of_nonneg_right hR hD.le
  have hc4 : c ^ 4 ≤ (6.05e9) ^ 4 := pow_le_pow_left₀ c0 c1 4
  have hU2 : U ^ 2 ≤ (5e-95) ^ 2 := pow_le_pow_left₀ hU0.le hU 2
  have hΔ3 : (2 : ℝ) ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ (by norm_num) hΔ 3
  have hnum : K₀ * c ^ 4 * U ^ 2 ≤ 1 * (6.05e9) ^ 4 * (5e-95) ^ 2 :=
    mul_le_mul (mul_le_mul hK hc4 (by positivity) (by norm_num)) hU2 (by positivity)
      (by positivity)
  have hden : 2 * 8.3e-3 * (2 : ℝ) ^ 3 ≤ 2 * J * Δ ^ 3 := by
    have := mul_le_mul hJ hΔ3 (by norm_num) hJ0.le
    nlinarith
  have h2 : K₀ * c ^ 4 * U ^ 2 / (2 * J * Δ ^ 3) ≤
      1 * (6.05e9) ^ 4 * (5e-95) ^ 2 / (2 * 8.3e-3 * (2 : ℝ) ^ 3) :=
    div_le_div₀ (by norm_num) hnum (by norm_num) hden
  have h3 : 1 * (6.05e9 : ℝ) ^ 4 * (5e-95) ^ 2 / (2 * 8.3e-3 * (2 : ℝ) ^ 3) < 2.6e-149 := by
    norm_num
  linarith

/-- **Return from the complete remainder.** With `0.0072451868 ≤ z ≤ 0.0072451869`, `q ≥ 11.975`
and `|q' - q| ≤ 2.6·10⁻¹⁴⁹`, `|α⁻¹(q') - α⁻¹(q)| < 2.4·10⁻¹⁵³`. -/
theorem positive_alpha_carrier (z q q' : ℝ) (hz1 : 0.0072451868 ≤ z) (hz2 : z ≤ 0.0072451869)
    (hq : 11.975 ≤ q) (hδ : |q' - q| ≤ 2.6e-149) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 2.4e-153 := by
  obtain ⟨d1, d2⟩ := abs_le.1 hδ
  have hq' : 11.97 ≤ q' := by linarith
  have hz0 : 0 < z := by linarith
  have hA : 1.0867 ≤ 1 + z * q := by nlinarith
  have hB : 1.0867 ≤ 1 + z * q' := by nlinarith
  rw [RemainderTransfer.return_shift z q q' (by linarith) (by linarith), abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * z ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + z * q) * (1 + z * q'))]
  have hAB : 1.0867 * 1.0867 ≤ (1 + z * q) * (1 + z * q') :=
    mul_le_mul hA hB (by norm_num) (by linarith)
  have hqq : |q - q'| ≤ 2.6e-149 := by rw [abs_sub_comm]; exact hδ
  have hz2' : z ^ 2 ≤ 0.0072451869 ^ 2 := pow_le_pow_left₀ hz0.le hz2 2
  rw [div_lt_iff₀ (by positivity)]
  have hnum : 2 * z ^ 2 * |q - q'| ≤ 2 * 0.0072451869 ^ 2 * 2.6e-149 := by
    have := mul_le_mul hz2' hqq (abs_nonneg _) (by positivity)
    nlinarith
  nlinarith

end QEG.Gravity.ReturnPositivity
