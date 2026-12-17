module

public import Mathlib

/-!
# Paper V, Section 13: formation and exterior readings of the static carrier

* Prop. 13.1 (field-energy partition of a homogeneous ball): `ball_interior_energy`,
  `ball_exterior_energy`, `five_sixths`.
* Thm. 13.2 (readout coefficient), items (b) and (d): `ball_potential_mean`,
  `comoving_friedmann`.
* Prop. 13.3 (convex mixture): `coherent_coefficient`, `convex_mixture`.
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral

namespace QEG.PaperV

/-! ## Prop. 13.1: complete field-energy partition of a homogeneous ball -/

/-- **Interior field energy** `∫₀^R (κ/2) (Q r/(4πκR³))² 4π r² dr = (1/10) Q²/(4πκR)`. -/
theorem ball_interior_energy (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, κ / 2 * (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2) =
      1 / 10 * (Q ^ 2 / (4 * π * κ * R)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ r : ℝ, κ / 2 * (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2) =
      Q ^ 2 / (8 * π * κ * R ^ 6) * r ^ 4 := by
    intro r; field_simp; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

/-- **Exterior field energy** `∫_R^∞ (κ/2) (Q/(4πκr²))² 4π r² dr = ½ Q²/(4πκR)`. -/
theorem ball_exterior_energy (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    ∫ r in Ioi R, κ / 2 * (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2) =
      1 / 2 * (Q ^ 2 / (4 * π * κ * R)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ r ∈ Ioi R, κ / 2 * (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2) =
      Q ^ 2 / (8 * π * κ) * r ^ (-2 : ℝ) := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    rw [rpow_neg hr0.le, rpow_two]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hR]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
  field_simp
  ring

/-- **The partition** `U_form = (3/5) Q²/(4πκR)`, `U_ext/U_form = 5/6`, `U_int/U_form = 1/6`. -/
theorem five_sixths (U : ℝ) (hU : U ≠ 0) :
    1 / 10 * U + 1 / 2 * U = 3 / 5 * U ∧ (1 / 2 * U) / (3 / 5 * U) = 5 / 6 ∧
      (1 / 10 * U) / (3 / 5 * U) = 1 / 6 := by
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## Thm. 13.2: readout coefficient of a determination -/

/-- (b) **The conjugate responses.** The interior potential of the ball,
`φ = Q(3R² - r²)/(8πκR³)`, has volume mean `(6/5) Q/(4πκR) = dU_form/dQ` and boundary value
`Q/(4πκR) = dU_ext/dQ`. -/
theorem ball_potential_mean (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    (∫ r in (0 : ℝ)..R, Q * (3 * R ^ 2 - r ^ 2) / (8 * π * κ * R ^ 3) * (4 * π * r ^ 2)) /
        (4 * π * R ^ 3 / 3) = 6 / 5 * (Q / (4 * π * κ * R)) ∧
      Q * (3 * R ^ 2 - R ^ 2) / (8 * π * κ * R ^ 3) = Q / (4 * π * κ * R) ∧
      HasDerivAt (fun q => 3 / 5 * (q ^ 2 / (4 * π * κ * R))) (6 / 5 * (Q / (4 * π * κ * R))) Q ∧
      HasDerivAt (fun q => 1 / 2 * (q ^ 2 / (4 * π * κ * R))) (Q / (4 * π * κ * R)) Q := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, by field_simp; ring, ?_, ?_⟩
  · have e : ∀ r : ℝ, Q * (3 * R ^ 2 - r ^ 2) / (8 * π * κ * R ^ 3) * (4 * π * r ^ 2) =
        Q / (2 * κ * R ^ 3) * (3 * R ^ 2 * r ^ 2 - r ^ 4) := by
      intro r; field_simp; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    · field_simp; ring
    · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    · exact (continuous_pow 4).intervalIntegrable _ _
  · have h := ((hasDerivAt_pow 2 Q).div_const (4 * π * κ * R)).const_mul (3 / 5)
    convert h using 1; push_cast; ring
  · have h := ((hasDerivAt_pow 2 Q).div_const (4 * π * κ * R)).const_mul (1 / 2)
    convert h using 1; push_cast; ring

/-- (d) **Expansion of a comoving ball.** Energy conservation
`(3/10) M R₀² ȧ² - (3/5) G M²/(a R₀) = E` gives `H² = (8πG/3) ρ - K c²/a²` with
`ρ = 3M/(4πR₀³a³)` and `K = -10E/(3 M c² R₀²)`. -/
theorem comoving_friedmann (G M R0 a da E c : ℝ) (hM : M ≠ 0) (hR : R0 ≠ 0) (ha : a ≠ 0)
    (hc : c ≠ 0) (henergy : 3 / 10 * M * R0 ^ 2 * da ^ 2 - 3 / 5 * G * M ^ 2 / (a * R0) = E) :
    (da / a) ^ 2 = 8 * π * G / 3 * (3 * M / (4 * π * R0 ^ 3 * a ^ 3)) -
      (-(10 * E) / (3 * M * c ^ 2 * R0 ^ 2)) * c ^ 2 / a ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [← henergy]
  field_simp
  ring

/-! ## Prop. 13.3: convex mixture of the two determinations -/

/-- **The coherent coefficient** of a source element with exterior fraction `e`:
`[(1 - e)(3/5) + e/2]/(3/5) = 1 - e/6`. -/
theorem coherent_coefficient (e : ℝ) : ((1 - e) * (3 / 5) + e * (1 / 2)) / (3 / 5) = 1 - e / 6 := by
  ring

/-- **Convex mixture.** A positively weighted average of the coefficients `1 - eᵢ/6` with
`eᵢ ∈ [0,1]` is `1 - f/6` with `f` the weighted exterior fraction, and lies in `[5/6, 1]`. -/
theorem convex_mixture {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) (he : ∀ i ∈ s, 0 ≤ e i ∧ e i ≤ 1) :
    let f := (∑ i ∈ s, w i * e i) / ∑ i ∈ s, w i
    (∑ i ∈ s, w i * (1 - e i / 6)) / ∑ i ∈ s, w i = 1 - f / 6 ∧
      5 / 6 ≤ 1 - f / 6 ∧ 1 - f / 6 ≤ 1 := by
  intro f
  have hf0 : 0 ≤ f := div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (he i hi).1)
    hW.le
  have hf1 : f ≤ 1 := by
    rw [div_le_one hW]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hw i hi, (he i hi).2]
  refine ⟨?_, by linarith, by linarith⟩
  simp only [f]
  rw [show (∑ i ∈ s, w i * (1 - e i / 6)) = ∑ i ∈ s, w i - (∑ i ∈ s, w i * e i) / 6 by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring]
  field_simp

end QEG.PaperV
