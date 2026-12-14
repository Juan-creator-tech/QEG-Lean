module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Prop. 7.4: the fundamental solution `1/(4πr)` of `-Δ` (part 1)

The static tails use that `1/(4πr)` is the fundamental solution of `-Δ` in three
dimensions. The proof is by regularization: `G_ε(x) = 1/(4π √(r² + ε²))`.

`-Δ G_ε = η_ε` with `η_ε = 3ε²/(4π (r²+ε²)^{5/2})`, and `η_ε` is an approximate identity.
This file proves its normalization:

* `hasDerivAt_F`, `tendsto_F`: the radial antiderivative `r³/(r²+ε²)^{3/2}` and its limit `1`.
* `radial_eta`: `∫₀^∞ r² η_ε = 1/(4π)`.
* `volume_ball_three`: the unit ball of `ℝ³` has volume `4π/3` (from Mathlib's Gamma formula).
* `integral_eta`: `∫_{ℝ³} η_ε = 1`, by polar coordinates.
-/

namespace QEG.Green

open MeasureTheory Filter Topology Real Set

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `η_ε(r) = 3ε²/(4π (r²+ε²)^{5/2})`. -/
noncomputable def η (ε : ℝ) (r : ℝ) : ℝ := 3 * ε ^ 2 / (4 * π * ((r ^ 2 + ε ^ 2) ^ 2 * √(r ^ 2 + ε ^ 2)))

/-- The radial antiderivative `r³ / (r²+ε²)^{3/2}`. -/
noncomputable def F (ε r : ℝ) : ℝ := r ^ 3 / ((r ^ 2 + ε ^ 2) * √(r ^ 2 + ε ^ 2))

theorem hasDerivAt_F {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    HasDerivAt (F ε) (3 * ε ^ 2 * r ^ 2 / ((r ^ 2 + ε ^ 2) ^ 2 * √(r ^ 2 + ε ^ 2))) r := by
  have hs : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hq : 0 < √(r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
  have h2 : HasDerivAt (fun r : ℝ => √(r ^ 2 + ε ^ 2)) (2 * r / (2 * √(r ^ 2 + ε ^ 2))) r :=
    h1.sqrt hs.ne'
  have h3 : HasDerivAt (F ε) _ r := (hasDerivAt_pow 3 r).fun_div (h1.fun_mul h2) (mul_pos hs hq).ne'
  refine h3.congr_deriv ?_
  have hsq : √(r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt hs.le
  set q := √(r ^ 2 + ε ^ 2) with hqdef
  rw [div_eq_div_iff (by positivity) (by positivity)]
  push_cast
  field_simp
  linear_combination r ^ 4 * hsq

theorem tendsto_F (ε : ℝ) : Tendsto (F ε) atTop (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ => ε ^ 2 / r ^ 2) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := ε ^ 2)).div_atTop (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun r : ℝ => ((√(1 + ε ^ 2 / r ^ 2))⁻¹) ^ 3) atTop (𝓝 1) := by
    have := ((((tendsto_const_nhds (x := (1 : ℝ))).add h1).sqrt).inv₀ (by simp)).pow 3
    simpa using this
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hs : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hsq : √(r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt hs.le
  have hq : 0 < √(r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hs
  have e1 : √(1 + ε ^ 2 / r ^ 2) = √(r ^ 2 + ε ^ 2) / r := by
    rw [show 1 + ε ^ 2 / r ^ 2 = (r ^ 2 + ε ^ 2) / r ^ 2 by field_simp,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr.le]
  rw [e1, F, inv_div, div_pow]
  congr 1
  rw [show √(r ^ 2 + ε ^ 2) ^ 3 = √(r ^ 2 + ε ^ 2) ^ 2 * √(r ^ 2 + ε ^ 2) by ring, hsq]

theorem F_zero (ε : ℝ) : F ε 0 = 0 := by simp [F]

/-- The radial integral `∫₀^∞ r² η_ε(r) dr = 1/(4π)`. -/
theorem radial_eta {ε : ℝ} (hε : ε ≠ 0) :
    ∫ y in Ioi (0 : ℝ), y ^ 2 * η ε y = 1 / (4 * π) := by
  have hd : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (F ε)
      (3 * ε ^ 2 * y ^ 2 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2))) y :=
    fun y _ => hasDerivAt_F hε y
  have hpos : ∀ y ∈ Ioi (0 : ℝ), 0 ≤ 3 * ε ^ 2 * y ^ 2 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2)) :=
    fun y _ => by positivity
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos (tendsto_F ε)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint (tendsto_F ε)
  rw [F_zero, sub_zero] at hI
  have e : (fun y => y ^ 2 * η ε y) = fun y => (1 / (4 * π)) *
      (3 * ε ^ 2 * y ^ 2 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2))) := by
    funext y; simp only [η]; field_simp
  rw [e, integral_const_mul, hI, mul_one]

/-- The unit ball of `ℝ³` has volume `4π/3`. -/
theorem volume_ball_three : (volume : Measure E3).real (Metric.ball 0 1) = 4 * π / 3 := by
  rw [measureReal_def, EuclideanSpace.volume_ball]
  have hG : Real.Gamma ((Fintype.card (Fin 3) : ℝ) / 2 + 1) = 3 / 4 * √π := by
    rw [Fintype.card_fin, show ((3 : ℕ) : ℝ) / 2 + 1 = 3 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG, Fintype.card_fin]
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp
  exact hsq

/-- **`∫_{ℝ³} η_ε = 1`.** -/
theorem integral_eta {ε : ℝ} (hε : ε ≠ 0) : ∫ x : E3, η ε ‖x‖ = 1 := by
  rw [integral_fun_norm_addHaar volume (η ε), finrank_euclideanSpace, Fintype.card_fin,
    volume_ball_three]
  simp only [smul_eq_mul]
  rw [show (3 - 1 : ℕ) = 2 from rfl, radial_eta hε]
  field_simp
  ring

end QEG.Green
