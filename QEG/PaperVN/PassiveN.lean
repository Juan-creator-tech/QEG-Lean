module

public import Mathlib
public import QEG.PaperV.Partials3

/-!
# Paper V, main Prop. 13.15: derivatives of the passive readout for a general spectral measure

For a finite spectral measure `μ_b` on `[0, ∞)` (the spectral theorem for `L ≥ 0`, CITED), with
`F(λ)‖b‖² = ∫ λ/(λ+s) dμ_b` (`Partials.passiveInt`):

* `passive_deriv`: `F′(λ)‖b‖² = ∫ s/(λ+s)² dμ_b`, and `passive_deriv_pos`: it is positive when `μ_b`
  charges `(0, ∞)` (`b ∉ Ker L`);
* `passive_second_deriv`: the derivative of `λ ↦ ∫ s/(λ+s)² dμ_b` is `−2∫ s/(λ+s)³ dμ_b`, negative under
  the same condition (`passive_second_deriv_neg`): `F″ < 0`.

The bounds `0 < F < 1`, the limits `F → μ_b({0})/‖b‖²` at `0` and `F → 1` at `∞` are `passive_bounds`,
`passive_lt_one`, `passive_tendsto_zero`, `passive_tendsto_top` (`PaperV/Partials3`); the full interval
`(0, 1)` is attained exactly when `μ_b({0}) = 0`, i.e. `b ⊥ Ker L`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace QEG.PaperVN.PassiveN

variable {μ : Measure ℝ}

theorem kernel_hasDerivAt {x s : ℝ} (h : 0 < x + s) :
    HasDerivAt (fun y => y / (y + s)) (s / (x + s) ^ 2) x := by
  have := (hasDerivAt_id' x).div ((hasDerivAt_id' x).add_const s) h.ne'
  convert this using 1; ring

theorem kernel'_hasDerivAt {x s : ℝ} (h : 0 < x + s) :
    HasDerivAt (fun y => s / (y + s) ^ 2) (-2 * s / (x + s) ^ 3) x := by
  have h2 : HasDerivAt (fun y => (y + s) ^ 2) (2 * (x + s)) x := by
    have := ((hasDerivAt_id' x).add_const s).pow 2
    convert this using 1; push_cast; ring
  have := (hasDerivAt_const x s).div h2 (pow_ne_zero 2 h.ne')
  convert this using 1; field_simp; ring

/-- **First derivative** of the passive readout. -/
theorem passive_deriv [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun x => ∫ s, x / (x + s) ∂μ) (∫ s, s / (L + s) ^ 2 ∂μ) L := by
  have hs : Ioi (L / 2) ∈ 𝓝 L := Ioi_mem_nhds (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun x s => x / (x + s))
    (F' := fun x s => s / (x + s) ^ 2) (bound := fun _ => 4 / L) hs ?_ ?_ ?_ ?_
    (integrable_const (μ := μ) _) ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Measurable fun s : ℝ => x / (x + s)).aestronglyMeasurable
  · exact QEG.PaperV.Partials.passiveKernel_integrable hsupp hL
  · exact (by fun_prop : Measurable fun s : ℝ => s / (L + s) ^ 2).aestronglyMeasurable
  · filter_upwards [hsupp] with s hs0 x hx
    have hx' : L / 2 < x := hx
    have hxs : 0 < x + s := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [sq_nonneg (x - s), sq_nonneg s]
  · filter_upwards [hsupp] with s hs0 x hx
    have hx' : L / 2 < x := hx
    exact kernel_hasDerivAt (by linarith)

/-- **`F′ > 0`** when the spectral measure charges `(0, ∞)`. -/
theorem passive_deriv_pos [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) (hb : μ (Ioi 0) ≠ 0)
    {L : ℝ} (hL : 0 < L) : 0 < ∫ s, s / (L + s) ^ 2 ∂μ := by
  have hint : Integrable (fun s => s / (L + s) ^ 2) μ := by
    refine Integrable.of_bound (C := 1 / L)
      (by fun_prop : Measurable fun s : ℝ => s / (L + s) ^ 2).aestronglyMeasurable ?_
    filter_upwards [hsupp] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hL]
    nlinarith [sq_nonneg s]
  have hnn : 0 ≤ᵐ[μ] fun s => s / (L + s) ^ 2 := by
    filter_upwards [hsupp] with s hs; positivity
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hb) (measure_mono ?_)
  intro s hs
  simp only [Function.mem_support]
  have : 0 < s := hs
  positivity

/-- **Second derivative** of the passive readout. -/
theorem passive_second_deriv [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun x => ∫ s, s / (x + s) ^ 2 ∂μ) (∫ s, -2 * s / (L + s) ^ 3 ∂μ) L := by
  have hs : Ioi (L / 2) ∈ 𝓝 L := Ioi_mem_nhds (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun x s => s / (x + s) ^ 2)
    (F' := fun x s => -2 * s / (x + s) ^ 3) (bound := fun _ => 8 / L ^ 2) hs ?_ ?_ ?_ ?_
    (integrable_const (μ := μ) _) ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Measurable fun s : ℝ => s / (x + s) ^ 2).aestronglyMeasurable
  · refine Integrable.of_bound (C := 1 / L)
      (by fun_prop : Measurable fun s : ℝ => s / (L + s) ^ 2).aestronglyMeasurable ?_
    filter_upwards [hsupp] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hL]
    nlinarith [sq_nonneg s]
  · exact (by fun_prop : Measurable fun s : ℝ => -2 * s / (L + s) ^ 3).aestronglyMeasurable
  · filter_upwards [hsupp] with s hs0 x hx
    have hx' : L / 2 < x := hx
    have hxs : 0 < x + s := by linarith
    rw [Real.norm_eq_abs, neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : L ^ 2 ≤ 4 * (x + s) ^ 2 := by nlinarith
    have h2 : s ≤ x + s := by linarith
    have : 0 ≤ (x + s) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul h2 h1 (by positivity) (by positivity)]
  · filter_upwards [hsupp] with s hs0 x hx
    have hx' : L / 2 < x := hx
    exact kernel'_hasDerivAt (by linarith)

/-- **`F″ < 0`** when the spectral measure charges `(0, ∞)`. -/
theorem passive_second_deriv_neg [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) (hb : μ (Ioi 0) ≠ 0)
    {L : ℝ} (hL : 0 < L) : ∫ s, -2 * s / (L + s) ^ 3 ∂μ < 0 := by
  have hint : Integrable (fun s => 2 * s / (L + s) ^ 3) μ := by
    refine Integrable.of_bound (C := 2 / L ^ 2)
      (by fun_prop : Measurable fun s : ℝ => 2 * s / (L + s) ^ 3).aestronglyMeasurable ?_
    filter_upwards [hsupp] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : L ^ 2 * s ≤ (L + s) ^ 3 := by nlinarith [sq_nonneg s, mul_nonneg hL.le hs, sq_nonneg L]
    nlinarith
  have hnn : 0 ≤ᵐ[μ] fun s => 2 * s / (L + s) ^ 3 := by
    filter_upwards [hsupp] with s hs; positivity
  have hpos : 0 < ∫ s, 2 * s / (L + s) ^ 3 ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hb) (measure_mono ?_)
    intro s hs
    simp only [Function.mem_support]
    have : 0 < s := hs
    positivity
  have e : (fun s => -2 * s / (L + s) ^ 3) = fun s => -(2 * s / (L + s) ^ 3) := by
    funext s; ring
  rw [e, integral_neg]; linarith

/-- **`F > 0`** when the spectral measure charges `(0, ∞)` (indeed whenever `μ_b ≠ 0`). -/
theorem passive_pos [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) (hb : μ (Ioi 0) ≠ 0)
    {L : ℝ} (hL : 0 < L) : 0 < QEG.PaperV.Partials.passiveInt μ L := by
  have hint := QEG.PaperV.Partials.passiveKernel_integrable hsupp hL
  have hnn : 0 ≤ᵐ[μ] QEG.PaperV.Partials.passiveKernel L := by
    filter_upwards [hsupp] with s hs
    unfold QEG.PaperV.Partials.passiveKernel; positivity
  unfold QEG.PaperV.Partials.passiveInt
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 hb) (measure_mono ?_)
  intro s hs
  simp only [Function.mem_support, QEG.PaperV.Partials.passiveKernel]
  have : 0 < s := hs
  positivity

end QEG.PaperVN.PassiveN
