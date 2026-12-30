module

public import Mathlib

/-!
# Paper V, main Cor. 13.16: the completely monotone kernel of the passive readout

For a finite spectral measure `μ_b` on `[0, ∞)` and `z > 0`:

* `laplace_pole`: `s/(z+s) = ∫₀^∞ e^{−zt} s e^{−st} dt` for `s ≥ 0`;
* `passive_laplace`: `∫ z/(z+s) dμ_b = μ_b(ℝ) − ∫₀^∞ e^{−zt} k(t) dt` with
  `k(t) = ∫ s e^{−st} dμ_b(s) ≥ 0` (`kernel_nonneg`): divided by `‖b‖² = μ_b(ℝ)`, `F(z) = 1 − ∫e^{−zt}k_M`.
  The atom at `s = 0` contributes `z/z = 1` to the first integral and nothing to `k`.

Both sides are analytic on `Re z > 0` (Stieltjes and Laplace transforms of positive measures), so the
identity on `z > 0` extends there (identity theorem, CITED with the spectral theorem).
-/

@[expose] public section

open MeasureTheory Set Real

namespace QEG.PaperVN.PassiveKernelN

/-- **The pole as a Laplace transform.** -/
theorem laplace_pole {z s : ℝ} (hz : 0 < z) (hs : 0 ≤ s) :
    ∫ t in Ioi (0 : ℝ), exp (-z * t) * (s * exp (-s * t)) = s / (z + s) := by
  have e : (fun t : ℝ => exp (-z * t) * (s * exp (-s * t))) = fun t => s * exp (-(z + s) * t) := by
    funext t; rw [mul_left_comm, ← exp_add]; ring_nf
  rw [e, integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  have : -s + -z ≠ 0 := by linarith
  have h2 : z + s ≠ 0 := by linarith
  simp only [mul_zero, Real.exp_zero]
  field_simp

/-- The kernel `k(t) = ∫ s e^{−st} dμ_b` is nonnegative. -/
theorem kernel_nonneg {μ : Measure ℝ} (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) (t : ℝ) :
    0 ≤ ∫ s, s * exp (-s * t) ∂μ :=
  integral_nonneg_of_ae (by filter_upwards [hsupp] with s hs; positivity)

/-- **The passive readout as one minus a Laplace transform of a positive kernel.** -/
theorem passive_laplace {μ : Measure ℝ} [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) {z : ℝ}
    (hz : 0 < z) :
    ∫ s, z / (z + s) ∂μ =
      (μ univ).toReal - ∫ t in Ioi (0 : ℝ), exp (-z * t) * ∫ s, s * exp (-s * t) ∂μ := by
  set f : ℝ → ℝ → ℝ := fun s t => exp (-z * t) * (s * exp (-s * t))
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (μ.prod (volume.restrict (Ioi 0))) :=
    (by unfold f; fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable
  have hsec : ∀ᵐ s ∂μ, Integrable (f s) (volume.restrict (Ioi 0)) := by
    filter_upwards [hsupp] with s hs
    have : f s = fun t => s * exp (-(z + s) * t) := by
      funext t; unfold f; rw [mul_left_comm, ← exp_add]; ring_nf
    rw [this]
    exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul s
  have hnorm : ∀ᵐ s ∂μ, ∫ t in Ioi (0 : ℝ), ‖f s t‖ = s / (z + s) := by
    filter_upwards [hsupp] with s hs
    have : (fun t : ℝ => ‖f s t‖) = fun t => exp (-z * t) * (s * exp (-s * t)) := by
      funext t; unfold f; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [this, laplace_pole hz hs]
  have hint : Integrable (Function.uncurry f) (μ.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨hsec, ?_⟩
    refine Integrable.of_bound (C := 1) hmeas.norm.integral_prod_right' ?_
    filter_upwards [hnorm, hsupp] with s h hs
    have h' : ∫ y in Ioi (0 : ℝ), ‖Function.uncurry f (s, y)‖ = s / (z + s) := h
    rw [Real.norm_eq_abs, h', abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith
  have hswap := integral_integral_swap hint
  have hin : ∀ᵐ s ∂μ, ∫ t in Ioi (0 : ℝ), f s t = s / (z + s) := by
    filter_upwards [hsupp] with s hs using laplace_pole hz hs
  have h1 : ∫ s, (∫ t in Ioi (0 : ℝ), f s t) ∂μ = ∫ s, s / (z + s) ∂μ := integral_congr_ae hin
  have h2 : ∀ t, ∫ s, f s t ∂μ = exp (-z * t) * ∫ s, s * exp (-s * t) ∂μ := by
    intro t; unfold f; rw [integral_const_mul]
  simp_rw [h2] at hswap
  rw [h1] at hswap
  have hsplit : ∀ᵐ s ∂μ, z / (z + s) = 1 - s / (z + s) := by
    filter_upwards [hsupp] with s hs
    have : z + s ≠ 0 := by linarith
    field_simp; ring
  have hi2 : Integrable (fun s => s / (z + s)) μ := by
    refine Integrable.of_bound (C := 1) (by fun_prop : Measurable fun s : ℝ => s / (z + s)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by linarith)]; linarith
  rw [integral_congr_ae hsplit, integral_sub (integrable_const 1) hi2, ← hswap]
  simp [Measure.real]

end QEG.PaperVN.PassiveKernelN
