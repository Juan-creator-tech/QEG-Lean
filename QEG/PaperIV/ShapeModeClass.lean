module

public import Mathlib

/-!
# Paper IV: the shape mode lies in the unit-flux class

Corollary `cor:radialclasses`. For a critical vortex `(Y₀, a₀)` of flux one and a linearized mode
`(u, b)` with `|u| = o(1)` and `|b| = o(1/|x|)` at infinity, the configurations
`(Y₀ + s u, a₀ + s b)` keep

* the boundary amplitude `v` (`amplitude_limit`);
* the winding one: on large circles `|s u| < |Y₀|`, and `perturbed_lift`, `winding_stable` give a
  continuous lift of the phase of `Y₀ + s u` with the same total change as that of `Y₀`;
* the flux `2π`: the circulation of `s b` on the circles tends to zero (`circulation_limit`); with
  `QEG.PaperIV.LimitingFlux.flux_limit` the flux is `2π` times the winding.

The flux is moreover constant along every smooth finite-energy path
(`QEG.PaperIV.Vortex.CriticalData.flux_constant_path`).
-/

@[expose] public section

namespace QEG.PaperIV.ShapeMode

open Complex Filter Topology

/-- **The perturbed phase is a lift**: if `z = |z| e^{Iγ}` and `|w - z| < |z|`, then
`w = |w| e^{I(γ + arg(w/z))}`, and `w/z` lies in the right half-plane, where `arg` is continuous. -/
theorem perturbed_lift (z w : ℂ) (γ : ℝ) (hz : z = ‖z‖ * exp (γ * I)) (hlt : ‖w - z‖ < ‖z‖) :
    w = ‖w‖ * exp ((γ + arg (w / z)) * I) ∧ 0 < (w / z).re := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg _))
  have hq : ‖w / z - 1‖ < 1 := by
    rw [show w / z - 1 = (w - z) / z by field_simp, norm_div, div_lt_one (norm_pos_iff.2 hz0)]
    exact hlt
  have hre : 0 < (w / z).re := by
    have h1 := Complex.abs_re_le_norm (w / z - 1)
    rw [sub_re, one_re] at h1
    have := (abs_le.mp (h1.trans hq.le)).1
    by_contra hc; push Not at hc
    have h2 : |(w / z).re - 1| ≥ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  refine ⟨?_, hre⟩
  have hqe : w / z = ‖w / z‖ * exp (arg (w / z) * I) := (norm_mul_exp_arg_mul_I (w / z)).symm
  have hw : w = z * (w / z) := by field_simp
  calc w = z * (w / z) := hw
    _ = (‖z‖ * exp (γ * I)) * (‖w / z‖ * exp (arg (w / z) * I)) := by rw [← hz, ← hqe]
    _ = (‖z‖ * ‖w / z‖ : ℝ) * exp ((γ + arg (w / z)) * I) := by
        push_cast; rw [add_mul, Complex.exp_add]; ring
    _ = ‖w‖ * exp ((γ + arg (w / z)) * I) := by
        rw [norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hz0)]

/-- **Winding is stable under a dominated perturbation** (dog-on-a-leash): on a closed loop
`t ∈ [0, 2π]`, if `γ` lifts the phase of `z` and `|w - z| < |z|` everywhere, then
`γ_w = γ + arg(w/z)` lifts the phase of `w`, is continuous where `γ` is, and has the same total
change: the windings of `w` and `z` agree. -/
theorem winding_stable (z w : ℝ → ℂ) (γ : ℝ → ℝ) (hγc : Continuous γ)
    (hz : ∀ t, z t = ‖z t‖ * exp (γ t * I)) (hzc : Continuous z) (hwc : Continuous w)
    (hlt : ∀ t, ‖w t - z t‖ < ‖z t‖) (hz2 : z (2 * Real.pi) = z 0) (hw2 : w (2 * Real.pi) = w 0) :
    (∀ t, w t = ‖w t‖ * exp ((γ t + arg (w t / z t)) * I)) ∧
      Continuous (fun t => γ t + arg (w t / z t)) ∧
      (γ (2 * Real.pi) + arg (w (2 * Real.pi) / z (2 * Real.pi))) - (γ 0 + arg (w 0 / z 0))
        = γ (2 * Real.pi) - γ 0 := by
  have hz0 : ∀ t, z t ≠ 0 := fun t h => by
    have := hlt t; rw [h, norm_zero] at this; exact absurd this (not_lt.2 (norm_nonneg _))
  refine ⟨fun t => (perturbed_lift (z t) (w t) (γ t) (hz t) (hlt t)).1, ?_, ?_⟩
  · refine hγc.add ?_
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hq : Continuous (fun t => w t / z t) := hwc.div hzc hz0
    exact ContinuousAt.comp (g := arg) (f := fun t => w t / z t)
      (continuousAt_arg (Or.inl (perturbed_lift (z t) (w t) (γ t) (hz t) (hlt t)).2))
      hq.continuousAt
  · rw [hz2, hw2]; ring

/-- **Boundary amplitude of the perturbed vortex**: if `|Y₀| → v` and `|u| → 0` along a filter
(here: at spatial infinity), then `|Y₀ + s u| → v` for every real `s`. -/
theorem amplitude_limit {α : Type*} {l : Filter α} (Y₀ u : α → ℂ) (v s : ℝ)
    (hY : Tendsto (fun x => ‖Y₀ x‖) l (𝓝 v)) (hu : Tendsto (fun x => ‖u x‖) l (𝓝 0)) :
    Tendsto (fun x => ‖Y₀ x + (s : ℂ) * u x‖) l (𝓝 v) := by
  have hsu : Tendsto (fun x => ‖(s : ℂ) * u x‖) l (𝓝 0) := by
    simpa [norm_mul] using hu.const_mul ‖(s : ℂ)‖
  have h1 : ∀ x, |‖Y₀ x + (s : ℂ) * u x‖ - ‖Y₀ x‖| ≤ ‖(s : ℂ) * u x‖ := fun x => by
    have := abs_norm_sub_norm_le (Y₀ x + (s : ℂ) * u x) (Y₀ x); simpa using this
  have hd : Tendsto (fun x => ‖Y₀ x + (s : ℂ) * u x‖ - ‖Y₀ x‖) l (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) h1 hsu
  simpa using hd.add hY

/-- **The circulation of a decaying perturbation vanishes**: if on the circles `|x| = R_k` the
angular component obeys `|b_ϑ| ≤ ε_k → 0` (that is, `|b| = o(1/|x|)`), then `∮ b → 0`, so
`∮(a₀ + s b) → 2π` whenever `∮ a₀ → 2π`. -/
theorem circulation_limit (b a₀ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (s : ℝ)
    (hb : ∀ k, ∀ x ∈ Set.uIcc 0 (2 * Real.pi), |b k x| ≤ ε k)
    (hbi : ∀ k, IntervalIntegrable (b k) MeasureTheory.volume 0 (2 * Real.pi))
    (hai : ∀ k, IntervalIntegrable (a₀ k) MeasureTheory.volume 0 (2 * Real.pi))
    (hε : Tendsto ε atTop (𝓝 0))
    (ha : Tendsto (fun k => ∫ x in (0)..(2 * Real.pi), a₀ k x) atTop (𝓝 (2 * Real.pi))) :
    Tendsto (fun k => ∫ x in (0)..(2 * Real.pi), (a₀ k x + s * b k x)) atTop
      (𝓝 (2 * Real.pi)) := by
  have hbound : ∀ k, ‖∫ x in (0)..(2 * Real.pi), b k x‖ ≤ ε k * |2 * Real.pi - 0| := fun k =>
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
      rw [Real.norm_eq_abs]; exact hb k x (Set.uIoc_subset_uIcc hx))
  have h0 : Tendsto (fun k => ∫ x in (0)..(2 * Real.pi), b k x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa using hε.mul_const |2 * Real.pi - 0|)
  have he : ∀ k, ∫ x in (0)..(2 * Real.pi), (a₀ k x + s * b k x)
      = (∫ x in (0)..(2 * Real.pi), a₀ k x) + s * ∫ x in (0)..(2 * Real.pi), b k x := fun k => by
    rw [intervalIntegral.integral_add (hai k) ((hbi k).const_mul s), intervalIntegral.integral_const_mul]
  simp_rw [he]
  simpa using ha.add (h0.const_mul s)

end QEG.PaperIV.ShapeMode
