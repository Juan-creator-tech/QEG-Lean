module

public import QEG.AnalyticU

@[expose] public section

/-!
# QEG, Paper I, Theorem 6.2 without analyticity: a simple zero suffices

`AnalyticU.U_constant` assumed the symbol analytic. Here the only regularity used is the
one that "one simple zero" already states: the symbol is differentiable at the primitive
zero with nonzero derivative.

* `degree_one_of_simple_zero`: a homogeneous function (`f(λ q) = λ^r f(q)`, `λ > 0`) with a
  simple zero at `0` has degree `r = 1`.
* `linear_of_simple_zero`: it is then `f(q) = f'(0) q` on the whole line (the slopes from
  both sides equal `f'(0)`).
* `U_constant_simple`: if `Φ(q) = q U(q)` with `U` continuous at `0`, `U(0) ≠ 0`, and `Φ`
  homogeneous of some degree, then `U` is constant.
-/

namespace QEG.AnalyticU

open Filter Topology

variable {f : ℝ → ℝ} {r : ℝ}

/-- **A simple zero forces degree one.** -/
theorem degree_one_of_simple_zero (hf : Homogeneous f r) {d : ℝ} (hd : HasDerivAt f d 0)
    (hd0 : d ≠ 0) : r = 1 := by
  -- differentiate `f(2 t) = 2^r f(t)` at `0`
  have hl2 : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have hd' : HasDerivAt f d (2 * 0) := by rw [mul_zero]; exact hd
  have h1 : HasDerivAt (fun t => f (2 * t)) (d * 2) 0 := hd'.comp (0 : ℝ) hl2
  have h2 : HasDerivAt (fun t => (2 : ℝ) ^ r * f t) ((2 : ℝ) ^ r * d) 0 := hd.const_mul _
  have heq : (fun t => f (2 * t)) = fun t => (2 : ℝ) ^ r * f t := funext (hf 2 two_pos)
  rw [heq] at h1
  have h3 := h1.unique h2
  have h4 : (2 : ℝ) ^ r = (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have := mul_right_cancel₀ hd0 (by linarith : (2 : ℝ) ^ r * d = 2 * d)
    exact this
  have a1 := (Real.rpow_le_rpow_left_iff one_lt_two).mp h4.le
  have a2 := (Real.rpow_le_rpow_left_iff one_lt_two).mp h4.ge
  linarith

/-- **A homogeneous function with a simple zero is linear.** -/
theorem linear_of_simple_zero (hf : Homogeneous f r) {d : ℝ} (hd : HasDerivAt f d 0)
    (hd0 : d ≠ 0) : ∀ q, f q = d * q := by
  have hr := degree_one_of_simple_zero hf hd hd0
  subst hr
  have hlin : ∀ l : ℝ, 0 < l → ∀ q, f (l * q) = l * f q := by
    intro l hl q; rw [hf l hl q, Real.rpow_one]
  have hf0 : f 0 = 0 := by
    have := hlin 2 two_pos 0; simp at this; linarith
  have hpos : ∀ t : ℝ, 0 < t → f t = t * f 1 := by
    intro t ht; have := hlin t ht 1; rwa [mul_one] at this
  have hneg : ∀ t : ℝ, t < 0 → f t = -t * f (-1) := by
    intro t ht; have := hlin (-t) (by linarith) (-1); rwa [mul_neg_one, neg_neg] at this
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  -- slopes from the right are `f 1`
  have hR : d = f 1 := by
    have ht : Tendsto (slope f 0) (𝓝[>] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))
    have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope f 0 t = f 1 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      rw [slope_def_field, hpos t ht0, hf0, sub_zero, sub_zero]
      field_simp [ne_of_gt ht0]
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hc.mono fun t h => h.symm))
  -- slopes from the left are `-f(-1)`
  have hL : d = -f (-1) := by
    have ht : Tendsto (slope f 0) (𝓝[<] 0) (𝓝 d) :=
      hslope.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
    have hc : ∀ᶠ t in 𝓝[<] (0 : ℝ), slope f 0 t = -f (-1) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t < 0 := ht
      have ht' : t ≠ 0 := ne_of_lt ht0
      rw [slope_def_field, hneg t ht0, hf0, sub_zero, sub_zero]
      field_simp
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hc.mono fun t h => h.symm))
  intro q
  rcases lt_trichotomy q 0 with hq | hq | hq
  · rw [hneg q hq, hL]; ring
  · rw [hq, hf0, mul_zero]
  · rw [hpos q hq, hR]; ring

/-- **`U` is constant, with no analyticity.** -/
theorem U_constant_simple (U : ℝ → ℝ) (hU : ContinuousAt U 0) (hU0 : U 0 ≠ 0)
    (hhom : ∃ r, Homogeneous (fun q => q * U q) r) : ∀ q, U q = U 0 := by
  obtain ⟨r, hr⟩ := hhom
  -- `Φ(q) = q U(q)` has derivative `U(0)` at `0`
  have hd : HasDerivAt (fun q => q * U q) (U 0) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have e : ∀ t, t ≠ 0 → slope (fun q => q * U q) 0 t = U t := by
      intro t ht; rw [slope_def_field]; simp only [zero_mul, sub_zero]; field_simp
    have : Tendsto U (𝓝[≠] 0) (𝓝 (U 0)) := hU.tendsto.mono_left nhdsWithin_le_nhds
    exact this.congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)
  have hl := linear_of_simple_zero hr hd hU0
  intro q
  by_cases hq : q = 0
  · rw [hq]
  · have := hl q
    exact mul_left_cancel₀ hq (by rw [this]; ring)

end QEG.AnalyticU
