module

public import Mathlib

/-!
# Paper IV: the Yukawa kernel in `ℝ³`

Infrastructure for the scalar exchange of Paper IV: the static Green function of `-Δ + m²` in
three dimensions.

* Radial Laplacian, coordinate by coordinate: `radial_line`, `radial_laplacian_sum`.
* The Yukawa profile `e^{-m r}/(4π r)`: `yukawa_profile` (`G'' + 2G'/r = m² G`, unit flux),
  `yukawa_helmholtz` (`(-Δ + m²) G = 0` away from the source).
* Its symbol: `laplace_sin`, `plane_wave_average`, `yukawa_symbol` (`1/(k² + m²)`).
* Regulated point-source limit and the lightest-channel tail: `integral_sub_const_le`,
  `point_source_limit`, `yukawa_point_source`, `yukawa_tail`.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Metric

namespace QEG.PaperIV

/-- Second derivative along one coordinate line of a radial function `g(√(t² + s))`, `s > 0` or
`t ≠ 0`: `g''(r) t²/r² + g'(r) (1/r - t²/r³)`. -/
lemma radial_line {g g' g'' : ℝ → ℝ} (hg : ∀ r, 0 < r → HasDerivAt g (g' r) r)
    (hg' : ∀ r, 0 < r → HasDerivAt g' (g'' r) r) {s : ℝ} (t : ℝ)
    (hr : 0 < t ^ 2 + s) :
    HasDerivAt (fun t => g' (√(t ^ 2 + s)) * (t / √(t ^ 2 + s)))
      (g'' (√(t ^ 2 + s)) * (t / √(t ^ 2 + s)) ^ 2 +
        g' (√(t ^ 2 + s)) * (1 / √(t ^ 2 + s) - t ^ 2 / √(t ^ 2 + s) ^ 3)) t ∧
    HasDerivAt (fun t => g (√(t ^ 2 + s))) (g' (√(t ^ 2 + s)) * (t / √(t ^ 2 + s))) t := by
  set r := √(t ^ 2 + s)
  have hrp : 0 < r := Real.sqrt_pos.mpr hr
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 + s) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const s
  have hsq : HasDerivAt (fun t : ℝ => √(t ^ 2 + s)) (t / r) t := by
    have := hq.sqrt hr.ne'
    convert this using 1; simp only [r]; field_simp
  have hr2 : r ^ 2 = t ^ 2 + s := Real.sq_sqrt hr.le
  constructor
  · have h1 := (hg' r hrp).comp t hsq
    have h2 := (hasDerivAt_id' t).div hsq hrp.ne'
    refine (h1.mul h2).congr_deriv ?_
    simp only [Pi.div_apply, Function.comp_apply]
    rw [show √(t ^ 2 + s) = r from rfl]
    have hr3 : r ^ 3 = r * r ^ 2 := by ring
    rw [hr3]
    field_simp
  · exact (hg r hrp).comp t hsq

/-- Radial Laplacian in `ℝ³`: the three coordinate second derivatives of `g(|x|)` add up to
`g''(r) + (2/r) g'(r)`. -/
theorem radial_laplacian_sum {g' g'' : ℝ → ℝ} (x y z : ℝ) (hr : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    let r := √(x ^ 2 + y ^ 2 + z ^ 2)
    (g'' r * (x / r) ^ 2 + g' r * (1 / r - x ^ 2 / r ^ 3)) +
      (g'' r * (y / r) ^ 2 + g' r * (1 / r - y ^ 2 / r ^ 3)) +
      (g'' r * (z / r) ^ 2 + g' r * (1 / r - z ^ 2 / r ^ 3)) = g'' r + 2 / r * g' r := by
  intro r
  have hrp : 0 < r := Real.sqrt_pos.mpr hr
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := Real.sq_sqrt hr.le
  have e : (g'' r * (x / r) ^ 2 + g' r * (1 / r - x ^ 2 / r ^ 3)) +
      (g'' r * (y / r) ^ 2 + g' r * (1 / r - y ^ 2 / r ^ 3)) +
      (g'' r * (z / r) ^ 2 + g' r * (1 / r - z ^ 2 / r ^ 3)) =
      g'' r * ((x ^ 2 + y ^ 2 + z ^ 2) / r ^ 2) + g' r * (3 / r - (x ^ 2 + y ^ 2 + z ^ 2) / r ^ 3) := by
    ring
  rw [e, ← hr2]; field_simp; ring

/-- The Yukawa profile `G(r) = e^{-m r}/(4π r)` satisfies `G'' + (2/r) G' = m² G` for `r > 0`,
i.e. `(-Δ + m²) G = 0` away from the source in `ℝ³`; its flux `-4π r² G'(r) = (1 + m r) e^{-m r}`
tends to one at the source. -/
theorem yukawa_profile (m : ℝ) :
    let G : ℝ → ℝ := fun r => exp (-m * r) / (4 * π * r)
    let G' : ℝ → ℝ := fun r => -(1 + m * r) * exp (-m * r) / (4 * π * r ^ 2)
    let G'' : ℝ → ℝ := fun r => (m ^ 2 * r ^ 2 + 2 * m * r + 2) * exp (-m * r) / (4 * π * r ^ 3)
    (∀ r, 0 < r → HasDerivAt G (G' r) r) ∧ (∀ r, 0 < r → HasDerivAt G' (G'' r) r) ∧
    (∀ r, 0 < r → G'' r + 2 / r * G' r = m ^ 2 * G r) ∧
    (∀ r, 0 < r → -(4 * π * r ^ 2) * G' r = (1 + m * r) * exp (-m * r)) := by
  intro G G' G''
  have hπ := pi_pos
  have he : ∀ r, HasDerivAt (fun r => exp (-m * r)) (-m * exp (-m * r)) r := by
    intro r; have := ((hasDerivAt_id' r).const_mul (-m)).exp; convert this using 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr
    have := (he r).div ((hasDerivAt_id' r).const_mul (4 * π)) (mul_pos (by positivity) hr).ne'
    convert this using 1
    simp only [G']; field_simp; ring
  · intro r hr
    have hn : HasDerivAt (fun r => -(1 + m * r) * exp (-m * r))
        (-m * exp (-m * r) + -(1 + m * r) * (-m * exp (-m * r))) r := by
      have h1 : HasDerivAt (fun r => -(1 + m * r)) (-m) r := by
        have := (((hasDerivAt_id' r).const_mul m).const_add 1).neg
        convert this using 1; ring
      exact h1.mul (he r)
    have hd : HasDerivAt (fun r : ℝ => 4 * π * r ^ 2) (4 * π * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (4 * π)
    have := hn.div hd (mul_pos (by positivity) (pow_pos hr 2)).ne'
    convert this using 1
    simp only [G'']; field_simp; ring
  · intro r hr; simp only [G, G', G'']; field_simp; ring
  · intro r hr; simp only [G']; field_simp

/-- `(-Δ + m²) G = 0` in `ℝ³` away from the source, coordinate by coordinate: along each axis the
Yukawa kernel has first and second derivatives, and the three second derivatives add up to `m² G`. -/
theorem yukawa_helmholtz (m x y z : ℝ) (hr : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    let G : ℝ → ℝ := fun r => exp (-m * r) / (4 * π * r)
    let G' : ℝ → ℝ := fun r => -(1 + m * r) * exp (-m * r) / (4 * π * r ^ 2)
    let G'' : ℝ → ℝ := fun r => (m ^ 2 * r ^ 2 + 2 * m * r + 2) * exp (-m * r) / (4 * π * r ^ 3)
    let r := √(x ^ 2 + y ^ 2 + z ^ 2)
    HasDerivAt (fun t => G (√(t ^ 2 + (y ^ 2 + z ^ 2)))) (G' r * (x / r)) x ∧
    HasDerivAt (fun t => G' (√(t ^ 2 + (y ^ 2 + z ^ 2))) * (t / √(t ^ 2 + (y ^ 2 + z ^ 2))))
      (G'' r * (x / r) ^ 2 + G' r * (1 / r - x ^ 2 / r ^ 3)) x ∧
    HasDerivAt (fun t => G' (√(t ^ 2 + (x ^ 2 + z ^ 2))) * (t / √(t ^ 2 + (x ^ 2 + z ^ 2))))
      (G'' r * (y / r) ^ 2 + G' r * (1 / r - y ^ 2 / r ^ 3)) y ∧
    HasDerivAt (fun t => G' (√(t ^ 2 + (x ^ 2 + y ^ 2))) * (t / √(t ^ 2 + (x ^ 2 + y ^ 2))))
      (G'' r * (z / r) ^ 2 + G' r * (1 / r - z ^ 2 / r ^ 3)) z ∧
    (G'' r * (x / r) ^ 2 + G' r * (1 / r - x ^ 2 / r ^ 3)) +
      (G'' r * (y / r) ^ 2 + G' r * (1 / r - y ^ 2 / r ^ 3)) +
      (G'' r * (z / r) ^ 2 + G' r * (1 / r - z ^ 2 / r ^ 3)) = m ^ 2 * G r := by
  intro G G' G'' r
  obtain ⟨hG, hG', hH, -⟩ := yukawa_profile m
  have hrp : 0 < r := Real.sqrt_pos.mpr hr
  have ex : x ^ 2 + (y ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  have ey : y ^ 2 + (x ^ 2 + z ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  have ez : z ^ 2 + (x ^ 2 + y ^ 2) = x ^ 2 + y ^ 2 + z ^ 2 := by ring
  have lx := radial_line hG hG' x (by rw [ex]; exact hr)
  have ly := radial_line hG hG' (s := x ^ 2 + z ^ 2) y (by rw [ey]; exact hr)
  have lz := radial_line hG hG' (s := x ^ 2 + y ^ 2) z (by rw [ez]; exact hr)
  rw [ex] at lx; rw [ey] at ly; rw [ez] at lz
  refine ⟨lx.2, lx.1, ly.1, lz.1, ?_⟩
  rw [radial_laplacian_sum x y z hr]
  exact hH r hrp


/-- `∫₀^∞ sin(k r) e^{-m r} dr = k/(k² + m²)` for `m > 0`. -/
theorem laplace_sin {k m : ℝ} (hm : 0 < m) :
    ∫ r in Ioi (0:ℝ), sin (k * r) * exp (-m * r) = k / (k ^ 2 + m ^ 2) := by
  have hD : 0 < k ^ 2 + m ^ 2 := by positivity
  set F : ℝ → ℝ := fun r => -exp (-m * r) * (m * sin (k * r) + k * cos (k * r)) / (k ^ 2 + m ^ 2)
  have hF : ∀ r, HasDerivAt F (sin (k * r) * exp (-m * r)) r := by
    intro r
    have he := ((hasDerivAt_id' r).const_mul (-m)).exp
    have hs := ((hasDerivAt_id' r).const_mul k).sin
    have hc := ((hasDerivAt_id' r).const_mul k).cos
    have := ((he.neg).mul ((hs.const_mul m).add (hc.const_mul k))).div_const (k ^ 2 + m ^ 2)
    convert this using 1
    field_simp
    simp only [Pi.add_apply, Pi.neg_apply]
    ring_nf
  have hint : IntegrableOn (fun r => sin (k * r) * exp (-m * r)) (Ioi 0) := by
    refine (exp_neg_integrableOn_Ioi 0 hm).mono' (by fun_prop) ?_
    filter_upwards with r
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_sin_le_one _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun r => exp (-m * r)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hb : ∀ r, |m * sin (k * r) + k * cos (k * r)| ≤ |m| + |k| := by
      intro r
      calc |m * sin (k * r) + k * cos (k * r)| ≤ |m * sin (k * r)| + |k * cos (k * r)| := abs_add_le _ _
        _ ≤ |m| + |k| := by
          rw [abs_mul, abs_mul]
          gcongr
          · exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
          · exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
    have h2 : Tendsto (fun r => exp (-m * r) * (m * sin (k * r) + k * cos (k * r))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun r => exp (-m * r) * (|m| + |k|)) atTop (𝓝 0) := by
        simpa using h1.mul_const (|m| + |k|)
      refine squeeze_zero_norm (fun r => ?_) h3
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb r) (exp_pos _).le
    have := (h2.neg).div_const (k ^ 2 + m ^ 2)
    simp only [neg_zero, zero_div] at this
    convert this using 2 with r
    simp only [F]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hF 0).continuousAt.continuousWithinAt
    (fun r _ => hF r) hint hlim]
  simp only [F]; simp; field_simp

/-- Angular reduction of the plane wave, polar axis along `k`:
`∫₀^π cos(k r cos θ) sin θ dθ = 2 sin(k r)/(k r)` and the odd part integrates to zero. -/
theorem plane_wave_average {a : ℝ} (ha : a ≠ 0) :
    ∫ θ in (0:ℝ)..π, cos (a * cos θ) * sin θ = 2 * sin a / a ∧
    ∫ θ in (0:ℝ)..π, sin (a * cos θ) * sin θ = 0 := by
  constructor
  · have h : ∀ θ ∈ Set.uIcc (0:ℝ) π, HasDerivAt (fun θ => -sin (a * cos θ) / a)
        (cos (a * cos θ) * sin θ) θ := by
      intro θ _
      have := (((hasDerivAt_cos θ).const_mul a).sin.neg).div_const a
      convert this using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
    simp; ring
  · have h : ∀ θ ∈ Set.uIcc (0:ℝ) π, HasDerivAt (fun θ => cos (a * cos θ) / a)
        (sin (a * cos θ) * sin θ) θ := by
      intro θ _
      have := (((hasDerivAt_cos θ).const_mul a).cos).div_const a
      convert this using 1; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
    simp

/-- Symbol of the Yukawa kernel: in spherical coordinates with polar axis along `k ≠ 0`,
`∫₀^∞ 2π r² G(r) ∫₀^π cos(k r cos θ) sin θ dθ dr = 1/(k² + m²)` for `G(r) = e^{-m r}/(4π r)`;
the kernel of `(-Δ + m²)⁻¹` in `ℝ³` is the Yukawa kernel. -/
theorem yukawa_symbol {k m : ℝ} (hk : k ≠ 0) (hm : 0 < m) :
    ∫ r in Ioi (0:ℝ), 2 * π * r ^ 2 * (exp (-m * r) / (4 * π * r)) *
      (∫ θ in (0:ℝ)..π, cos (k * r * cos θ) * sin θ) = 1 / (k ^ 2 + m ^ 2) := by
  have e : ∀ r ∈ Ioi (0:ℝ), 2 * π * r ^ 2 * (exp (-m * r) / (4 * π * r)) *
      (∫ θ in (0:ℝ)..π, cos (k * r * cos θ) * sin θ) = (1 / k) * (sin (k * r) * exp (-m * r)) := by
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    rw [(plane_wave_average (mul_ne_zero hk hr0)).1]
    have := pi_pos.ne'
    field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, laplace_sin hm]
  have : 0 < k ^ 2 + m ^ 2 := by positivity
  field_simp


abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- One-variable step: a probability measure concentrated on `s`, a function bounded by `C` on `s`. -/
lemma integral_sub_const_le {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {s : Set Y}
    (hs : MeasurableSet s) (hμ : μ sᶜ = 0) {f : Y → ℝ} (hf : ContinuousOn f s) {c C : ℝ}
    (hb : ∀ x ∈ s, |f x - c| ≤ C) : |(∫ x, f x ∂μ) - c| ≤ C := by
  have hae : ∀ᵐ x ∂μ, x ∈ s := by
    rw [ae_iff]; simpa [Set.compl_def] using hμ
  have hres : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hae
  have hmeas : AEStronglyMeasurable f μ := by
    rw [← hres]; exact hf.aestronglyMeasurable hs
  have hC : 0 ≤ C := by
    obtain ⟨x, hx⟩ : s.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      rw [h, Set.compl_empty, measure_univ] at hμ; exact one_ne_zero hμ
    exact (abs_nonneg _).trans (hb x hx)
  have hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ |c| + C := by
    filter_upwards [hae] with x hx
    have := hb x hx
    rw [Real.norm_eq_abs]
    calc |f x| = |(f x - c) + c| := by ring_nf
      _ ≤ |f x - c| + |c| := abs_add_le _ _
      _ ≤ |c| + C := by linarith
  have hint : Integrable f μ := Integrable.of_bound hmeas (|c| + C) hbound
  have e : (∫ x, f x ∂μ) - c = ∫ x, (f x - c) ∂μ := by
    rw [integral_sub hint (integrable_const c)]; simp
  rw [e, ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - c) (C := C)
    (by filter_upwards [hae] with x hx; rw [Real.norm_eq_abs]; exact hb x hx)
  simpa using this

/-- Regulated point-source limit: if `K` is continuous on a neighbourhood of `(x₁, x₂)` in
`ℝ³ × ℝ³`, then for every `η > 0` there is `δ > 0` such that for all probability measures
concentrated on the closed `δ`-balls about `x₁` and `x₂` (for instance unit-integral mollifiers),
`|∬ K d(μ ⊗ ν) - K(x₁, x₂)| ≤ η`. -/
theorem point_source_limit {K : E3 → E3 → ℝ} {x₁ x₂ : E3} {U : Set (E3 × E3)} (hU : IsOpen U)
    (hx : (x₁, x₂) ∈ U) (hK : ContinuousOn (Function.uncurry K) U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (μ ν : Measure E3) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ (closedBall x₁ δ)ᶜ = 0 → ν (closedBall x₂ δ)ᶜ = 0 →
      |(∫ p, K p.1 p.2 ∂(μ.prod ν)) - K x₁ x₂| ≤ η := by
  have hcont : ContinuousAt (Function.uncurry K) (x₁, x₂) := hK.continuousAt (hU.mem_nhds hx)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hx
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ρ, hρ, hKρ⟩ := hcont η hη
  refine ⟨min (ε / 2) (ρ / 2), by positivity, ?_⟩
  intro μ ν _ _ hμ hν
  set δ := min (ε / 2) (ρ / 2)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  set B := closedBall x₁ δ ×ˢ closedBall x₂ δ
  have hmem : ∀ p ∈ B, p ∈ U ∧ dist p (x₁, x₂) < ρ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [mem_closedBall] at hx hy
    have hd : dist (x, y) (x₁, x₂) ≤ δ := by rw [Prod.dist_eq]; exact max_le hx hy
    exact ⟨hball (by rw [Metric.mem_ball]; linarith), by linarith⟩
  have hBc : (μ.prod ν) Bᶜ = 0 := by
    have hsub : Bᶜ ⊆ (closedBall x₁ δ)ᶜ ×ˢ univ ∪ univ ×ˢ (closedBall x₂ δ)ᶜ := by
      rintro ⟨x, y⟩ h
      simp only [B, mem_compl_iff, mem_prod, not_and_or] at h
      rcases h with h | h
      · left; exact ⟨h, trivial⟩
      · right; exact ⟨trivial, h⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, hμ, zero_mul]
    · rw [Measure.prod_prod, hν, mul_zero]
  refine integral_sub_const_le (s := B)
    (isClosed_closedBall.measurableSet.prod isClosed_closedBall.measurableSet) hBc ?_ ?_
  · intro p hp
    exact (hK.continuousAt (hU.mem_nhds (hmem p hp).1)).continuousWithinAt
  · intro p hp
    have := hKρ (hmem p hp).2
    rw [Real.dist_eq] at this; exact this.le

/-- The Yukawa kernel is continuous off the diagonal; hence the separated-source cross-energy has the
finite point limit `e^{-m R}/(4π R)`, `R = |x₁ - x₂| > 0`. -/
theorem yukawa_point_source (m : ℝ) {x₁ x₂ : E3} (h12 : x₁ ≠ x₂) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (μ ν : Measure E3) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      μ (closedBall x₁ δ)ᶜ = 0 → ν (closedBall x₂ δ)ᶜ = 0 →
      |(∫ p, Real.exp (-m * dist p.1 p.2) / (4 * Real.pi * dist p.1 p.2) ∂(μ.prod ν)) -
        Real.exp (-m * dist x₁ x₂) / (4 * Real.pi * dist x₁ x₂)| ≤ η := by
  have hU : IsOpen {p : E3 × E3 | p.1 ≠ p.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hK : ContinuousOn (Function.uncurry fun x y : E3 =>
      Real.exp (-m * dist x y) / (4 * Real.pi * dist x y)) {p : E3 × E3 | p.1 ≠ p.2} := by
    have hd : Continuous (fun p : E3 × E3 => dist p.1 p.2) := continuous_dist
    show ContinuousOn (fun p : E3 × E3 => Real.exp (-m * dist p.1 p.2) / (4 * Real.pi * dist p.1 p.2)) _
    refine ContinuousOn.div (Real.continuous_exp.comp (continuous_const.mul hd)).continuousOn
      (continuous_const.mul hd).continuousOn ?_
    intro p hp
    have h1 : 0 < dist p.1 p.2 := dist_pos.mpr hp
    have h2 := Real.pi_pos
    exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) h2) h1).ne'
  exact point_source_limit hU h12 hK hη

/-- Large-separation asymptotics: `Σ_A c_A e^{-μ_A R}` divided by `e^{-μ_min R}` tends to the sum of
the coefficients of the lightest channels. -/
theorem yukawa_tail {ι : Type*} (s : Finset ι) (c μ : ι → ℝ) (μmin : ℝ) (hmin : ∀ A ∈ s, μmin ≤ μ A) :
    Tendsto (fun R => (∑ A ∈ s, c A * Real.exp (-μ A * R)) / Real.exp (-μmin * R)) atTop
      (𝓝 (∑ A ∈ s with μ A = μmin, c A)) := by
  have e : ∀ R, (∑ A ∈ s, c A * Real.exp (-μ A * R)) / Real.exp (-μmin * R) =
      ∑ A ∈ s, c A * Real.exp (-(μ A - μmin) * R) := by
    intro R
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_div_assoc, ← Real.exp_sub]; ring_nf
  simp only [e]
  rw [Finset.sum_filter]
  apply tendsto_finsetSum
  intro A hA
  by_cases h : μ A = μmin
  · simp only [h, sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one, ite_true]
    exact tendsto_const_nhds
  · simp only [h, ite_false]
    have hpos : 0 < μ A - μmin := lt_of_le_of_ne (sub_nonneg.mpr (hmin A hA)) (Ne.symm (sub_ne_zero.mpr h))
    have : Tendsto (fun R => Real.exp (-(μ A - μmin) * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using this.const_mul (c A)

end QEG.PaperIV
