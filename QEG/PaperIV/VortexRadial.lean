module

public import Mathlib

/-!
# Supplement, Proposition S1.12: the radial Hessian of the critical vortex, complements

* `magnetic_ibp_density`: with `δβ = rη`, `(δβ')²/r = rη'² + η²/r + (η²)'`, so with
  `η(0) = η(∞) = 0` the magnetic term is `⟨η, −Δ₁η⟩`;
* `beta_between`: `β' > 0` on `(0, ∞)`, `β(0) = 0` and `β → 1` give `0 < β < 1` on `(0, ∞)`;
* `beta_limit_from_flux`: `β → 1` from the flux `2π` of the unit vortex;
* `vortex_coupling_negative`: then `W = −2f(1 − β)/r < 0` for `0 < f`.
-/

@[expose] public section

namespace QEG.PaperIV.VortexRadial

open Filter Topology Set

/-- Pointwise form of the integration by parts of the magnetic term. -/
theorem magnetic_ibp_density (r η η' : ℝ) (hr : r ≠ 0) :
    (r * η' + η) ^ 2 / r = r * η' ^ 2 + η ^ 2 / r + 2 * η * η' := by
  field_simp; ring

/-- **Bounds on the profile `β`** (Prop S1.12(i)). -/
theorem beta_between {β β' : ℝ → ℝ} (hcont : ContinuousOn β (Ici 0))
    (hd : ∀ r, 0 < r → HasDerivAt β (β' r) r) (hpos : ∀ r, 0 < r → 0 < β' r) (h0 : β 0 = 0)
    (hlim : Tendsto β atTop (𝓝 1)) : ∀ r, 0 < r → 0 < β r ∧ β r < 1 := by
  have hmono : StrictMonoOn β (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x hx).deriv]; exact hpos x hx
  intro r hr
  refine ⟨by rw [← h0]; exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr.le) hr, ?_⟩
  -- `β (r + 1) ≤ 1` since `β` is monotone with limit `1`
  have hle : ∀ s, 0 ≤ s → β s ≤ 1 := by
    intro s hs
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    exact hmono.monotoneOn (mem_Ici.2 hs) (mem_Ici.2 (hs.trans ht)) ht
  exact lt_of_lt_of_le (hmono (mem_Ici.2 hr.le) (mem_Ici.2 (by linarith)) (by linarith))
    (hle (r + 1) (by linarith))

/-- **The coupling of the radial Hessian is negative** (Prop S1.12(i)). -/
theorem vortex_coupling_negative {f β r u : ℝ} (hf : 0 < f) (hβ : β < 1) (hr : 0 < r)
    (hu : u ≠ 0) : -(2 * f * (1 - β)) / r < 0 ∧ -(2 * f * (1 - β)) / r * u ≠ 0 := by
  have h : -(2 * f * (1 - β)) / r < 0 := div_neg_of_neg_of_pos (by nlinarith) hr
  exact ⟨h, mul_ne_zero h.ne hu⟩

/-- **`β → 1` from the flux** (Prop S1.12(i)): with `B' = β'/r`, the flux of the unit vortex is
`2π∫₀^∞ β' dr = 2π(β(∞) − β(0))`; flux `2π` and `β(0) = 0` give `β(∞) = 1`. -/
theorem beta_limit_from_flux {β β' : ℝ → ℝ} (hd : ∀ r, HasDerivAt β (β' r) r)
    (hint : ∀ R, IntervalIntegrable β' MeasureTheory.volume 0 R) (h0 : β 0 = 0)
    (hflux : Tendsto (fun R => 2 * Real.pi * ∫ r in (0 : ℝ)..R, β' r) atTop (𝓝 (2 * Real.pi))) :
    Tendsto β atTop (𝓝 1) := by
  have e : ∀ R, ∫ r in (0 : ℝ)..R, β' r = β R := by
    intro R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hint R), h0, sub_zero]
  have h := hflux.const_mul (1 / (2 * Real.pi))
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [e] at h
  rw [show 1 / (2 * Real.pi) * (2 * Real.pi) = 1 by field_simp] at h
  refine h.congr (fun R => ?_)
  field_simp

end QEG.PaperIV.VortexRadial
