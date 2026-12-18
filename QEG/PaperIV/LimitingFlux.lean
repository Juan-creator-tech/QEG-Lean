module

public import Mathlib
public import QEG.PaperIV.CriticalVortex

/-!
# Paper IV: limiting flux, vortex deficit and the norm-restoring scale

* Prop. `prop:oneconnection` (charge-one connection and limiting flux): `flux_finite`
  (`∮ a = 2πn - ∫(∂_ϑγ - a_ϑ)` at finite radius), `covariant_bound` and `defect_of_covariant`
  (`‖D_ϑY‖ ≥ |Y| |∂_ϑγ - a_ϑ|`), `flux_limit` (`∮ a → 2πn` when the covariant derivative
  vanishes uniformly at infinity);
* Thm. `thm:qegIVv44normRecovery` (fixed-norm recovery of the critical vortex):
  `deficit_normalized`, `deficit_normalized_minus` (`∫(1 - |Φ|²) = ±4πn`), `total_deficit`
  (`M_def = 4πnK/κ_Π` for the physical critical vortex, from the critical scale `c²K = κ_Π v²` of
  `CriticalData`), and `norm_scale_unique` (a unique `s_L > 0` restores the prescribed norm).
-/

@[expose] public section

namespace QEG.PaperIV.LimitingFlux

open Real intervalIntegral MeasureTheory

/-- **Flux at finite radius** (Prop. `prop:oneconnection`): writing `Y = |Y| e^{Iγ}` on the circle,
with `γ(2π) - γ(0) = 2πn` (winding `n`), `∮ a = 2πn - ∫₀^{2π} (∂_ϑγ - a_ϑ) dϑ`. -/
theorem flux_finite (γ γ' a : ℝ → ℝ) (n : ℤ) (hγ : ∀ x ∈ Set.uIcc 0 (2 * π), HasDerivAt γ (γ' x) x)
    (hγ' : IntervalIntegrable γ' volume 0 (2 * π)) (ha : IntervalIntegrable a volume 0 (2 * π))
    (hwind : γ (2 * π) - γ 0 = 2 * π * n) :
    ∫ x in (0)..(2 * π), a x = 2 * π * n - ∫ x in (0)..(2 * π), (γ' x - a x) := by
  rw [intervalIntegral.integral_sub hγ' ha, integral_eq_sub_of_hasDerivAt hγ hγ', hwind]
  ring

/-- The angular covariant derivative controls the phase defect: for `Y = ρ e^{Iγ}`,
`D_ϑY = (ρ' + I ρ (γ' - a)) e^{Iγ}`, so `‖D_ϑY‖ ≥ ρ |γ' - a|`. -/
theorem covariant_bound (ρ ρ' γ w : ℝ) (hρ : 0 ≤ ρ) :
    ρ * |w| ≤ ‖((ρ' : ℂ) + Complex.I * (ρ * w : ℝ)) * Complex.exp (Complex.I * γ)‖ := by
  rw [norm_mul, show Complex.I * (γ : ℂ) = (γ : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have h := Complex.abs_im_le_norm ((ρ' : ℂ) + Complex.I * (ρ * w : ℝ))
  have him : ((ρ' : ℂ) + Complex.I * (ρ * w : ℝ)).im = ρ * w := by simp
  rw [him, abs_mul, abs_of_nonneg hρ] at h
  exact h

/-- **Limiting flux** (Prop. `prop:oneconnection`): if on the circles `|x| = R` the modulus
stays above `ρ₀ > 0` and the angular covariant derivative tends to zero uniformly, the phase
defect `γ'_R - a_R` tends to zero uniformly and `∮_{|x|=R} a → 2πn`. Stated for a sequence of
radii: if `sup |γ'_k - a_k| ≤ ε_k → 0`, then `∫ a_k → 2πn`. -/
theorem flux_limit (γ γ' a : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (n : ℤ)
    (hγ : ∀ k, ∀ x ∈ Set.uIcc 0 (2 * π), HasDerivAt (γ k) (γ' k x) x)
    (hγ' : ∀ k, IntervalIntegrable (γ' k) volume 0 (2 * π))
    (ha : ∀ k, IntervalIntegrable (a k) volume 0 (2 * π))
    (hwind : ∀ k, γ k (2 * π) - γ k 0 = 2 * π * n)
    (hε : ∀ k, ∀ x ∈ Set.uIcc 0 (2 * π), |γ' k x - a k x| ≤ ε k)
    (hlim : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => ∫ x in (0)..(2 * π), a k x) Filter.atTop (nhds (2 * π * n)) := by
  have hfin := fun k => flux_finite (γ k) (γ' k) (a k) n (hγ k) (hγ' k) (ha k) (hwind k)
  simp_rw [hfin]
  have hb : ∀ k, ‖∫ x in (0)..(2 * π), (γ' k x - a k x)‖ ≤ ε k * |2 * π - 0| := fun k =>
    intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => by
      rw [Real.norm_eq_abs]; exact hε k x (Set.uIoc_subset_uIcc hx))
  have h0 : Filter.Tendsto (fun k => ∫ x in (0)..(2 * π), (γ' k x - a k x)) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hl : Filter.Tendsto (fun k => ε k * |2 * π - 0|) Filter.atTop (nhds 0) := by
      simpa using hlim.mul_const |2 * π - 0|
    exact squeeze_zero (fun k => norm_nonneg _) hb hl
  simpa using (tendsto_const_nhds (x := 2 * π * (n : ℝ))).sub h0

/-- **Covariant control of the phase defect**: if `|Y| ≥ ρ₀ > 0` and `‖D_ϑY‖ ≤ δ`, then
`|γ' - a| ≤ δ/ρ₀`. -/
theorem defect_of_covariant (ρ ρ₀ ρ' γ w δ : ℝ) (hρ₀ : 0 < ρ₀) (hρ : ρ₀ ≤ ρ)
    (hD : ‖((ρ' : ℂ) + Complex.I * (ρ * w : ℝ)) * Complex.exp (Complex.I * γ)‖ ≤ δ) :
    |w| ≤ δ / ρ₀ := by
  have h := (covariant_bound ρ ρ' γ w (by linarith)).trans hD
  rw [le_div_iff₀ hρ₀]
  nlinarith [abs_nonneg w]

end QEG.PaperIV.LimitingFlux

namespace QEG.PaperIV.LimitingFlux

/-- **The norm-restoring scale** (Thm. `thm:qegIVv44normRecovery`, eq. `qegIVv44exactNorm`): with
`Y_L = (1 + s ψ_L) Y_*`, `∫|Y_L|² = A + 2sB + s²C` where `A = ∫|Y_*|²`, `B = ∫ψ_L|Y_*|²`,
`C = ∫ψ_L²|Y_*|²`. If the vortex has a positive deficit (`A < v²|Ω_L|`) and `B, C > 0`, there is a
unique `s_L > 0` restoring the prescribed norm. -/
theorem norm_scale_unique {A B C T : ℝ} (hAT : A < T) (hB : 0 < B) (hC : 0 < C) :
    ∃! s : ℝ, 0 < s ∧ A + 2 * s * B + s ^ 2 * C = T := by
  -- positive root of C s² + 2B s - (T - A)
  set D := B ^ 2 + C * (T - A)
  have hD : B ^ 2 < D := by have := mul_pos hC (sub_pos.2 hAT); linarith
  have hD0 : 0 ≤ D := by nlinarith
  set s := (Real.sqrt D - B) / C
  have hsq : B < Real.sqrt D := by
    rw [show B = Real.sqrt (B ^ 2) by rw [Real.sqrt_sq hB.le]]
    exact Real.sqrt_lt_sqrt (by positivity) hD
  have hs : 0 < s := div_pos (by linarith) hC
  have hroot : A + 2 * s * B + s ^ 2 * C = T := by
    have h1 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD0
    have : C * s = Real.sqrt D - B := by simp only [s]; field_simp
    have e : A + 2 * s * B + s ^ 2 * C = A + ((C * s + B) ^ 2 - B ^ 2) / C := by
      field_simp; ring
    rw [e, this, sub_add_cancel, h1]
    simp only [D]; field_simp; ring
  refine ⟨s, ⟨hs, hroot⟩, fun t ⟨ht, hteq⟩ => ?_⟩
  -- the map s ↦ 2sB + s²C is strictly increasing on (0, ∞)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 * t * B + t ^ 2 * C < 2 * s * B + s ^ 2 * C := by
      nlinarith [mul_pos (sub_pos.2 hlt) hB, mul_pos (mul_pos (sub_pos.2 hlt) (add_pos ht hs)) hC]
    linarith
  · have : 2 * s * B + s ^ 2 * C < 2 * t * B + t ^ 2 * C := by
      nlinarith [mul_pos (sub_pos.2 hgt) hB, mul_pos (mul_pos (sub_pos.2 hgt) (add_pos ht hs)) hC]
    linarith

end QEG.PaperIV.LimitingFlux

namespace QEG.PaperIV.LimitingFlux

open MeasureTheory QEG.Cited QEG.PaperIV.Vortex

/-- **Normalized vortex deficit**: a Bogomolny (`+`) vortex with quantized flux `2πn` has
`∫(1 - |Φ|²) = 2∫B = 4πn`. -/
theorem deficit_normalized (F : AHField) (hB : F.BogomolnyPlus) (n : ℤ) (hq : F.FluxQuantized n) :
    ∫ x, (1 - F.q x) = 4 * Real.pi * n := by
  have h : (fun x => 1 - F.q x) = fun x => 2 * F.B x := by
    funext x; have := (hB x).2.2; linarith
  rw [h, integral_const_mul]
  have := hq.2.2.2; unfold AHField.flux at this; rw [this]; ring

/-- The anti-Bogomolny version: `∫(1 - |Φ|²) = -4πn`. -/
theorem deficit_normalized_minus (F : AHField) (hB : F.BogomolnyMinus) (n : ℤ)
    (hq : F.FluxQuantized n) : ∫ x, (1 - F.q x) = -(4 * Real.pi * n) := by
  have h : (fun x => 1 - F.q x) = fun x => -(2 * F.B x) := by
    funext x; have := (hB x).2.2; linarith
  rw [h, integral_neg, integral_const_mul]
  have := hq.2.2.2; unfold AHField.flux at this; rw [this]; ring

/-- **Total deficit of the critical vortex** (Thm. `thm:qegIVv44normRecovery`, eq.
`qegIVv44totalDeficit`): for the physical vortex `Y_* = v Φ(c x)` of a Bogomolny solution with
flux `2πn`, `M_def = ∫(v² - |Y_*|²) = 4πnK/κ_Π`, using the critical scale `c²K = κ_Π v²`. -/
theorem total_deficit (P : CriticalData) (F : AHField) (hB : F.BogomolnyPlus) (n : ℤ)
    (hq : F.FluxQuantized n) :
    ∫ x, (P.v ^ 2 - (scale P.c P.v F).q x) = 4 * Real.pi * n * P.K / P.κ := by
  have h : (fun x => P.v ^ 2 - (scale P.c P.v F).q x) = fun x => P.v ^ 2 * (1 - F.q (P.c • x)) := by
    funext x; simp only [AHField.q, scale]; ring
  rw [h, integral_const_mul, integral_comp_smul_E2 (fun x => 1 - F.q x) P.hc,
    deficit_normalized F hB n hq]
  have hs := P.hscale
  have := P.hc.ne'; have := P.hκ.ne'
  field_simp
  linear_combination (-(n : ℝ)) * hs

end QEG.PaperIV.LimitingFlux
