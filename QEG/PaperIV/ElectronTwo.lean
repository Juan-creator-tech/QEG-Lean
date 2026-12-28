module

public import Mathlib
public import QEG.PaperIV.Series

/-!
# Paper IV, Supplemental Lemma S2.1 and Theorem S11.4: analytic coefficients and the second-order
electron envelope

* `coreR_analyticAt`: the core character `r(α)` is analytic at `α = 0` (rational, regular there).
* `second_order_envelope`: with `B₁ = cE₀`, a remainder `O(α³)`, `E₀(Φ_α) − E₀(Φ₀) = O(α³)` and
  `B₂(Φ_α) − B₂(Φ₀) = O(α)`, the stationary energy is `E₀(Φ₀)(1 + cα) + α²B₂(Φ₀) + O(α³)`.
* `critical_value_order`: if `‖Φ_α − Φ₀‖ = O(α²)` and `|E₀(Φ₀ + δ) − E₀(Φ₀)| ≤ C‖δ‖²` near `0`
  (second-order Taylor at a critical point), then `E₀(Φ_α) − E₀(Φ₀) = O(α⁴)`, hence `O(α³)`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace QEG.PaperIV.ElectronTwo

theorem coreR_analyticAt : AnalyticAt ℝ QEG.PaperIV.coreR 0 := by
  unfold QEG.PaperIV.coreR
  apply AnalyticAt.div
  · fun_prop
  · fun_prop
  · norm_num

/-- **Theorem S11.4 (iii)**, by substitution. -/
theorem second_order_envelope {F : Type*} {E₀ B₁ B₂ : F → ℝ} {Φ : ℝ → F} {R : ℝ → ℝ} {c : ℝ}
    (hB₁ : ∀ x, B₁ x = c * E₀ x)
    (hR : R =O[𝓝 0] fun a => a ^ 3)
    (hE₀ : (fun a => E₀ (Φ a) - E₀ (Φ 0)) =O[𝓝 0] fun a => a ^ 3)
    (hB₂ : (fun a => B₂ (Φ a) - B₂ (Φ 0)) =O[𝓝 0] fun a => a) :
    (fun a => (E₀ (Φ a) + a * B₁ (Φ a) + a ^ 2 * B₂ (Φ a) + R a)
        - (E₀ (Φ 0) * (1 + c * a) + a ^ 2 * B₂ (Φ 0))) =O[𝓝 0] fun a => a ^ 3 := by
  have hb : (fun a : ℝ => 1 + c * a) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((by fun_prop : Continuous fun a : ℝ => 1 + c * a).tendsto 0).isBigO_one ℝ
  have h1 : (fun a => (1 + c * a) * (E₀ (Φ a) - E₀ (Φ 0))) =O[𝓝 0] fun a => a ^ 3 := by
    simpa using hb.mul hE₀
  have h2 : (fun a : ℝ => a ^ 2 * (B₂ (Φ a) - B₂ (Φ 0))) =O[𝓝 0] fun a => a ^ 3 := by
    have := (isBigO_refl (fun a : ℝ => a ^ 2) (𝓝 0)).mul hB₂
    refine this.congr_right fun a => by ring
  refine ((h1.add h2).add hR).congr_left fun a => ?_
  rw [hB₁]; ring

/-- Second-order Taylor at a critical point composed with `Φ_α − Φ₀ = O(α²)`. -/
theorem critical_value_order {F : Type*} [NormedAddCommGroup F] {E₀ : F → ℝ} {Φ : ℝ → F} {C : ℝ}
    (hT : ∀ᶠ δ in 𝓝 (0 : F), |E₀ (Φ 0 + δ) - E₀ (Φ 0)| ≤ C * ‖δ‖ ^ 2)
    (hΦ : (fun a => Φ a - Φ 0) =O[𝓝 0] fun a => a ^ 2) :
    (fun a => E₀ (Φ a) - E₀ (Φ 0)) =O[𝓝 0] fun a => a ^ 3 := by
  have ht : Tendsto (fun a => Φ a - Φ 0) (𝓝 0) (𝓝 0) := by
    have h0 : Tendsto (fun a : ℝ => a ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ))
    exact hΦ.trans_tendsto h0
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), |E₀ (Φ a) - E₀ (Φ 0)| ≤ C * ‖Φ a - Φ 0‖ ^ 2 := by
    filter_upwards [ht.eventually hT] with a ha
    simpa using ha
  have h4 : (fun a => E₀ (Φ a) - E₀ (Φ 0)) =O[𝓝 0] fun a => ‖Φ a - Φ 0‖ ^ 2 :=
    IsBigO.of_bound C (by
      filter_upwards [hev] with a ha
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖Φ a - Φ 0‖ ^ 2)]; exact ha)
  have hsq : (fun a => ‖Φ a - Φ 0‖ ^ 2) =O[𝓝 0] fun a : ℝ => (a ^ 2) ^ 2 := by
    have := hΦ.norm_left.pow 2
    simpa using this
  have h43 : (fun a : ℝ => (a ^ 2) ^ 2) =O[𝓝 0] fun a => a ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
    have ha' : |a| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ha
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, abs_pow]
    calc (|a| ^ 2) ^ 2 = |a| ^ 3 * |a| := by ring
      _ ≤ |a| ^ 3 * 1 := by gcongr
      _ = |a| ^ 3 := mul_one _
  exact (h4.trans hsq).trans h43

end QEG.PaperIV.ElectronTwo
