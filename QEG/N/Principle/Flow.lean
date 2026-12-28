module

public import Mathlib
public import QEG.N.Principle.Constants
public import QEG.PaperVN.WindowMargin
public import QEG.PaperV.SupplementIII

/-!
# Neutral carrier flow and window margin at the derived coupling (Paper V, Supplement S1)

Copies of `qeg_carrier_flow`, `qeg_carrier_flow_coupling` and `qeg_window_margin` at
`γ₄ = gammaQEG` of `QEG.N.Principle.Constants`.
-/

@[expose] public section

open Filter Topology Real

namespace QEG.N.Principle

/-- **Block flow at the derived carrier coupling** (Paper V, Supp. III): for the flow
`μₙ₊₁ = 4(μₙ + γ₄ fₙ)` with `γ₄ = gammaQEG` read from α and bounded sources, the rescaled mass
converges; it tends to a target exactly when `μ₀` is tuned by the source sum; and the compensated
flow with positive sources stays in `[−4γ₄F/3, 0)`. -/
theorem qeg_carrier_flow (μ f : ℕ → ℝ) (F : ℝ)
    (h : ∀ n, μ (n + 1) = 4 * (μ n + gammaQEG * f n)) (hf : ∀ n, |f n| ≤ F) :
    (Summable (fun k => (4:ℝ)⁻¹ ^ k * f k) ∧
      Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μ n) atTop
        (𝓝 (μ 0 + gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k))) ∧
    (∀ target : ℝ, Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μ n) atTop (𝓝 target) ↔
      μ 0 = target - gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k) ∧
    ((∀ n, 0 < f n) → μ 0 = -(gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k) → ∀ n,
      μ n = -(gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f (k + n)) ∧
        -(4 / 3 * gammaQEG * F) ≤ μ n ∧ μ n < 0) := by
  refine ⟨QEG.PaperV.flow_limit μ f gammaQEG F h hf,
    fun target => QEG.PaperV.pole_condition μ f gammaQEG F h hf target, fun hpos h0 n => ?_⟩
  exact QEG.PaperV.compensated_flow_bounds μ f gammaQEG F gammaQEG_pos h hpos
    (fun n => (abs_of_pos (hpos n)).symm ▸ hf n) h0 n


/-- **Carrier flow from the one-step coupling map** (Supp. Thm. `thm:qeguvcouplingmap`, eq.
`eq:qeguvtraceflow`): if the trace mass follows `μ'_τ = 4[μ_τ + γ₄(3Θ + 18v_τ)] + R_τ` at
`γ₄ = gammaQEG`, with the masses in the window `μ ≥ -1/2`, `0 ≤ κ_V ≤ K` and a bounded remainder,
then the source of `qeg_carrier_flow` is the derived tadpole plus the remainder, its bound is
derived from the fast variance, and the rescaled mass converges, with the pole condition. -/
theorem qeg_carrier_flow_coupling (κ K Rb : ℝ) (hκ : 0 ≤ κ) (hK : κ ≤ K)
    (μτ μS R : ℕ → ℝ) (hwin : ∀ n, -(1 / 2) ≤ μτ n ∧ -(1 / 2) ≤ μS n) (hR : ∀ n, |R n| ≤ Rb)
    (hstep : ∀ n, μτ (n + 1) = 4 * (μτ n + gammaQEG * tadTrace κ (μτ n) (μS n)) + R n) :
    let f := fun n => tadTrace κ (μτ n) (μS n) + R n / (4 * gammaQEG)
    Summable (fun k => (4:ℝ)⁻¹ ^ k * f k) ∧
      Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μτ n) atTop
        (𝓝 (μτ 0 + gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k)) ∧
      ∀ target : ℝ, Tendsto (fun n => (4:ℝ)⁻¹ ^ n * μτ n) atTop (𝓝 target) ↔
        μτ 0 = target - gammaQEG * ∑' k, (4:ℝ)⁻¹ ^ k * f k := by
  intro f
  have hγ := gammaQEG_pos
  have h : ∀ n, μτ (n + 1) = 4 * (μτ n + gammaQEG * f n) := fun n => by
    rw [hstep n]; simp only [f]; field_simp; ring
  have hf : ∀ n, |f n| ≤ (27 + 15 * K) * (7 * √2 / 16) + Rb / (4 * gammaQEG) := fun n => by
    simp only [f]
    refine (abs_add_le _ _).trans (add_le_add (tadTrace_bound hκ hK (hwin n).1 (hwin n).2) ?_)
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * gammaQEG)]
    exact div_le_div_of_nonneg_right (hR n) (by positivity)
  obtain ⟨⟨hs, hl⟩, hpole, -⟩ := qeg_carrier_flow μτ f _ h hf
  exact ⟨hs, hl, hpole⟩


/-- **Window margin at the derived carrier coupling** (Paper V, Thm. on the window margin): at
`γ₄ = gammaQEG`, derived from α, the carrier bound stays below `1/5` over the whole window, the
reservoir `U₀ = 9γ₄` lies in `[4.7, 5]·10⁻⁹⁵`, and the higher-order part is below `3.1·10⁻⁹⁰`. -/
theorem qeg_window_margin (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 9.0001) :
    QEG.PaperVN.WindowMargin.BNcar K gammaQEG 0 ≤ 6.64e-46 ∧
      QEG.PaperVN.WindowMargin.BNcar K gammaQEG 1 ≤ 9.4e-46 ∧
      QEG.PaperVN.WindowMargin.BNcar K gammaQEG 1e6 ≤ 6.65e-43 ∧
      (∀ N : ℝ, 0 ≤ N → N ≤ 9.0e88 → QEG.PaperVN.WindowMargin.BNcar K gammaQEG N ≤ 1 / 5) ∧
      (4.7e-95 ≤ 9 * gammaQEG ∧ 9 * gammaQEG ≤ 5e-95) ∧
      (∀ {h1 h2 v Δ r : ℝ}, 0 ≤ h1 → h1 ≤ 160 * gammaQEG → 0 ≤ h2 → h2 ≤ 81 * gammaQEG →
        0 ≤ v → v ≤ 255 * gammaQEG → 0.999 ≤ Δ →
        gammaQEG * |r| ≤ (16 * h1 ^ 2 + 8 * h2 * v) / Δ →
        gammaQEG * |r| < 5.8e5 * gammaQEG ^ 2 ∧ |r| < 3.1e-90) := by
  obtain ⟨g1, g2⟩ := gammaQEG_window
  exact ⟨(QEG.PaperVN.WindowMargin.window_margin _ K g1 g2 hK0 hK).1,
    (QEG.PaperVN.WindowMargin.window_margin _ K g1 g2 hK0 hK).2.1,
    (QEG.PaperVN.WindowMargin.window_margin _ K g1 g2 hK0 hK).2.2.1,
    (QEG.PaperVN.WindowMargin.window_margin _ K g1 g2 hK0 hK).2.2.2,
    QEG.N.Gravity.CarrierInputs.U_range _ g1 g2,
    fun a b c d e f g hr => QEG.PaperVN.WindowMargin.higher_order_part (by linarith) g2 a b c d e f g hr⟩


end QEG.N.Principle
