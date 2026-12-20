module

public import Mathlib
public import QEG.Principle.CouplingChains

/-!
# The carrier flow from the one-step coupling map

Supp. Thm. `thm:qeguvcouplingmap`, eq. `eq:qeguvtraceflow`: `vfast` (exact fast-vacuum variance),
`tadTrace` (trace tadpole `3Θ + 18v_τ`), `vfast_bounds`, `tadTrace_bound` and
`qeg_carrier_flow_coupling`: the bounded source of `qeg_carrier_flow` is the derived tadpole plus
the remainder, with its bound derived from the fast variance on the window `μ ≥ -1/2`.
-/

@[expose] public section

open Filter Topology Real

namespace QEG.Principle

/-- The exact fast-vacuum variance of one component (Supp. eq. `eq:qeguvfastvariance`). -/
noncomputable def vfast (μ : ℝ) : ℝ := 1 / 16 * (3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ))

/-- The trace tadpole `3Θ + 18 v_τ` of the one-step coupling map, with `Θ = 3v_τ + 5κ_V v_S`
(Supp. Thm. `thm:qeguvcouplingmap`, `tadpoles`). -/
noncomputable def tadTrace (κ μτ μS : ℝ) : ℝ :=
  3 * (3 * vfast μτ + 5 * κ * vfast μS) + 18 * vfast μτ

theorem inv_sqrt_le {x : ℝ} (hx : 1 / 2 ≤ x) : 1 / √x ≤ √2 := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hx0), ← Real.sqrt_mul (by norm_num)]
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **The fast variance is bounded on the window** `μ ≥ -1/2`: `0 ≤ 𝔳(μ) ≤ 7√2/16`. -/
theorem vfast_bounds {μ : ℝ} (hμ : -(1 / 2) ≤ μ) : 0 ≤ vfast μ ∧ vfast μ ≤ 7 * √2 / 16 := by
  have h1 := inv_sqrt_le (x := 1 + μ) (by linarith)
  have h2 := inv_sqrt_le (x := 2 + μ) (by linarith)
  have h3 := inv_sqrt_le (x := 3 + μ) (by linarith)
  have p1 : 0 ≤ 1 / √(1 + μ) := by positivity
  have p2 : 0 ≤ 1 / √(2 + μ) := by positivity
  have p3 : 0 ≤ 1 / √(3 + μ) := by positivity
  unfold vfast
  constructor
  · have : 0 ≤ 3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ) := by positivity
    positivity
  · have e : 3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ) =
        3 * (1 / √(1 + μ)) + 3 * (1 / √(2 + μ)) + 1 / √(3 + μ) := by ring
    rw [e]; nlinarith

/-- **The trace tadpole is bounded on the window**: for `0 ≤ κ_V ≤ K` and masses `≥ -1/2`,
`|3Θ + 18 v_τ| ≤ (27 + 15K)·7√2/16`. -/
theorem tadTrace_bound {κ K μτ μS : ℝ} (hκ : 0 ≤ κ) (hK : κ ≤ K) (hτ : -(1 / 2) ≤ μτ)
    (hS : -(1 / 2) ≤ μS) : |tadTrace κ μτ μS| ≤ (27 + 15 * K) * (7 * √2 / 16) := by
  obtain ⟨a0, a1⟩ := vfast_bounds hτ
  obtain ⟨b0, b1⟩ := vfast_bounds hS
  have hnn : 0 ≤ tadTrace κ μτ μS := by unfold tadTrace; positivity
  rw [abs_of_nonneg hnn]
  unfold tadTrace
  have hs : 0 ≤ 7 * √2 / 16 := by positivity
  nlinarith [mul_le_mul hK b1 b0 (by linarith)]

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

end QEG.Principle
