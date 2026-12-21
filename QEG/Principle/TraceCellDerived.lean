module

public import QEG.Principle.CouplingChains
public import QEG.Gravity.PoleConditions
public import QEG.Gravity.CoeffDerived

/-!
# The initial data of the carrier point derived

* `trace_cell_value`: the trace orbit `μ_{n+1} = 4(μ_n + h_n)` whose weighted limit is the
  gravitational weight `3ν` of the carrier (the pole condition), with sources `|h_k| ≤ H ≤ 10⁻⁹³`,
  starts at `μ₀ = 3ν a₀` with `a₀ ≥ 1 - 10⁻⁴⁰` (`QEG.Gravity.Pole.trace_cell_unique`).
* `initial_quartics`: the initial storage of the closed return is `γ₄ (3τ² + |S|²)²`
  (`AlphaStructure.source_ray`); its coefficients on `τ⁴`, `τ²|S|²`, `|S|⁴` are `(9, 6, 1) γ₄`.
-/

@[expose] public section

namespace QEG.Principle

open Filter Topology

/-- **The trace cell value.** -/
theorem trace_cell_value (μ h : ℕ → ℝ) (H : ℝ) (hH0 : 0 ≤ H) (hH : H ≤ 1 / 10 ^ 93)
    (hh : ∀ k, |h k| ≤ H) (hflow : ∀ n, μ (n + 1) = 4 * (μ n + h n))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * μ n) atTop (𝓝 (3 * nuQEG))) :
    ∃ a₀, 1 - 1e-40 ≤ a₀ ∧ μ 0 = 3 * nuQEG * a₀ := by
  have h0 := (QEG.Gravity.Pole.trace_cell_unique μ h H (3 * nuQEG) hh hflow).1 hlim
  have hν := nuQEG_window
  have hν0 : 0 < nuQEG := by linarith [hν.1]
  set S := ∑' k, (1 / 4 : ℝ) ^ k * h k with hS
  have hsum : |S| ≤ 4 / 3 * H := by
    have hs := QEG.Gravity.Pole.weighted_summable h H hh
    have hgeo : HasSum (fun k : ℕ => H * (1 / 4 : ℝ) ^ k) (H * (4 / 3)) := by
      have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      convert this.mul_left H using 1; norm_num
    have hle : ∀ k, ‖(1 / 4 : ℝ) ^ k * h k‖ ≤ H * (1 / 4 : ℝ) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [hh k, pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) k]
    have := tsum_of_norm_bounded hgeo hle
    rw [Real.norm_eq_abs] at this
    rw [hS]; linarith
  refine ⟨1 - S / (3 * nuQEG), ?_, ?_⟩
  · have hS' : S ≤ 4 / 3 * H := le_trans (le_abs_self S) hsum
    have : S / (3 * nuQEG) ≤ 1e-40 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [h0]; field_simp

/-- **The initial quartic couplings** `(9, 6, 1) γ₄` from the source ray of the closed return. -/
theorem initial_quartics (γ l0 l1 l2 : ℝ)
    (h : ∀ τ s : ℝ, l0 * τ ^ 4 + l1 * τ ^ 2 * s + l2 * s ^ 2 = γ * (3 * τ ^ 2 + s) ^ 2) :
    l0 = 9 * γ ∧ l1 = 6 * γ ∧ l2 = γ := by
  have e1 := h 1 0
  have e2 := h 0 1
  have e3 := h 1 1
  norm_num at e1 e2 e3
  refine ⟨by linarith, by linarith, by linarith⟩

end QEG.Principle
