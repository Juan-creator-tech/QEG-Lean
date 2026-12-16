module

public import Mathlib

/-!
# Quantum gravity, tanda 34: quadratic suppression on the physical window

Two presentations of the irrelevant couplings approach each other at the rate `(1/4 + L)ⁿ`
(`FlowContraction.trajectory_contraction`). Over the `143` block steps from the aperture to the
Hubble length, with `L < 10⁻¹³`, this rate is `4⁻ⁿ` up to a factor below `1 + 1.2·10⁻¹⁰`: the
suppression is quadratic in the scale ratio, with an explicit constant.

* `pow_le_linear`: `(1 + x)ⁿ ≤ 1 + 2nx` for `x ≥ 0` and `2nx ≤ 1`;
* `window_quadratic`: `(1/4 + L)ⁿ ≤ (1 + 1.2·10⁻¹⁰) · 4⁻ⁿ` for `0 ≤ L ≤ 10⁻¹³` and `n ≤ 143`.
-/

@[expose] public section

namespace QEG.Gravity.WindowSuppression

/-- **Linear bound of a power.** `(1 + x)ⁿ ≤ 1 + 2nx` for `x ≥ 0` and `2nx ≤ 1`. -/
theorem pow_le_linear (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (h : 2 * (n : ℝ) * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + 2 * (n : ℝ) * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 2 * (n : ℝ) * x ≤ 1 := by
      have : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
      nlinarith
    have ih' := ih hn
    push_cast at h ⊢
    calc (1 + x) ^ (n + 1) = (1 + x) ^ n * (1 + x) := pow_succ _ _
      _ ≤ (1 + 2 * (n : ℝ) * x) * (1 + x) := mul_le_mul_of_nonneg_right ih' (by linarith)
      _ ≤ 1 + 2 * ((n : ℝ) + 1) * x := by nlinarith

/-- **Quadratic suppression on the window.** For `0 ≤ L ≤ 10⁻¹³` and `n ≤ 143`,
`(1/4 + L)ⁿ ≤ (1 + 1.2·10⁻¹⁰) · (1/4)ⁿ`. -/
theorem window_quadratic (L : ℝ) (hL0 : 0 ≤ L) (hL : L ≤ 1e-13) (n : ℕ) (hn : n ≤ 143) :
    (1 / 4 + L) ^ n ≤ (1 + 1.2e-10) * (1 / 4) ^ n := by
  have hfac : (1 / 4 + L) ^ n = (1 / 4) ^ n * (1 + 4 * L) ^ n := by
    rw [← mul_pow]; ring_nf
  have hnR : (n : ℝ) ≤ 143 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : 2 * (n : ℝ) * (4 * L) ≤ 1 := by nlinarith
  have hpow := pow_le_linear (4 * L) (by linarith) n h2
  have hlin : 1 + 2 * (n : ℝ) * (4 * L) ≤ 1 + 1.2e-10 := by nlinarith
  rw [hfac, mul_comm]
  exact mul_le_mul_of_nonneg_right (hpow.trans hlin) (by positivity)

end QEG.Gravity.WindowSuppression
