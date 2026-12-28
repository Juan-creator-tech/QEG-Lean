module

public import Mathlib

/-!
# Quantum gravity, tanda 16: the pole conditions of the cell (Paper V chain)

Paper V writes the quadratic coordinates of the block flow as
`μ_{A,n+1} = 4 (μ_{A,n} + g_{A,n})`, `g_{A,n} = γ₄ f_{A,n}` with positive, bounded `f`.
This file derives the two pole conditions that fix the cell values:

* `orbit_closed_form`: `μ_n = 4ⁿ (μ_0 + Σ_{k<n} 4^{-k} g_k)`;
* `bounded_orbit_unique`: a bounded orbit has `μ_0 = -Σ_k 4^{-k} g_k` (exactly one shear cell
  value `b₀` gives a massless dimensionful shear pole);
* `bounded_orbit_formula`: with that initial value, `μ_n = -Σ_j 4^{-j} g_{n+j}` and
  `|μ_n| ≤ (4/3) sup |g|`;
* `shear_window`: for `0 < g ≤ F` the shear coordinate obeys `-(4/3)F ≤ μ_{S,n} < 0`; with
  `F = 3.57 γ₄` this is `-5γ₄ < μ_{S,n} < 0`;
* `trace_limit`, `trace_cell_unique`: `4^{-n} μ_{τ,n} → μ_0 + Σ_k 4^{-k} g_k`, so exactly one
  trace cell value gives the vacuum-cell trace weight `3ν` in the limit.
-/

@[expose] public section

namespace QEG.N.Gravity.Pole

open Finset Filter Topology

theorem orbit_closed_form (x g : ℕ → ℝ) (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (n : ℕ) :
    x n = 4 ^ n * (x 0 + ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * g k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hx n, ih, sum_range_succ, pow_succ]
    have h1 : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(4 * g n)) * h1

theorem weighted_summable (g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G) :
    Summable (fun k => (1 / 4 : ℝ) ^ k * g k) := by
  have hgeo : Summable (fun k : ℕ => G * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left G
  refine Summable.of_norm_bounded hgeo fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [hg k, pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) k]

/-- **Uniqueness of the bounded orbit.** -/
theorem bounded_orbit_unique (x g : ℕ → ℝ) (G M : ℝ) (hg : ∀ k, |g k| ≤ G)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (hM : ∀ n, |x n| ≤ M) :
    x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k := by
  have hs := (weighted_summable g G hg).hasSum.tendsto_sum_nat
  -- `x₀ + S_n = 4^{-n} x_n → 0`
  have hrel : ∀ n, x 0 + ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * g k = (1 / 4 : ℝ) ^ n * x n := by
    intro n
    rw [orbit_closed_form x g hx n, ← mul_assoc, ← mul_pow]
    norm_num
  have h0 : Tendsto (fun n => (1 / 4 : ℝ) ^ n * x n) atTop (𝓝 0) := by
    have hgeo : Tendsto (fun n => (1 / 4 : ℝ) ^ n * M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).mul_const M
    refine squeeze_zero_norm (fun n => ?_) hgeo
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM n) (by positivity)
  have h1 : Tendsto (fun n => x 0 + ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * g k) atTop
      (𝓝 (x 0 + ∑' k, (1 / 4 : ℝ) ^ k * g k)) := hs.const_add (x 0)
  have h2 : x 0 + ∑' k, (1 / 4 : ℝ) ^ k * g k = 0 := by
    refine tendsto_nhds_unique h1 ?_
    exact h0.congr (fun n => (hrel n).symm)
  linarith

/-- **The bounded orbit.** -/
theorem bounded_orbit_formula (x g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (h0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) :
    x n = -∑' j, (1 / 4 : ℝ) ^ j * g (n + j) ∧ |x n| ≤ 4 / 3 * G := by
  have hsum := weighted_summable g G hg
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hsn : Summable (fun j => (1 / 4 : ℝ) ^ j * g (n + j)) :=
    weighted_summable (fun j => g (n + j)) G (fun j => hg _)
  have htail : ∑' j, (1 / 4 : ℝ) ^ (j + n) * g (j + n) =
      (1 / 4 : ℝ) ^ n * ∑' j, (1 / 4 : ℝ) ^ j * g (n + j) := by
    rw [← tsum_mul_left]; congr 1; funext j; rw [pow_add, add_comm j n]; ring
  have hform : x n = -∑' j, (1 / 4 : ℝ) ^ j * g (n + j) := by
    rw [orbit_closed_form x g hx n, h0, ← hsplit, htail]
    have : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(∑' j, (1 / 4 : ℝ) ^ j * g (n + j))) * this
  refine ⟨hform, ?_⟩
  rw [hform, abs_neg]
  have hgeo : Summable (fun j : ℕ => G * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left G
  calc |∑' j, (1 / 4 : ℝ) ^ j * g (n + j)| ≤ ∑' j, |(1 / 4 : ℝ) ^ j * g (n + j)| := by
        have := norm_tsum_le_tsum_norm (f := fun j => (1 / 4 : ℝ) ^ j * g (n + j))
          (by simpa [Real.norm_eq_abs] using hsn.abs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' j, G * (1 / 4 : ℝ) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsn.abs hgeo
        rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [hg (n + j), pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) j]
    _ = 4 / 3 * G := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- **The shear window.** For `0 < g_k ≤ F` the bounded orbit lies in `[-(4/3)F, 0)`. -/
theorem shear_window (x g : ℕ → ℝ) (F : ℝ) (hpos : ∀ k, 0 < g k) (hF : ∀ k, g k ≤ F)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (h0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) :
    -(4 / 3 * F) ≤ x n ∧ x n < 0 := by
  have hg : ∀ k, |g k| ≤ F := fun k => by rw [abs_of_pos (hpos k)]; exact hF k
  obtain ⟨hform, hbd⟩ := bounded_orbit_formula x g F hg hx h0 n
  refine ⟨by linarith [neg_abs_le (x n)], ?_⟩
  rw [hform, neg_lt_zero]
  have hsn : Summable (fun j => (1 / 4 : ℝ) ^ j * g (n + j)) :=
    weighted_summable (fun j => g (n + j)) F (fun j => hg _)
  exact hsn.tsum_pos (fun j => by have := hpos (n + j); positivity) 0 (by simpa using hpos n)

/-- At the carrier point, `F = 3.57 γ₄` gives `-5γ₄ < μ_{S,n} < 0`. -/
theorem shear_window_carrier (x g : ℕ → ℝ) (γ : ℝ) (hγ : 0 < γ) (hpos : ∀ k, 0 < g k)
    (hF : ∀ k, g k ≤ 3.57 * γ) (hx : ∀ n, x (n + 1) = 4 * (x n + g n))
    (h0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) : -(5 * γ) < x n ∧ x n < 0 := by
  obtain ⟨h1, h2⟩ := shear_window x g (3.57 * γ) hpos hF hx h0 n
  exact ⟨by linarith, h2⟩

/-- **The trace limit.** -/
theorem trace_limit (y h : ℕ → ℝ) (H : ℝ) (hh : ∀ k, |h k| ≤ H)
    (hy : ∀ n, y (n + 1) = 4 * (y n + h n)) :
    Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop (𝓝 (y 0 + ∑' k, (1 / 4 : ℝ) ^ k * h k)) := by
  have hs := (weighted_summable h H hh).hasSum.tendsto_sum_nat
  have hrel : ∀ n, (1 / 4 : ℝ) ^ n * y n = y 0 + ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * h k := by
    intro n
    rw [orbit_closed_form y h hy n, ← mul_assoc, ← mul_pow]
    norm_num
  exact (hs.const_add (y 0)).congr (fun n => (hrel n).symm)

/-- **Exactly one trace cell value** gives the limit weight `w` (`w = 3ν`). -/
theorem trace_cell_unique (y h : ℕ → ℝ) (H w : ℝ) (hh : ∀ k, |h k| ≤ H)
    (hy : ∀ n, y (n + 1) = 4 * (y n + h n)) :
    Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop (𝓝 w) ↔
      y 0 = w - ∑' k, (1 / 4 : ℝ) ^ k * h k := by
  have hl := trace_limit y h H hh hy
  constructor
  · intro hw
    have := tendsto_nhds_unique hl hw
    linarith
  · intro h0
    have : y 0 + ∑' k, (1 / 4 : ℝ) ^ k * h k = w := by rw [h0]; ring
    rwa [this] at hl

end QEG.N.Gravity.Pole
