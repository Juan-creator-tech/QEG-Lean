module

public import Mathlib

@[expose] public section

/-!
# Quantum gravity, tanda 6: the uniform iteration of the block map

Arithmetic core of the uniform iteration theorem of the fixed-connectivity realization: from
the one-step relations of the block map and the small-cell condition `ε < 1`, the inequalities
used as hypotheses by `irrelevant_determined` and `contraction_factor_lt_one` hold at every
step of the scale range.

* `mass_growth`: if the canonical step multiplies the trace mass by four and the Schur
  correction is at most a quarter of it, the trace mass grows at least as `3ⁿ μ₀`.
* `schur_quarter`: the small-cell condition `4 K B₀² < (1 - B₀) μ₀` together with
  `5 B₀ < 1`, `Bₙ ≤ 2B₀`, `Bₙ² ≤ 2B₀²` and `μₙ ≥ 3 μ₀` bounds the Schur correction
  `K Bₙ²/(1 - Bₙ)` by `μₙ/4`.
* `mass_growth_small_cell`: the two combined, by induction: `μₙ ≥ 3ⁿ μ₀` for every `n`.
* `quartic_drift`, `drift_in_range`: a per-step relative drift `δ` keeps every quartic within
  a factor two of its initial value through `n δ ≤ 1/2`, i.e. through `n ≤ ⌊1/(2δ)⌋`.
* `mixing_below_half`: `5 B₀ < 1` gives `2 B₀ < 1/2`, the mixing clause `η < 1/2`.
* `irrelevant_iterate`, `irrelevant_floor`: the affine recursion
  `rₙ₊₁ ≤ rₙ/4 + C Bₙ²/(1 - Bₙ)` gives
  `rₙ ≤ r₀/4ⁿ + C ∑_{j<n} 4^{-(n-1-j)} Bⱼ²/(1 - Bⱼ) ≤ r₀/4ⁿ + (80/9) C B₀²`.
-/

namespace QEG.N.Gravity

open Finset

/-! ## Trace mass -/

theorem mass_growth (μ c : ℕ → ℝ) (hstep : ∀ n, 4 * (μ n - c n) ≤ μ (n + 1))
    (hc : ∀ n, c n ≤ μ n / 4) : ∀ n, 3 ^ n * μ 0 ≤ μ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hstep n
    have h2 := hc n
    calc 3 ^ (n + 1) * μ 0 = 3 * (3 ^ n * μ 0) := by ring
      _ ≤ 3 * μ n := by linarith
      _ ≤ μ (n + 1) := by linarith

theorem schur_quarter (K B₀ μ₀ Bn μn : ℝ) (hK : 0 ≤ K) (h5 : 5 * B₀ < 1)
    (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ₀) (hBn : Bn ≤ 2 * B₀)
    (hBn2 : Bn ^ 2 ≤ 2 * B₀ ^ 2) (hμ : 3 * μ₀ ≤ μn) :
    K * Bn ^ 2 / (1 - Bn) ≤ μn / 4 := by
  have hden : 0 < 1 - Bn := by linarith
  rw [div_le_iff₀ hden]
  have hμ₀ : 0 ≤ μ₀ := by nlinarith
  have e1 : K * Bn ^ 2 ≤ 2 * K * B₀ ^ 2 := by nlinarith
  -- 2 K B₀² < (1 - B₀) μ₀ / 2 ≤ (3/4) μ₀ (1 - 2B₀) ≤ (μn/4)(1 - Bn)
  have e2 : (1 - B₀) * μ₀ / 2 ≤ 3 / 4 * μ₀ * (1 - 2 * B₀) := by nlinarith
  have e3 : 3 / 4 * μ₀ * (1 - 2 * B₀) ≤ μn / 4 * (1 - Bn) := by
    have : 0 ≤ 1 - 2 * B₀ := by linarith
    have hμn : 0 ≤ μn := by linarith
    nlinarith
  nlinarith

/-- **Trace-mass growth under the small-cell condition.** -/
theorem mass_growth_small_cell (μ c B : ℕ → ℝ) (K B₀ : ℝ) (hK : 0 ≤ K)
    (h5 : 5 * B₀ < 1) (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    (hB0 : B 0 = B₀) (hB : ∀ n, B n ≤ 2 * B₀)
    (hB2 : ∀ n, B n ^ 2 ≤ 2 * B₀ ^ 2)
    (hstep : ∀ n, 4 * (μ n - c n) ≤ μ (n + 1)) (hc : ∀ n, c n ≤ K * B n ^ 2 / (1 - B n)) :
    ∀ n, 3 ^ n * μ 0 ≤ μ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hq : c n ≤ μ n / 4 := by
      refine (hc n).trans ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [hB0]
        have hden : 0 < 1 - B₀ := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      · have h3 : (3 : ℝ) ≤ 3 ^ n := by
          calc (3 : ℝ) = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) h
        have hμn : 3 * μ 0 ≤ μ n := le_trans (by nlinarith) ih
        exact schur_quarter K B₀ (μ 0) (B n) (μ n) hK h5 hsmall (hB n) (hB2 n) hμn
    have h1 := hstep n
    calc 3 ^ (n + 1) * μ 0 = 3 * (3 ^ n * μ 0) := by ring
      _ ≤ 3 * μ n := by linarith
      _ ≤ μ (n + 1) := by linarith

/-! ## Quartic couplings -/

theorem quartic_drift (U : ℕ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1) (hU0 : 0 < U 0)
    (hlow : ∀ n, U n * (1 - δ) ≤ U (n + 1)) (hup : ∀ n, U (n + 1) ≤ U n) (n : ℕ)
    (hn : n * δ ≤ 1 / 2) : U 0 / 2 ≤ U n ∧ U n ≤ U 0 := by
  have hupn : ∀ m, U m ≤ U 0 := by
    intro m; induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hup m).trans ih
  have hpow : ∀ m, U 0 * (1 - δ) ^ m ≤ U m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc U 0 * (1 - δ) ^ (m + 1) = (U 0 * (1 - δ) ^ m) * (1 - δ) := by ring
        _ ≤ U m * (1 - δ) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ U (m + 1) := hlow m
  have hbern : 1 - n * δ ≤ (1 - δ) ^ n := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) n
    simpa [sub_eq_add_neg, mul_neg] using this
  refine ⟨?_, hupn n⟩
  calc U 0 / 2 ≤ U 0 * (1 - n * δ) := by nlinarith
    _ ≤ U 0 * (1 - δ) ^ n := by gcongr
    _ ≤ U n := hpow n

theorem drift_in_range (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : n ≤ ⌊1 / (2 * δ)⌋₊) :
    n * δ ≤ 1 / 2 := by
  have h1 : (n : ℝ) ≤ 1 / (2 * δ) :=
    (Nat.cast_le.2 hn).trans (Nat.floor_le (by positivity))
  calc n * δ ≤ 1 / (2 * δ) * δ := by gcongr
    _ = 1 / 2 := by field_simp

/-! ## Mixing and irrelevant coordinates -/

theorem mixing_below_half (B₀ : ℝ) (h5 : 5 * B₀ < 1) : 2 * B₀ < 1 / 2 := by
  linarith

theorem irrelevant_iterate (r s : ℕ → ℝ) (C : ℝ)
    (hstep : ∀ n, r (n + 1) ≤ r n / 4 + C * s n) :
    ∀ n, r n ≤ r 0 / 4 ^ n + C * ∑ j ∈ range n, s j / 4 ^ (n - 1 - j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∑ j ∈ range (n + 1), s j / 4 ^ (n + 1 - 1 - j) =
        (∑ j ∈ range n, s j / 4 ^ (n - 1 - j)) / 4 + s n := by
      rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, div_one, sum_div]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.1 hj
      have : n - j = (n - 1 - j) + 1 := by omega
      rw [this, pow_succ, div_div]
    rw [key]
    calc r (n + 1) ≤ r n / 4 + C * s n := hstep n
      _ ≤ (r 0 / 4 ^ n + C * ∑ j ∈ range n, s j / 4 ^ (n - 1 - j)) / 4 + C * s n := by
          gcongr
      _ = r 0 / 4 ^ (n + 1) + C * ((∑ j ∈ range n, s j / 4 ^ (n - 1 - j)) / 4 + s n) := by
          rw [pow_succ]; ring

theorem geom_quarter_le (n : ℕ) : ∑ j ∈ range n, (1 : ℝ) / 4 ^ (n - 1 - j) ≤ 4 / 3 := by
  have h : ∑ j ∈ range n, (1 : ℝ) / 4 ^ (n - 1 - j) = ∑ k ∈ range n, (1 / 4 : ℝ) ^ k := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [one_div_pow, show n - 1 - (n - 1 - k) = k by omega]
  rw [h, geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

/-- **The irrelevant floor.** -/
theorem irrelevant_floor (r B : ℕ → ℝ) (C B₀ : ℝ) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    (h5 : 5 * B₀ < 1) (hBnn : ∀ n, 0 ≤ B n) (hB : ∀ n, B n ≤ 2 * B₀)
    (hstep : ∀ n, r (n + 1) ≤ r n / 4 + C * (B n ^ 2 / (1 - B n))) (n : ℕ) :
    r n ≤ r 0 / 4 ^ n + 80 / 9 * C * B₀ ^ 2 := by
  have hit := irrelevant_iterate r (fun n => B n ^ 2 / (1 - B n)) C hstep n
  have hs : ∀ j, B j ^ 2 / (1 - B j) ≤ 20 / 3 * B₀ ^ 2 := by
    intro j
    have hden : (3 : ℝ) / 5 ≤ 1 - B j := by linarith [hB j]
    rw [div_le_iff₀ (by linarith)]
    have : B j ^ 2 ≤ 4 * B₀ ^ 2 := by nlinarith [hB j, hBnn j]
    nlinarith [sq_nonneg B₀]
  have hsum : ∑ j ∈ range n, B j ^ 2 / (1 - B j) / 4 ^ (n - 1 - j) ≤ 80 / 9 * B₀ ^ 2 := by
    calc ∑ j ∈ range n, B j ^ 2 / (1 - B j) / 4 ^ (n - 1 - j)
        ≤ ∑ j ∈ range n, 20 / 3 * B₀ ^ 2 * (1 / 4 ^ (n - 1 - j)) := by
          refine sum_le_sum fun j _ => ?_
          rw [div_eq_mul_one_div]
          gcongr
          exact hs j
      _ = 20 / 3 * B₀ ^ 2 * ∑ j ∈ range n, (1 : ℝ) / 4 ^ (n - 1 - j) := by rw [mul_sum]
      _ ≤ 20 / 3 * B₀ ^ 2 * (4 / 3) := by gcongr; exact geom_quarter_le n
      _ = 80 / 9 * B₀ ^ 2 := by ring
  calc r n ≤ r 0 / 4 ^ n + C * ∑ j ∈ range n, B j ^ 2 / (1 - B j) / 4 ^ (n - 1 - j) := hit
    _ ≤ r 0 / 4 ^ n + C * (80 / 9 * B₀ ^ 2) := by gcongr
    _ = r 0 / 4 ^ n + 80 / 9 * C * B₀ ^ 2 := by ring

/-- **Theorem *Uniform iteration* (iv), for a general initial presentation.** With the affine
relation `‖r_{n+1}‖ ≤ ‖r_n‖/4 + ‖g_n‖`, sources `‖g_n‖ ≤ C_g β_n²` and `β_n ≤ 2 β₀` (part (ii)),
`‖r_n‖ ≤ 4^{-n} ‖r_0‖ + (16/3) C_g β₀²` for every `n` and every `r_0`. -/
theorem irrelevant_floor_beta (r β : ℕ → ℝ) (Cg β₀ : ℝ) (hC : 0 ≤ Cg) (hβnn : ∀ n, 0 ≤ β n)
    (hβ : ∀ n, β n ≤ 2 * β₀) (hstep : ∀ n, r (n + 1) ≤ r n / 4 + Cg * β n ^ 2) (n : ℕ) :
    r n ≤ r 0 / 4 ^ n + 16 / 3 * Cg * β₀ ^ 2 := by
  have hit := irrelevant_iterate r (fun n => β n ^ 2) Cg hstep n
  have hs : ∀ j, β j ^ 2 ≤ 4 * β₀ ^ 2 := fun j => by nlinarith [hβ j, hβnn j]
  have hsum : ∑ j ∈ range n, β j ^ 2 / 4 ^ (n - 1 - j) ≤ 16 / 3 * β₀ ^ 2 := by
    calc ∑ j ∈ range n, β j ^ 2 / 4 ^ (n - 1 - j)
        ≤ ∑ j ∈ range n, 4 * β₀ ^ 2 * (1 / 4 ^ (n - 1 - j)) := by
          refine sum_le_sum fun j _ => ?_
          rw [div_eq_mul_one_div]
          gcongr
          exact hs j
      _ = 4 * β₀ ^ 2 * ∑ j ∈ range n, (1 : ℝ) / 4 ^ (n - 1 - j) := by rw [mul_sum]
      _ ≤ 4 * β₀ ^ 2 * (4 / 3) := by gcongr; exact geom_quarter_le n
      _ = 16 / 3 * β₀ ^ 2 := by ring
  calc r n ≤ r 0 / 4 ^ n + Cg * ∑ j ∈ range n, β j ^ 2 / 4 ^ (n - 1 - j) := hit
    _ ≤ r 0 / 4 ^ n + Cg * (16 / 3 * β₀ ^ 2) := by gcongr
    _ = r 0 / 4 ^ n + 16 / 3 * Cg * β₀ ^ 2 := by ring

/-- **The carrier stability bounds** (`eq:carrierstability`): the canonical coefficients, which
start from `r*_0 = 0`, obey `‖r*_n‖ ≤ (16/3) C_g β₀²`, and every presentation obeys
`‖r_n - r*_n‖ ≤ 4^{-n} ‖r_0‖ + (32/3) C_g β₀²`, where `d n = ‖r_n - r*_n‖ ≤ ‖r_n‖ + ‖r*_n‖`
by the triangle inequality. -/
theorem carrier_stability (r rs β : ℕ → ℝ) (Cg β₀ : ℝ) (hC : 0 ≤ Cg) (hβnn : ∀ n, 0 ≤ β n)
    (hβ : ∀ n, β n ≤ 2 * β₀) (hstep : ∀ n, r (n + 1) ≤ r n / 4 + Cg * β n ^ 2)
    (hsteps : ∀ n, rs (n + 1) ≤ rs n / 4 + Cg * β n ^ 2) (hrs0 : rs 0 = 0)
    (d : ℕ → ℝ) (hd : ∀ n, d n ≤ r n + rs n) (n : ℕ) :
    rs n ≤ 16 / 3 * Cg * β₀ ^ 2 ∧ d n ≤ r 0 / 4 ^ n + 32 / 3 * Cg * β₀ ^ 2 := by
  have h1 := irrelevant_floor_beta rs β Cg β₀ hC hβnn hβ hsteps n
  have h2 := irrelevant_floor_beta r β Cg β₀ hC hβnn hβ hstep n
  rw [hrs0, zero_div, zero_add] at h1
  exact ⟨h1, by linarith [hd n]⟩

end QEG.N.Gravity
