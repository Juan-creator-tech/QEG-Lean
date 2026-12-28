module

public import Mathlib

/-!
# Quantum gravity, tanda 12: the canonical block step and the growth of the trace mass

Paper V chain. A block of `2³` cells is replaced by its normalized average
`ξ̄ = 2^{-3/2} Σ_c ξ_c`, `π̄ = 2^{-3/2} Σ_c π_c`, and the canonical rescaling
`ξ' = 2^{-1/2} ξ̄`, `π' = 2^{1/2} π̄`, `H' = 2 H_eff` restores the unit coefficient of
the retained momentum form. On a block configuration this gives (`canonical_scaling`):
vacuum energy `× 16`, momentum form `× 1`, mass `× 4`, quartic `× 1`. With the positive
first-order tadpole of the trace (`tadpole_nonneg`) and a Schur correction bounded by
`𝔎 B²/(1-B)`, the trace mass obeys `μ' ≥ 4 (μ - 𝔎 B²/(1-B))` (`trace_mass_step`), which is the
one-step mass relation used in the uniform iteration.
-/

@[expose] public section

namespace QEG.N.Gravity.CanonicalStep

open Real

/-- **Canonical scaling of one cell polynomial.** On a block configuration
`ξ_c = 2^{-3/2} ξ̄ = ξ'/2`, `π_c = 2^{-3/2} π̄ = π'/4`, eight copies of
`ε + π²/2 + μ ξ²/2 + u ξ⁴/4`, multiplied by the factor two of `H' = 2 H_eff`, are
`16 ε + π'²/2 + (4μ) ξ'²/2 + u ξ'⁴/4`. -/
theorem canonical_scaling (ε μ u ξ' π' : ℝ) :
    2 * (8 * (ε + (π' / 4) ^ 2 / 2 + μ * (ξ' / 2) ^ 2 / 2 + u * (ξ' / 2) ^ 4 / 4)) =
      16 * ε + π' ^ 2 / 2 + (4 * μ) * ξ' ^ 2 / 2 + u * ξ' ^ 4 / 4 := by
  ring

/-- The block configuration is the one of the normalized averages: `2^{-3/2}·2^{1/2} = 1/2`
and `2^{-3/2}·2^{-1/2} = 1/4`. -/
theorem block_factors :
    (2 : ℝ) ^ (-(3 : ℝ) / 2) * 2 ^ ((1 : ℝ) / 2) = 1 / 2 ∧
    (2 : ℝ) ^ (-(3 : ℝ) / 2) * 2 ^ (-(1 : ℝ) / 2) = 1 / 4 := by
  constructor
  · rw [← Real.rpow_add (by norm_num)]
    norm_num [Real.rpow_neg_one]
  · rw [← Real.rpow_add (by norm_num)]
    rw [show (-(3 : ℝ) / 2 + -(1 : ℝ) / 2) = -2 by norm_num, Real.rpow_neg (by norm_num)]
    norm_num

/-- The canonical commutator is preserved: `2^{-1/2}·2^{1/2} = 1`. -/
theorem canonical_commutator : (2 : ℝ) ^ (-(1 : ℝ) / 2) * 2 ^ ((1 : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add (by norm_num)]; norm_num

/-- The exact fast-vacuum variance of one component of mass `μ`: the Gaussian variance
`1/(2ω_σ)` of each fast character, with Haar weight `1/8`, summed over the seven nonzero cube
characters (three of weight one, three of weight two, one of weight three). -/
noncomputable def fastVar (μ : ℝ) : ℝ :=
  (1 / ((16 : ℕ) : ℝ)) * (((3 : ℕ) : ℝ) / Real.sqrt (1 + μ) + ((3 : ℕ) : ℝ) / Real.sqrt (((2 : ℕ) : ℝ) + μ) +
    1 / Real.sqrt (((3 : ℕ) : ℝ) + μ))

theorem fastVar_pos {μ : ℝ} (hμ : -1 < μ) : 0 < fastVar μ := by
  unfold fastVar
  push_cast
  have h1 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 (by linarith)
  have h2 : 0 < Real.sqrt (2 + μ) := Real.sqrt_pos.2 (by linarith)
  have h3 : 0 < Real.sqrt (3 + μ) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- **The first-order trace tadpole is nonnegative.** With `Θ = 3 v_τ + 5 κ_V v_S`, the tadpole
`γ₄ (3Θ + 18 v_τ)` of the trace flow is nonnegative (masses above `−1`: the shear mass `νb₀` is negative). -/
theorem tadpole_nonneg {γ κ μτ μS : ℝ} (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hτ : -1 < μτ) (hS : -1 < μS) :
    0 ≤ γ * (3 * (3 * fastVar μτ + 5 * κ * fastVar μS) + 18 * fastVar μτ) := by
  have := fastVar_pos hτ
  have := fastVar_pos hS
  positivity

/-- **One-step trace mass relation.** If `μ' = 4 (μ + t + s)` with a nonnegative tadpole `t`
and a Schur correction `|s| ≤ 𝔎 B²/(1-B)`, then `4 (μ - c) ≤ μ'` with
`c = 𝔎 B²/(1-B)`. -/
theorem trace_mass_step (μ μ' t s K B : ℝ) (hflow : μ' = 4 * (μ + t + s)) (ht : 0 ≤ t)
    (hs : |s| ≤ K * B ^ 2 / (1 - B)) :
    4 * (μ - K * B ^ 2 / (1 - B)) ≤ μ' := by
  have := neg_abs_le s
  rw [hflow]; nlinarith

/-- **Mass growth from the derived flow.** Along a sequence obeying the trace flow with
nonnegative tadpoles and Schur corrections bounded by `𝔎 B_n²/(1-B_n)`, the one-step relation
of the uniform iteration holds at every step. -/
theorem trace_mass_relation (μ t s B : ℕ → ℝ) (K : ℝ)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n, 0 ≤ t n)
    (hs : ∀ n, |s n| ≤ K * B n ^ 2 / (1 - B n)) :
    ∀ n, 4 * (μ n - K * B n ^ 2 / (1 - B n)) ≤ μ (n + 1) :=
  fun n => trace_mass_step (μ n) (μ (n + 1)) (t n) (s n) K (B n) (hflow n) (ht n) (hs n)

end QEG.N.Gravity.CanonicalStep
