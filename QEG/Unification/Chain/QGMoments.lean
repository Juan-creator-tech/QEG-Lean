module

public import QEG.Unification.Chain.QGGap

/-!
# The moments of the fast vacuum (CJP Supplement, Eq. `SY`: `Y₂ ≤ 43/2`)

**Starting points**: the frequency floor of the carrier block (`QGGap.freq_floor`: every fast frequency is at least
`Δ_f = 1`); the fourth moment of a centred Gaussian vector with independent components (Isserlis–Wick, cited:
`E|y|⁴ = (Σ σ_j²)² + 2 Σ σ_j⁴`).

* `variance_le`: the variance `σ_j² = 1/(2ω_j)` of a fast oscillator is at most `1/2`.
* `moment_two_le`: with the 42 variances at most `1/2`, `(Σ σ_j²)² + 2 Σ σ_j⁴ ≤ 462 = Y₂²`, `Y₂ = ½√(42·44)`.
* `Y2_le`: `Y₂ ≤ 43/2`.
* `fast_moment`: the hypotheses `hmom`, `hY` of the flow chain for the Gaussian vacuum of the carrier block.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory ProbabilityTheory

/-- the variance of the ground state of an oscillator of frequency `ω` -/
noncomputable def oscVar (ω : ℝ) : ℝ := 1 / (2 * ω)

theorem variance_le {ω : ℝ} (h : 1 ≤ ω) : 0 ≤ oscVar ω ∧ oscVar ω ≤ 1 / 2 := by
  unfold oscVar
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

/-- **The fourth moment** of `|y|²` at variances at most `1/2`: `(Σ σ_j²)² + 2 Σ σ_j⁴ ≤ 42²/4 + 42/2 = 462`. -/
theorem moment_two_le (v : Fin 42 → ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1 / 2) :
    (∑ j, v j) ^ 2 + 2 * ∑ j, v j ^ 2 ≤ 462 := by
  have hs : ∑ j, v j ≤ 21 := by
    calc ∑ j, v j ≤ ∑ _j : Fin 42, (1 / 2 : ℝ) := Finset.sum_le_sum fun j _ => h1 j
      _ = 21 := by simp; norm_num
  have hs0 : 0 ≤ ∑ j, v j := Finset.sum_nonneg fun j _ => h0 j
  have hq : ∑ j, v j ^ 2 ≤ 21 / 2 := by
    calc ∑ j, v j ^ 2 ≤ ∑ _j : Fin 42, (1 / 4 : ℝ) :=
          Finset.sum_le_sum fun j _ => by nlinarith [h0 j, h1 j]
      _ = 21 / 2 := by simp; norm_num
  nlinarith

/-- `Y₂ = ½√(42·44) = √462`, and `Y₂ ≤ 43/2`. -/
theorem Y2_eq : (1 / 2) * Real.sqrt (42 * 44) = Real.sqrt 462 := by
  rw [show (42 * 44 : ℝ) = 4 * 462 by norm_num, Real.sqrt_mul (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring

theorem Y2_le : Real.sqrt 462 ≤ 43 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- **The moment hypotheses of the flow chain** (`Principle.carrier_iteration_generated`: `hmom`, `hY`). The fast
vacuum `μf` is the Gaussian ground state of the 42 fast oscillators of the carrier block, with the variances
`σ_j² = 1/(2ω_j)`, `ω_j = fastFreq mτ (νb) j ≥ 1` (`freq_floor`); its fourth moment of `r2 = |y|²` is
`(Σ σ_j²)² + 2Σ σ_j⁴` (Isserlis–Wick, cited, `hW`), so `∫ r2² ≤ Y₂²` with `Y₂ = ½√(42·44) ≤ 43/2`. -/
theorem fast_moment {ν mτ b : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ mτ) (hb : 0 ≤ b) {Ωf : Type*} [MeasurableSpace Ωf]
    (μf : Measure Ωf) (r2 : Ωf → ℝ)
    (hW : ∫ ω, r2 ω ^ 2 ∂μf = (∑ j, oscVar (fastFreq mτ (ν * b) j)) ^ 2 +
      2 * ∑ j, oscVar (fastFreq mτ (ν * b) j) ^ 2) :
    ∫ ω, r2 ω ^ 2 ∂μf ≤ ((1 / 2) * Real.sqrt (42 * 44)) ^ 2 ∧ 0 ≤ (1 / 2) * Real.sqrt (42 * 44) ∧
      (1 / 2) * Real.sqrt (42 * 44) ≤ 43 / 2 := by
  have hv := fun j => variance_le (freq_floor hτ (mul_nonneg hν hb) j)
  refine ⟨?_, by positivity, Y2_eq ▸ Y2_le⟩
  rw [hW, Y2_eq, Real.sq_sqrt (by norm_num)]
  exact moment_two_le _ (fun j => (hv j).1) (fun j => (hv j).2)

/-- **The Gaussian vacuum of the carrier block**: the product of the ground-state laws of the 42 fast oscillators,
centred Gaussians of variances `σ_j² = 1/(2ω_j)`, `ω_j = fastFreq mτ (νb) j`. -/
noncomputable def fastVacuum (ν mτ b : ℝ) : Measure (Fin 42 → ℝ) :=
  Measure.pi fun j => gaussianReal 0 (oscVar (fastFreq mτ (ν * b) j)).toNNReal

/-- `|y|²` on the fast coordinates -/
def normSq42 (y : Fin 42 → ℝ) : ℝ := ∑ j, y j ^ 2

instance (ν mτ b : ℝ) : IsProbabilityMeasure (fastVacuum ν mτ b) := by
  unfold fastVacuum; infer_instance

/-- **The moment hypotheses on the Gaussian vacuum of the carrier block**: with the fourth moment of `|y|²` under
`fastVacuum` given by Isserlis–Wick (cited, `hW`), `∫ |y|⁴ ≤ Y₂²` with `Y₂ = ½√(42·44) ≤ 43/2`. -/
theorem fast_moment_vacuum {ν mτ b : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ mτ) (hb : 0 ≤ b)
    (hW : ∫ y, normSq42 y ^ 2 ∂fastVacuum ν mτ b = (∑ j, oscVar (fastFreq mτ (ν * b) j)) ^ 2 +
      2 * ∑ j, oscVar (fastFreq mτ (ν * b) j) ^ 2) :
    ∫ y, normSq42 y ^ 2 ∂fastVacuum ν mτ b ≤ ((1 / 2) * Real.sqrt (42 * 44)) ^ 2 ∧
      0 ≤ (1 / 2) * Real.sqrt (42 * 44) ∧ (1 / 2) * Real.sqrt (42 * 44) ≤ 43 / 2 :=
  fast_moment hν hτ hb (fastVacuum ν mτ b) normSq42 hW

end QEG.Unification.Chain
