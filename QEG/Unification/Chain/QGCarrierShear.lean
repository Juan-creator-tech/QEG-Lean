module

public import QEG.Unification.Chain.QGMoments

/-!
# The fast block at the cell value of the carrier shear weight

**Starting points**: Paper V, Proposition `prop:v132unitweights` (the carrier pole weights `(a, b)_car = (1, 0)`,
realized on the cell scale by the values `(a₀, b₀)` of Proposition `prop:qeguvpoleconditions`, with
`b₀ = −1.132403·10⁻⁴³ ≤ 0`); the fast block (`QGFastBlock`, `QGGap`); the Gaussian moments (`QGMoments`).

The shear weight entering the fast frequencies `√(|σ| + νm_j)` is the cell value `b₀`, which is nonpositive and of
size below `10⁻⁴⁰`; the least frequency is `(1 + νb₀)^{1/2}`, which is `1` up to less than `10⁻⁹⁰`. This module gives
the gap and the moments of the fast block for every shear weight `b ∈ [−10⁻⁴⁰, 0]`, with the floor `1 − 10⁻⁹⁰`.

* `cell_shear_mass`: `−10⁻⁹⁰ ≤ νb` for `0 < ν ≤ 2.2·10⁻⁵²`, `−10⁻⁴⁰ ≤ b`.
* `freq_floor_cell`: every fast frequency is at least `Δ_f := 1 − 10⁻⁹⁰`.
* `carrier_gap_cell`, `carrier_gap_window_cell`: the gap `Δ_f` of the dressed fast operator at every step of the
  window (Brascamp–Lieb, Feynman–Kac–Prékopa, cited, as in `QGGap`).
* `gap_window_cell`: `Δ_f ≥ 1 − 10⁻²⁰`, the gap hypothesis of the flow chain.
* `fast_moment_cell`: the fourth moment of `|y|²` under the Gaussian vacuum, `∫|y|⁴ ≤ Y₂²` with
  `Y₂ = √462/Δ_f ≤ 43/2`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix MeasureTheory ProbabilityTheory

/-- the frequency floor of the fast block at the cell values -/
noncomputable def deltaF : ℝ := 1 - 1 / 10 ^ 90

theorem deltaF_pos : 0 < deltaF := by unfold deltaF; norm_num

theorem cell_shear_mass {ν b : ℝ} (hν : 0 < ν) (hν' : ν ≤ 2.2e-52) (hb0 : -(1 / 10 ^ 40) ≤ b) (hb : b ≤ 0) :
    -(1 / 10 ^ 90) ≤ ν * b := by
  have : ν * (-(1 / 10 ^ 40)) ≤ ν * b := mul_le_mul_of_nonneg_left hb0 hν.le
  nlinarith

/-- **The frequency floor at the cell values**: with nonnegative trace mass and shear mass at least `−10⁻⁹⁰`, every
fast frequency is at least `1 − 10⁻⁹⁰`. -/
theorem freq_floor_cell {mτ mS : ℝ} (hτ : 0 ≤ mτ) (hS : -(1 / 10 ^ 90) ≤ mS) (j : Fin 42) :
    deltaF ≤ fastFreq mτ mS j := by
  have hs := (fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)).1
  have hm : -(1 / 10 ^ 90) ≤ fastM mτ mS j := by
    unfold fastM; split_ifs
    · linarith [(by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 90)]
    · exact hS
  unfold fastFreq fastS deltaF at *
  exact Real.le_sqrt_of_sq_le (by nlinarith [(by norm_num : (0 : ℝ) < 1 / 10 ^ 90),
    (by norm_num : (1 : ℝ) / 10 ^ 90 < 1)])

/-- **The gap of the dressed fast operator at the cell values** (CJP Eq. `gap`, Supplement Lemma S-dressed (b)), with
`W ≥ Δ_f` (`freq_floor_cell`) and the Brascamp–Lieb inequality (cited). -/
theorem carrier_gap_cell {mτ mS : ℝ} (hτ : 0 ≤ mτ) (hS : -(1 / 10 ^ 90) ≤ mS)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Hp Nf : LinearMap.BilinForm ℝ E) (R : Set E) (E₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : E → Ω → Fin 42 → ℝ)
    (Hv : Ω → Matrix (Fin 42) (Fin 42) ℝ) (hHv : ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ y ∈ R, Hp y y - E₀ * Nf y y = 1 / 2 * ∫ ω, g y ω ⬝ᵥ g y ω ∂μ)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ ω, g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ g y ω) ∂μ)
    (hi1 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ g y ω)) μ)
    (hi2 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ g y ω) μ) :
    ∀ y ∈ R, deltaF * Nf y y ≤ Hp y y - E₀ * Nf y y :=
  Gravity.FastGapBL.fast_gap Hp Nf R E₀ deltaF_pos μ g (Matrix.diagonal (fastFreq mτ mS))
    (Gravity.FastGapBL.diag_lower _ (freq_floor_cell hτ hS)) Hv hHv hdir hBL hi1 hi2

/-- **The gap at every step of the scale window, at the cell values** (CJP Supplement, Lemma S-dressed (a), (b)): the
fast quartic of the step is convex on the window (`Principle.H4_convex_window`), Feynman–Kac and Prékopa (cited)
give the log-concavity, and `carrier_gap_cell` gives the gap `Δ_f`. -/
theorem carrier_gap_window_cell (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * Principle.gammaQEG)
    (hl1 : lam 1 0 = 6 * Principle.gammaQEG) (hl2 : lam 2 0 = Principle.gammaQEG) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    {mτ mS : ℝ} (hτ : 0 ≤ mτ) (hS : -(1 / 10 ^ 90) ≤ mS)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Hp Nf : LinearMap.BilinForm ℝ E) (R : Set E) (E₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : E → Ω → Fin 42 → ℝ)
    (Hv : Ω → Matrix (Fin 42) (Fin 42) ℝ)
    (hFKP : ConvexOn ℝ Set.univ (Gravity.FastPotential.H4V (fun i => lam i n)) → ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ y ∈ R, Hp y y - E₀ * Nf y y = 1 / 2 * ∫ ω, g y ω ⬝ᵥ g y ω ∂μ)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ ω, g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ g y ω) ∂μ)
    (hi1 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ mS) + Hv ω))⁻¹ *ᵥ g y ω)) μ)
    (hi2 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ g y ω) μ) :
    ∀ y ∈ R, deltaF * Nf y y ≤ Hp y y - E₀ * Nf y y :=
  carrier_gap_cell hτ hS Hp Nf R E₀ μ g Hv (hFKP (Principle.H4_convex_window lam hl0 hl1 hl2 n hwin))
    hdir hBL hi1 hi2

/-- The gap hypothesis `Δ_n ≥ 1 − 10⁻²⁰` of the flow chain holds with `Δ_n = Δ_f`. -/
theorem gap_window_cell : (1 : ℝ) - 1 / 10 ^ 20 ≤ deltaF := by unfold deltaF; norm_num

/-- `Y₂ = √462/Δ_f ≤ 43/2`. -/
theorem Y2cell_le : Real.sqrt 462 / deltaF ≤ 43 / 2 := by
  have h : Real.sqrt 462 ≤ 21.4943 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [div_le_iff₀ deltaF_pos]; unfold deltaF; nlinarith

/-- **The moments of the Gaussian vacuum at the cell values** (CJP Supplement, Eq. `SY`): the variances
`σ_j² = 1/(2ω_j)` satisfy `Δ_f σ_j² ≤ 1/2` (`freq_floor_cell`); with the fourth moment of `|y|²` given by
Isserlis–Wick (cited, `hW`), `∫|y|⁴ ≤ Y₂²`, `Y₂ = √462/Δ_f ≤ 43/2`. -/
theorem fast_moment_cell {ν mτ b : ℝ} (hτ : 0 ≤ mτ) (hS : -(1 / 10 ^ 90) ≤ ν * b)
    (hW : ∫ y, normSq42 y ^ 2 ∂fastVacuum ν mτ b = (∑ j, oscVar (fastFreq mτ (ν * b) j)) ^ 2 +
      2 * ∑ j, oscVar (fastFreq mτ (ν * b) j) ^ 2) :
    ∫ y, normSq42 y ^ 2 ∂fastVacuum ν mτ b ≤ (Real.sqrt 462 / deltaF) ^ 2 ∧
      0 ≤ Real.sqrt 462 / deltaF ∧ Real.sqrt 462 / deltaF ≤ 43 / 2 := by
  have hd := deltaF_pos
  have hv : ∀ j, 0 ≤ deltaF * oscVar (fastFreq mτ (ν * b) j) ∧
      deltaF * oscVar (fastFreq mτ (ν * b) j) ≤ 1 / 2 := fun j => by
    have hf := freq_floor_cell hτ hS j
    have hfp : 0 < fastFreq mτ (ν * b) j := lt_of_lt_of_le hd hf
    unfold oscVar
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hm := moment_two_le _ (fun j => (hv j).1) (fun j => (hv j).2)
  refine ⟨?_, by positivity, Y2cell_le⟩
  rw [hW, div_pow, Real.sq_sqrt (by norm_num), le_div_iff₀ (by positivity)]
  have e1 : ∑ j, deltaF * oscVar (fastFreq mτ (ν * b) j) = deltaF * ∑ j, oscVar (fastFreq mτ (ν * b) j) := by
    rw [Finset.mul_sum]
  have e2 : ∑ j, (deltaF * oscVar (fastFreq mτ (ν * b) j)) ^ 2 =
      deltaF ^ 2 * ∑ j, oscVar (fastFreq mτ (ν * b) j) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2] at hm
  nlinarith [hm]

end QEG.Unification.Chain
