module

public import QEG.Principle.CouplingChains
public import QEG.Gravity.IterationPaper

/-!
# The uniform iteration at the carrier point, from the derived couplings

The quartic scale `γ₄ = gammaQEG` is read from the fine-structure invariant derived from the
principle (`QEG.Principle.BridgeChains`) and `ν = nuQEG` is the gravitational unit of the carrier.
At these values the mixing bound `B₀`, the coefficient-level mixing `β₀`, the relative changes
`δ, χ` of the quartics and the small-cell condition are computed, and the uniform iteration holds
for every window of `N + 1 ≤ 10⁸⁵ + 1` steps with `ϑ = 11/10`, `C_g = 385`
(`carrier_iteration`). The trace mass `μ₀ = 3 ν a₀` with `a₀ ≥ 1 - 10⁻⁴⁰` is the fixed-connectivity
value of a previous manuscript of the author.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Gravity

/-- The coefficient-level mixing at the carrier point, `β₀ = 𝒦_q γ₄ Y₃/√8` with `𝒦_q = 9`. -/
noncomputable def betaQEG : ℝ := 9 * gammaQEG * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8)

theorem betaQEG_window : 0 ≤ betaQEG ∧ betaQEG ≤ 1.72e-93 := by
  obtain ⟨-, y3, -⟩ := QEG.Gravity.CarrierInputs.fast_moments
  refine ⟨by unfold betaQEG; have := gammaQEG_pos; positivity, ?_⟩
  exact CoeffSource.beta0_range gammaQEG 9 _ gammaQEG_pos.le gammaQEG_window.2 (by norm_num)
    (by norm_num) (Real.sqrt_nonneg _) (by linarith)

/-- The mixing bound at the carrier point. -/
noncomputable def BzeroQEG : ℝ :=
  Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
    ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 gammaQEG gammaQEG

theorem BzeroQEG_window : BzeroQEG ≤ 7e-46 :=
  CarrierInputs.B0_range gammaQEG 9 gammaQEG_window.1 gammaQEG_window.2 (by norm_num) (by norm_num)

/-- **The uniform iteration at the carrier point** (Section 7.3). With the initial quartics
`(9, 6, 1) γ₄` at the derived `γ₄ = gammaQEG`, `𝒦_q = 9`, `C_g = 385`, `ϑ = 11/10`, the relative
changes `δ = 2 C_g ϑ² β₀²/γ₄` and `χ = 2 ϑ² β₀² 10⁻²⁶/γ₄`, the trace mass `μ₀ = 3 ν a₀` with
`a₀ ≥ 1 - 10⁻⁴⁰` and any number of steps `N ≤ 10⁸⁵`, the one-step relations of the block map give,
for every `n ≤ N + 1`: the quartics stay within `[λ_{i,0}/2, (11/10) λ_{i,0}]`; the mixing obeys
`B_n ≤ 2 B₀ ≤ 1.4·10⁻⁴⁵` and `β_n ≤ (11/10) β₀`; the trace mass grows as `3ⁿ μ₀`; and the
irrelevant couplings obey `‖r_n‖ ≤ 4^{-n} ‖r₀‖ + 6.1·10⁻¹⁸³`. The small-cell condition and the
window are derived here, not assumed. -/
theorem carrier_iteration
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG) (hl1 : lam 1 0 = 6 * gammaQEG)
    (hl2 : lam 2 0 = gammaQEG) (N : ℕ) (hN : N ≤ 10 ^ 85)
    (hqstep : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      ∀ i, lam i n * (1 - (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
          2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG)) ≤ lam i (n + 1) ∧
        lam i (n + 1) ≤ lam i n * (1 + (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
          2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG)))
    (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8))
    (μ t s : ℕ → ℝ) (a₀ : ℝ) (ha₀ : 1 - 1e-40 ≤ a₀) (hμ0 : μ 0 = 3 * nuQEG * a₀)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n ≤ N, 0 ≤ t n)
    (hs : ∀ n ≤ N, |s n| ≤ 2 * 385 * β n ^ 2)
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hJ : ‖J‖ ≤ 1 / 4)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hg : ∀ n ≤ N, ‖g n‖ ≤ 385 * β n ^ 2) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
        ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 (κp n) (κm n) ≤ 2 * BzeroQEG ∧
      2 * BzeroQEG ≤ 1.4e-45 ∧ β n ≤ 11 / 10 * betaQEG) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 6.1e-183) := by
  obtain ⟨y2, y3, y4⟩ := QEG.Gravity.CarrierInputs.fast_moments
  have hγ := gammaQEG_pos
  obtain ⟨hb0, hb⟩ := betaQEG_window
  obtain ⟨hδ, hχ, hwin, hpow⟩ := CoeffSource.drift_window betaQEG gammaQEG N hb0 hb
    gammaQEG_window.1 hN
  have h0 : ∀ i, 0 < lam i 0 := by
    intro i; fin_cases i <;> simp [hl0, hl1, hl2] <;> linarith
  have hκp0 : κp 0 = gammaQEG := by
    rw [hκp 0]; simp [div_self (h0 0).ne', div_self (h0 1).ne', div_self (h0 2).ne']
  have hβ0 : β 0 = betaQEG := by rw [hβ 0, hκp0]; rfl
  have hμ : 6.5e-52 ≤ μ 0 := by
    rw [hμ0]; exact CarrierInputs.mu_range nuQEG a₀ nuQEG_window.1 ha₀
  obtain ⟨-, -, h8⟩ := CoeffSource.canonical_coeff_carrier betaQEG hb0 hb
  have hB := BzeroQEG_window
  have h10 : 10 * BzeroQEG < 1 := by linarith
  have hδχ : 0 ≤ 2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
      2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG := by positivity
  have hwin' : ((N + 1 : ℕ) : ℝ) * (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
      2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG) ≤ 1 / 2 := by
    push_cast; exact hwin
  obtain ⟨i1, i2, i3, i4⟩ := IterationPaper.uniform_iteration lam _ _ (11 / 10) N hδχ h0 hqstep
    hwin' hpow (le_refl _) gammaQEG 9 ((1 / 2) * Real.sqrt (42 * 44))
    (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 hγ
    (by norm_num) (by positivity) (Real.sqrt_nonneg _) (by positivity) one_pos (by norm_num)
    κp κm β hκp hκm hβ μ t s 385 (by norm_num) hflow ht hs r g J hJ hr hg h10
    (by rw [hβ0]; linarith)
  have hBnn : 0 ≤ BzeroQEG := by unfold BzeroQEG Mixing.BN Mixing.U2; positivity
  refine ⟨i1, fun n hn => ?_, i3, fun n hn => ?_⟩
  · obtain ⟨a, b, -, d⟩ := i2 n hn
    refine ⟨le_trans a b, by linarith, by rw [hβ0] at d; exact d⟩
  · have := i4 n hn
    rw [hβ0] at this
    obtain ⟨c1, -, -⟩ := CoeffSource.canonical_coeff_carrier betaQEG hb0 hb
    linarith

/-- **The uniform iteration at the carrier point from the coefficient bound** (Lemma S-coeff and
Eq. `onestep`). The trace mass is the coefficient of `u_τ²/2`, so its Schur correction is twice a
generated coefficient; the quartic couplings change in one step by a generated coefficient; and the
irrelevant source consists of generated coefficients. With every generated coefficient bounded by
`C_g β_n² = 385 β_n²` (`generated_coeff_bound`, `generated_coeff_carrier`), the one-step relations of
`carrier_iteration` follow, and so do its conclusions. -/
theorem carrier_iteration_coeff
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG) (hl1 : lam 1 0 = 6 * gammaQEG)
    (hl2 : lam 2 0 = gammaQEG) (N : ℕ) (hN : N ≤ 10 ^ 85)
    (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8))
    (cq : Fin 3 → ℕ → ℝ) (hlam : ∀ i n, lam i (n + 1) = lam i n + cq i n)
    (hcq : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      ∀ i, |cq i n| ≤ 385 * β n ^ 2)
    (μ t s cs : ℕ → ℝ) (a₀ : ℝ) (ha₀ : 1 - 1e-40 ≤ a₀) (hμ0 : μ 0 = 3 * nuQEG * a₀)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n ≤ N, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → 0 ≤ t n)
    (hscs : ∀ n, s n = 2 * cs n) (hcs : ∀ n ≤ N, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → |cs n| ≤ 385 * β n ^ 2)
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hJ : ‖J‖ ≤ 1 / 4)
    (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (hgk : ∀ n ≤ N, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → ∀ k, |g n k| ≤ 385 * β n ^ 2) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
        ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 (κp n) (κm n) ≤ 2 * BzeroQEG ∧
      2 * BzeroQEG ≤ 1.4e-45 ∧ β n ≤ 11 / 10 * betaQEG) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 6.1e-183) := by
  have hγ := gammaQEG_pos
  obtain ⟨hb0, -⟩ := betaQEG_window
  have h0 : ∀ i, gammaQEG ≤ lam i 0 := by
    intro i; fin_cases i <;> simp [hl0, hl1, hl2] <;> linarith
  have hqstep : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      ∀ i, lam i n * (1 - (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
          2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG)) ≤ lam i (n + 1) ∧
        lam i (n + 1) ≤ lam i n * (1 + (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
          2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG)) := by
    intro n hwin i
    have hpos : ∀ i, 0 < lam i 0 := fun i => lt_of_lt_of_le hγ (h0 i)
    have hrat : ∀ i, lam i n / lam i 0 ≤ 11 / 10 := fun i => by
      rw [div_le_iff₀ (hpos i)]; linarith [(hwin i).2]
    have hrat' : ∀ i, 1 / 2 ≤ lam i n / lam i 0 := fun i => by
      rw [le_div_iff₀ (hpos i)]; linarith [(hwin i).1]
    have hκ : κp n ≤ 11 / 10 * gammaQEG := by
      rw [hκp n, mul_comm (11 / 10 : ℝ)]
      exact mul_le_mul_of_nonneg_left (max_le (max_le (hrat 0) (hrat 1)) (hrat 2)) hγ.le
    have hκ0 : 0 ≤ κp n := by
      rw [hκp n]
      exact mul_nonneg hγ.le (le_trans (by linarith [hrat' 0]) (le_max_left _ _ |>.trans
        (le_max_left _ _)))
    have hβn : β n ≤ 11 / 10 * betaQEG := by
      rw [hβ n]
      exact CoeffSource.beta_window 9 _ gammaQEG (κp n) (11 / 10) (by norm_num) (by positivity) hκ
    have hβn0 : 0 ≤ β n := by rw [hβ n]; positivity
    have hsq : β n ^ 2 ≤ (11 / 10) ^ 2 * betaQEG ^ 2 := by
      have := pow_le_pow_left₀ hβn0 hβn 2; rwa [mul_pow] at this
    have hlo : gammaQEG / 2 ≤ lam i n := le_trans (by linarith [h0 i]) (hwin i).1
    have hln : 0 < lam i n := lt_of_lt_of_le (by linarith) hlo
    have hδ : |cq i n| ≤ lam i n * (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG) := by
      refine (hcq n hwin i).trans ?_
      rw [mul_div_assoc', le_div_iff₀ hγ]
      nlinarith [sq_nonneg betaQEG]
    have hχ0 : 0 ≤ 2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG := by positivity
    have hm := hlam i n
    constructor
    · nlinarith [neg_abs_le (cq i n), mul_nonneg hln.le hχ0]
    · nlinarith [le_abs_self (cq i n), mul_nonneg hln.le hχ0]
  have hwinN : ∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0 := by
    obtain ⟨hb0', hb'⟩ := betaQEG_window
    obtain ⟨-, -, hwin, hpow⟩ := CoeffSource.drift_window betaQEG gammaQEG N hb0' hb'
      gammaQEG_window.1 hN
    have hδχ : 0 ≤ 2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
        2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG := by positivity
    have hwin' : ((N + 1 : ℕ) : ℝ) * (2 * 385 * (11 / 10) ^ 2 * betaQEG ^ 2 / gammaQEG +
        2 * (11 / 10) ^ 2 * betaQEG ^ 2 * (1 / 10 ^ 26) / gammaQEG) ≤ 1 / 2 := by
      push_cast; exact hwin
    exact IterationPaper.window_of_step lam _ _ (11 / 10) N hδχ
      (fun i => lt_of_lt_of_le hγ (h0 i)) hqstep hwin' hpow (le_refl _)
  have ht' : ∀ n ≤ N, 0 ≤ t n := fun n hn => ht n hn (hwinN n (by omega))
  have hs : ∀ n ≤ N, |s n| ≤ 2 * 385 * β n ^ 2 := by
    intro n hn; rw [hscs n, abs_mul]; norm_num; linarith [hcs n hn (hwinN n (by omega))]
  have hg : ∀ n ≤ N, ‖g n‖ ≤ 385 * β n ^ 2 := by
    intro n hn
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_eq_abs]; exact hgk n hn (hwinN n (by omega)) k
  exact carrier_iteration lam hl0 hl1 hl2 N hN hqstep κp κm β hκp hκm hβ μ t s a₀ ha₀ hμ0 hflow
    ht' hs r g J hJ hr hg

end QEG.Principle
