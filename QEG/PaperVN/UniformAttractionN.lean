module

public import QEG.PaperVN.QuarticMonotoneN
public import QEG.PaperVN.FastPoleCitedN
public import QEG.PaperVN.TwoStepN

/-!
# Uniform iteration and Einstein attraction on the coupled orbit (Paper V, Supplement, Thm S1.43)

On the coupled orbit of Prop. S1.30 (`pole_coupled`): the factor sequence `x` in the flow window, the block steps
realized by the fast block (Lemma S1.44), the pole orbit `μ` of `x` and the quartic flow `u_n = uflow μ` with
factors exactly `x`.

* `quartic_nonincreasing'`, `carrier_nonincreasing'`: the quartics are nonincreasing at every step with only the
  shear mass bounded (the trace mass grows as `4ⁿ`): the shear shell factor `𝒥_SS ≥ 7/512` alone carries the descent;
* `uniform_attraction`: (i) `μ_{τ,n} ≥ 3ⁿμ_{τ,0}`, `−5γ₄ < μ_{S,n} ≤ 0`, the dimensionful shear pole below
  `5γ₄4⁻ⁿ`, vanishing at `n_*`; (ii) every quartic positive, in `[(7/9 − 10⁻²⁴)u_i(0), (1 + 10⁻²⁴)u_i(0)]` (within a
  factor two), nonincreasing, so `U_n ≤ U_0`; (iii) the running window bound is at most `2B_{N,0} < 1/2`;
* `irrelevant_floor`: (v) the affine recursion of the irrelevant coordinates gives
  `‖r_n‖ ≤ 4⁻ⁿ‖r_0‖ + (80/9)C_N B_{N,0}²`.
-/

@[expose] public section

namespace QEG.PaperVN.UniformAttraction

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticMonotone QEG.PaperVN.EtaRemainder
  QEG.PaperVN.QuarticWindow

theorem shell_nonneg {ε μa μb : ℝ} (hε1 : ε < 1) (ha : -ε ≤ μa) (hb : -ε ≤ μb) : 0 ≤ shell μa μb := by
  unfold shell
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun σ hσ => ?_)
  have h := (Finset.mem_filter.1 hσ).2
  have fa := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 - ε)).trans_le (freq_ge_neg hε1 ha h)
  have fb := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 1 - ε)).trans_le (freq_ge_neg hε1 hb h)
  unfold term; positivity

/-- **The quartics are nonincreasing with only the shear mass bounded**: with `μ_τ ≥ −ε`, `μ_S ∈ [−ε, 1]`, quartics
in `[u_i(0)/2, 2u_i(0)]` and `|ρ_i| ≤ ηu_i`, the shear shell factor alone lowers every quartic once
`η·2u_i(0) ≤ (7/512)·(5/2)·(u_j(0)/2)²`-type conditions hold (`hη`). -/
theorem quartic_nonincreasing' (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ) (η ε : ℝ) (n : ℕ) (hε1 : ε < 1)
    (hu0 : ∀ i, 0 < u i 0) (hm : -ε ≤ μτ n ∧ -ε ≤ μS n ∧ μS n ≤ 1)
    (hw : ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0)
    (hρ : ∀ i, |ρ i n| ≤ η * u i n)
    (hη0 : η * (2 * u 0 0) ≤ 5 / 2 * (7 / 512) * (u 1 0 / 2) ^ 2)
    (hη1 : η ≤ 14 * (7 / 512) * (u 2 0 / 2))
    (hη2 : η ≤ 26 * (7 / 512) * (u 2 0 / 2))
    (hstep :
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n) :
    ∀ i, u i (n + 1) ≤ u i n := by
  obtain ⟨a0, b0, b1⟩ := hm
  have hpos : ∀ j, 0 < u j n := fun j => by linarith [(hw j).1, hu0 j]
  have g1 := shell_nonneg hε1 a0 a0
  have g2 := shell_nonneg hε1 a0 b0
  have g3 := shell_ge hε1 b0 b0 b1 b1
  obtain ⟨s0, s1, s2⟩ := hstep
  unfold QEG.N.Gravity.QuarticBeta.shellJ at s0 s1 s2
  rw [beta_trace] at s0
  rw [beta_mixed] at s1
  rw [beta_shear] at s2
  have w0 := hw 0; have w1 := hw 1; have w2 := hw 2
  have hη0' : 0 ≤ η := by
    have := abs_nonneg (ρ 0 n); have := hρ 0; nlinarith [hpos 0]
  intro i
  have hρi := hρ i
  rw [abs_le] at hρi
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hρi ⊢
    rw [s0]
    have e1 : η * u 0 n ≤ η * (2 * u 0 0) := mul_le_mul_of_nonneg_left w0.2 hη0'
    have e2 : (u 1 0 / 2) ^ 2 ≤ u 1 n ^ 2 := pow_le_pow_left₀ (by linarith [hu0 1]) w1.1 2
    have e3 : 5 / 2 * (7 / 512) * u 1 n ^ 2 ≤ 5 / 2 * shell (μS n) (μS n) * u 1 n ^ 2 := by
      have := mul_le_mul_of_nonneg_right g3 (sq_nonneg (u 1 n)); nlinarith
    nlinarith [mul_nonneg g1 (sq_nonneg (u 0 n))]
  · simp only [Fin.mk_one, Fin.isValue] at hρi ⊢
    rw [s1]
    have e1 : η * u 1 n ≤ 14 * (7 / 512) * (u 2 0 / 2) * u 1 n := mul_le_mul_of_nonneg_right hη1 (hpos 1).le
    have e2 : 14 * (7 / 512) * (u 2 0 / 2) * u 1 n ≤ 14 * shell (μS n) (μS n) * u 2 n * u 1 n := by
      have := mul_le_mul g3 w2.1 (by linarith [hu0 2]) (by linarith)
      nlinarith [hpos 1]
    nlinarith [mul_nonneg (mul_nonneg g1 (hpos 0).le) (hpos 1).le, mul_nonneg g2 (sq_nonneg (u 1 n))]
  · simp only [Fin.reduceFinMk, Fin.isValue] at hρi ⊢
    rw [s2]
    have e1 : η * u 2 n ≤ 26 * (7 / 512) * (u 2 0 / 2) * u 2 n := mul_le_mul_of_nonneg_right hη2 (hpos 2).le
    have e2 : 26 * (7 / 512) * (u 2 0 / 2) * u 2 n ≤ 26 * shell (μS n) (μS n) * u 2 n ^ 2 := by
      have := mul_le_mul g3 w2.1 (by linarith [hu0 2]) (by linarith)
      nlinarith [hpos 2]
    nlinarith [mul_nonneg g1 (sq_nonneg (u 1 n))]

/-- **Monotonicity on the carrier orbit without an upper trace bound** (Thm S1.43 (ii)). -/
theorem carrier_nonincreasing' (γ : ℝ) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96)
    (u : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ)
    (h0 : u 0 0 = 9 * γ ∧ u 1 0 = 6 * γ ∧ u 2 0 = γ)
    (hm : ∀ n < nstar γ, -(5 * γ) ≤ μτ n ∧ -(5 * γ) ≤ μS n)
    (hm1 : ∀ n < nstar γ, μS n ≤ 1)
    (hreal : ∀ n < nstar γ, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      StepRealization γ (fun i => u i n) (fun i => u i (n + 1)) (μτ n) (μS n)) :
    ∀ n < nstar γ, ∀ i, u i (n + 1) ≤ u i n := by
  have hγ0 : 0 < γ := by linarith
  have hwin := carrier_window_derived γ hγ hγ1 u μτ μS h0 hm hreal
  intro n hn
  have hw : ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0 := fun i => ⟨(hwin n hn.le i).1, (hwin n hn.le i).2.1⟩
  set ρ : Fin 3 → ℕ → ℝ := fun i n => rem (fun j => u j n) (fun j => u j (n + 1)) (μτ n) (μS n) i
  have hmin : -(1 / 10 ^ 80) ≤ min (μτ n) (μS n) := by
    obtain ⟨a1, a2⟩ := hm n hn
    exact le_min (by nlinarith) (by nlinarith)
  have hu0 : ∀ i, 0 < u i 0 := fun i => by
    obtain ⟨e0, e1, e2⟩ := h0; fin_cases i <;> simp_all <;> linarith
  have hρ : ∀ i, |ρ i n| ≤ 3.6e-173 * u i n := by
    intro i
    have hb := step_bound γ hγ0.le hγ1 _ _ _ _ hmin (hreal n hn hw) i
    have hlow : γ / 2 ≤ u i n := by
      have := (hw i).1
      obtain ⟨e0, e1, e2⟩ := h0
      fin_cases i <;> simp_all <;> linarith
    have hg2 : γ ^ 2 ≤ 5.228e-96 ^ 2 := pow_le_pow_left₀ hγ0.le hγ1 2
    have : 6.4e17 * γ ^ 3 ≤ 3.6e-173 * (γ / 2) := by nlinarith
    calc |ρ i n| ≤ 6.4e17 * γ ^ 3 := hb
      _ ≤ 3.6e-173 * (γ / 2) := this
      _ ≤ 3.6e-173 * u i n := by gcongr
  obtain ⟨e0, e1, e2⟩ := h0
  obtain ⟨a0, b0⟩ := hm n hn
  refine quartic_nonincreasing' u ρ μτ μS 3.6e-173 (5 * γ) n (by linarith) hu0 ⟨a0, b0, hm1 n hn⟩ hw hρ
    (by rw [e0, e1]; nlinarith) (by rw [e2]; linarith) (by rw [e2]; linarith) ?_
  refine ⟨?_, ?_, ?_⟩ <;> simp [ρ, rem]

/-- **(v) The irrelevant floor**: an irrelevant coordinate contracted by the Gaussian factor `1/4`
(`engineering_monomial`) and sourced by at most `C_N` times the normalized Schur remainder `B̂²/(1 − B̂)` with
`B̂ ≤ 2B_{N,0}`, `B_{N,0} ≤ 1/5` (`schur_window`, `window_margin`) obeys `‖r_n‖ ≤ 4⁻ⁿ‖r_0‖ + (80/9)C_N B_{N,0}²`. -/
theorem irrelevant_floor (r Bh : ℕ → ℝ) (C B₀ : ℝ) (hC : 0 ≤ C) (hB0 : 0 ≤ B₀) (hB : B₀ ≤ 1 / 5)
    (hBh0 : ∀ n, 0 ≤ Bh n) (hBh : ∀ n, Bh n ≤ 2 * B₀)
    (hrec : ∀ n, r (n + 1) ≤ r n / 4 + C * (Bh n ^ 2 / (1 - Bh n))) (n : ℕ) :
    r n ≤ (4 : ℝ)⁻¹ ^ n * r 0 + 80 / 9 * C * B₀ ^ 2 := by
  have hε : ∀ n, Bh n ^ 2 / (1 - Bh n) ≤ 20 / 3 * B₀ ^ 2 := fun n =>
    (QEG.PaperV.mixing_factor hB0 hB (hBh0 n) (hBh n)).1
  have h := QEG.PaperV.irrelevant_recursion r (fun n => Bh n ^ 2 / (1 - Bh n)) C (20 / 3 * B₀ ^ 2) hC hrec hε
    (by positivity) n
  calc r n ≤ (4 : ℝ)⁻¹ ^ n * r 0 + 4 / 3 * C * (20 / 3 * B₀ ^ 2) := h
    _ = _ := by ring

theorem pow_gap (n : ℕ) (hn : 1 ≤ n) : (3 : ℝ) ^ n + 1 ≤ 4 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have := ih hk
      rw [pow_succ, pow_succ]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]

open QEG.PaperVN.CoupledOrbit QEG.PaperVN.CoupledClosed QEG.PaperVN.PoleRunning in
/-- **Thm S1.43 (i)–(iii) for every cell coefficient pair in the window** `γ₄ ∈ [5.227, 5.228]·10⁻⁹⁶`,
`ν/4 ≥ 5.4·10⁻⁵³` (the data of `pole_coupled` at that pair): a factor sequence `x` in the window,
block steps realized by the fast block on `StepDom`, the pole orbit `(μ_τ, μ_S)` of `x` with the trace end condition
and `μ_{S,N} = 0`, and the quartic flow driven by it with factors `x`. -/
theorem uniform_attraction_gen {γ ν : ℝ} (g1 : 5.227e-96 ≤ γ) (g2 : γ ≤ 5.228e-96) (hν : 5.4e-53 ≤ ν / 4)
    {N : ℕ} (hN : N = nstar γ) {fa fb fc : ℕ → ℝ}
    (FW : FactorWin fa fb fc) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowR γ N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * (ν / 4))) (hSN : μS N = 0)
    (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ)
    (hBlk : ∀ n, ∀ v a b, StepDom γ v a b →
      StepRealization γ v (Blk n v a b) a b)
    {x : Fac N} (hx : x ∈ Sset N) (hQ : Qm γ N Blk (μτ, μS) = x) :
    let u := fun (i : Fin 3) (n : ℕ) => uflow γ Blk (μτ, μS) n i
    (∀ n ≤ N, 3 ^ n * μτ 0 ≤ μτ n ∧ -(5 * γ) < μS n ∧ μS n ≤ 0 ∧ (1 / 4 : ℝ) ^ n * |μS n| < 5 * γ * (1 / 4) ^ n) ∧
      (∀ n ≤ N, ∀ i, 0 < u i n ∧ src γ i * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ src γ i * (1 + 1e-24) ∧
        src γ i / 2 ≤ u i n ∧ u i n ≤ 2 * src γ i) ∧
      (∀ n < N, ∀ i, u i (n + 1) ≤ u i n) ∧
      (∀ K, 0 ≤ K → K ≤ 9.0001 → ∀ Nw : ℝ, 0 ≤ Nw → Nw ≤ 9.0e88 →
        QEG.N.Gravity.Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
          ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 (64 * (Nw + 1)) (γ * (1 + 1e-24)) ((7 / 9 - 1e-24) * γ) ≤
            2 * QEG.PaperVN.WindowMargin.BNcar K γ Nw ∧
        2 * QEG.PaperVN.WindowMargin.BNcar K γ Nw < 1 / 2) := by
  intro u
  have hγ0 : 0 < γ := by linarith
  have B := finite_boundsR_lo FW hν hγ0 g2 F hτN hSN
  obtain ⟨b0l, b0u, -, -⟩ := B 0 (Nat.zero_le _)
  rw [pow_zero, one_mul] at b0l b0u
  -- the quartic window from the fixed point
  have hwin : ∀ n ≤ N, ∀ i, src γ i * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ src γ i * (1 + 1e-24) := by
    intro n hn i
    have hs : 0 < src γ i := by fin_cases i <;> simp [src] <;> linarith
    obtain ⟨a1, a2, -⟩ := hx ⟨n, by omega⟩ i
    have e : x ⟨n, by omega⟩ i = u i n / src γ i := by rw [← hQ]; rfl
    rw [e] at a1 a2
    rw [le_div_iff₀ hs] at a1; rw [div_le_iff₀ hs] at a2
    constructor <;> linarith
  have hwin2 : ∀ n ≤ N, ∀ i, src γ i / 2 ≤ u i n ∧ u i n ≤ 2 * src γ i := by
    intro n hn i
    have hs : 0 < src γ i := by fin_cases i <;> simp [src] <;> linarith
    obtain ⟨a, b⟩ := hwin n hn i
    constructor <;> nlinarith
  refine ⟨fun n hn => ?_, fun n hn i => ?_, ?_, ?_⟩
  · -- (i)
    obtain ⟨bl, bu, bS1, bS2⟩ := B n hn
    refine ⟨?_, bS1, bS2, ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn1
      · simp
      · have hg := pow_gap n hn1
        have h3 : (0 : ℝ) < 3 ^ n := by positivity
        have : 3 ^ n * μτ 0 ≤ 3 ^ n * (3 * (ν / 4)) := mul_le_mul_of_nonneg_left b0u h3.le
        nlinarith
    · have hq : (0 : ℝ) < (1 / 4) ^ n := by positivity
      have : |μS n| < 5 * γ := by rw [abs_lt]; constructor <;> linarith
      nlinarith
  · -- (ii) window
    have hs : 0 < src γ i := by fin_cases i <;> simp [src] <;> linarith
    obtain ⟨a, b⟩ := hwin n hn i
    obtain ⟨c, d⟩ := hwin2 n hn i
    exact ⟨by nlinarith, a, b, c, d⟩
  · -- (ii) monotonicity
    have h0 : u 0 0 = 9 * γ ∧ u 1 0 = 6 * γ ∧ u 2 0 = γ := ⟨rfl, rfl, rfl⟩
    have hm : ∀ n < nstar γ, -(5 * γ) ≤ μτ n ∧ -(5 * γ) ≤ μS n := by
      intro n hn
      obtain ⟨bl, -, bS1, -⟩ := B n (by have : nstar γ = N := hN.symm; omega)
      have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
      constructor <;> nlinarith
    have hm1 : ∀ n < nstar γ, μS n ≤ 1 := fun n hn => by
      obtain ⟨-, -, -, bS2⟩ := B n (by have : nstar γ = N := hN.symm; omega); linarith
    have hreal : ∀ n < nstar γ, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
        StepRealization γ (fun i => u i n) (fun i => u i (n + 1)) (μτ n) (μS n) := by
      intro n hn hw
      obtain ⟨a, b⟩ := hm n hn
      exact hBlk n _ _ _ ⟨fun i => hw i, a, b⟩
    intro n hn i
    exact carrier_nonincreasing' γ g1 g2 u μτ μS h0 hm hm1 hreal n (by rw [← hN]; exact hn) i
  · -- (iii) the running window bound
    intro K hK0 hK Nw hNw0 hNw
    set c0 := (1 / 2) * Real.sqrt (42 * 44)
    set c1 := Real.sqrt (42 * 44 * 46 / 8)
    set c2 := (1 / 4) * Real.sqrt (42 * 44 * 46 * 48)
    have hU := QEG.N.Gravity.Mixing.U2_window (c := 1) (nN := 64 * (Nw + 1)) (g₀ := γ) (g := (7 / 9 - 1e-24) * γ)
      one_pos (by positivity) hγ0 (by nlinarith)
    set U := QEG.N.Gravity.Mixing.U2 1 (64 * (Nw + 1)) γ
    set U' := QEG.N.Gravity.Mixing.U2 1 (64 * (Nw + 1)) ((7 / 9 - 1e-24) * γ)
    have hU0 : 0 ≤ U := by simp only [U]; unfold QEG.N.Gravity.Mixing.U2; positivity
    have hsq : Real.sqrt U' ≤ Real.sqrt (Real.sqrt 2) * Real.sqrt U := by
      rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt hU
    have r2 : Real.sqrt 2 ≤ 1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have r4 : Real.sqrt (Real.sqrt 2) ≤ 1.4143 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩; nlinarith [Real.sqrt_nonneg 2]
    have hc0 : 0 ≤ c0 := by positivity
    have hc1 : 0 ≤ c1 := by positivity
    have hc2 : 0 ≤ c2 := by positivity
    have hbr : c2 / 4 + 3 * c0 * U' / 16 + c1 * Real.sqrt U' / Real.sqrt 8 ≤
        1.4143 * (c2 / 4 + 3 * c0 * U / 16 + c1 * Real.sqrt U / Real.sqrt 8) := by
      have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
      have k1 : 3 * c0 * U' / 16 ≤ 1.4143 * (3 * c0 * U / 16) := by
        have := mul_le_mul_of_nonneg_left (hU.trans (mul_le_mul_of_nonneg_right r2 hU0)) hc0; nlinarith
      have k2 : c1 * Real.sqrt U' / Real.sqrt 8 ≤ 1.4143 * (c1 * Real.sqrt U / Real.sqrt 8) := by
        rw [div_le_iff₀ h8, show 1.4143 * (c1 * Real.sqrt U / Real.sqrt 8) * Real.sqrt 8 = 1.4143 * c1 * Real.sqrt U by
          field_simp]
        have := mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_right r4 (Real.sqrt_nonneg U))) hc1
        nlinarith
      nlinarith
    have hBN : QEG.PaperVN.WindowMargin.BNcar K γ Nw =
        γ * K * (c2 / 4 + 3 * c0 * U / 16 + c1 * Real.sqrt U / Real.sqrt 8) := by
      unfold QEG.PaperVN.WindowMargin.BNcar QEG.N.Gravity.Mixing.BN; simp only [Nat.cast_ofNat]; ring
    have hBN' : QEG.N.Gravity.Mixing.BN K c0 c1 c2 1 (64 * (Nw + 1)) (γ * (1 + 1e-24)) ((7 / 9 - 1e-24) * γ) =
        γ * (1 + 1e-24) * K * (c2 / 4 + 3 * c0 * U' / 16 + c1 * Real.sqrt U' / Real.sqrt 8) := by
      unfold QEG.N.Gravity.Mixing.BN; simp only [Nat.cast_ofNat]; ring
    have hbr0 : 0 ≤ c2 / 4 + 3 * c0 * U / 16 + c1 * Real.sqrt U / Real.sqrt 8 := by positivity
    have hW := (QEG.PaperVN.WindowMargin.window_margin γ K g1 g2 hK0 hK).2.2.2 Nw hNw0 hNw
    constructor
    · rw [hBN', hBN]
      have hγK : 0 ≤ γ * K := mul_nonneg hγ0.le hK0
      calc γ * (1 + 1e-24) * K * (c2 / 4 + 3 * c0 * U' / 16 + c1 * Real.sqrt U' / Real.sqrt 8)
          ≤ γ * (1 + 1e-24) * K * (1.4143 * (c2 / 4 + 3 * c0 * U / 16 + c1 * Real.sqrt U / Real.sqrt 8)) := by
            gcongr
        _ ≤ 2 * (γ * K * (c2 / 4 + 3 * c0 * U / 16 + c1 * Real.sqrt U / Real.sqrt 8)) := by
            have := mul_nonneg hγK hbr0; nlinarith
    · linarith


open QEG.PaperVN.CoupledOrbit QEG.PaperVN.CoupledClosed QEG.PaperVN.PoleRunning in
/-- **Thm S1.43 (i)–(iii) on the coupled orbit** (the data of `pole_coupled`): a factor sequence `x` in the window,
block steps realized by the fast block on `StepDom`, the pole orbit `(μ_τ, μ_S)` of `x` with the trace end condition
and `μ_{S,N} = 0`, and the quartic flow driven by it with factors `x`. -/
theorem uniform_attraction {N : ℕ} (hN : N = nstar QEG.N.Principle.gammaQEG) {fa fb fc : ℕ → ℝ}
    (FW : FactorWin fa fb fc) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * (QEG.N.Principle.nuQEG / 4))) (hSN : μS N = 0)
    (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ)
    (hBlk : ∀ n, ∀ v a b, StepDom QEG.N.Principle.gammaQEG v a b →
      StepRealization QEG.N.Principle.gammaQEG v (Blk n v a b) a b)
    {x : Fac N} (hx : x ∈ Sset N) (hQ : Qm QEG.N.Principle.gammaQEG N Blk (μτ, μS) = x) :
    let γ := QEG.N.Principle.gammaQEG
    let u := fun (i : Fin 3) (n : ℕ) => uflow γ Blk (μτ, μS) n i
    (∀ n ≤ N, 3 ^ n * μτ 0 ≤ μτ n ∧ -(5 * γ) < μS n ∧ μS n ≤ 0 ∧ (1 / 4 : ℝ) ^ n * |μS n| < 5 * γ * (1 / 4) ^ n) ∧
      (∀ n ≤ N, ∀ i, 0 < u i n ∧ src γ i * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ src γ i * (1 + 1e-24) ∧
        src γ i / 2 ≤ u i n ∧ u i n ≤ 2 * src γ i) ∧
      (∀ n < N, ∀ i, u i (n + 1) ≤ u i n) ∧
      (∀ K, 0 ≤ K → K ≤ 9.0001 → ∀ Nw : ℝ, 0 ≤ Nw → Nw ≤ 9.0e88 →
        QEG.N.Gravity.Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
          ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 (64 * (Nw + 1)) (γ * (1 + 1e-24)) ((7 / 9 - 1e-24) * γ) ≤
            2 * QEG.PaperVN.WindowMargin.BNcar K γ Nw ∧
        2 * QEG.PaperVN.WindowMargin.BNcar K γ Nw < 1 / 2) := by
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨ν1, -⟩ : 2.1922e-52 ≤ QEG.N.Principle.nuQEG ∧ QEG.N.Principle.nuQEG ≤ 2.1923e-52 :=
    QEG.N.Gravity.CarrierInputs.nu_range
  exact uniform_attraction_gen g1 g2 (by linarith) hN FW F hτN hSN Blk hBlk hx hQ

end QEG.PaperVN.UniformAttraction
