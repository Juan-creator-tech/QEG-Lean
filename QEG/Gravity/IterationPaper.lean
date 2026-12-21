module

public import QEG.Gravity.CoeffLemma
public import QEG.Gravity.UniformIteration

/-!
# The uniform iteration of the block map (Theorem *Uniform iteration*)

The statement of the theorem in the form of the paper, with the one-step relations of the block
map in terms of the coefficient-level mixing `β_n`, the constant `C_g`, the small-cell condition
`10 B₀ < 1`, `8 C_g β₀² < μ₀` and the scale window `(N+1)(δ+χ) ≤ 1/2`, `(1+δ+χ)^{N+1} ≤ ϑ ≤ 11/10`.

* `BN_window_theta`: the mixing bound under the envelopes, `B_n ≤ √2 ϑ B₀`.
* `uniform_iteration`: for every step `n ≤ N + 1`, (i) `λ_{i,0}/2 ≤ λ_{i,n} ≤ ϑ λ_{i,0}`;
  (ii) `B_n ≤ √2 ϑ B₀ ≤ 2 B₀ < 1/5` and `β_n ≤ ϑ β₀`; (iii) `μ_n ≥ 3ⁿ μ₀`;
  (iv) `‖r_n‖ ≤ 4^{-n} ‖r₀‖ + (16/3) C_g β₀²`.
-/

@[expose] public section

namespace QEG.Gravity.IterationPaper

open Real QEG.Gravity

/-- The mixing bound is linear in the upper envelope; with the window on both envelopes,
`B(κ⁺, κ⁻) ≤ √2 ϑ B(γ, γ)`. -/
theorem BN_window_theta {K Y2 Y3 Y4 c nN γ κp κm ϑ : ℝ} (hK : 0 ≤ K) (hY2 : 0 ≤ Y2)
    (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4) (hc : 0 < c) (hn : 0 ≤ nN) (hγ : 0 < γ) (hκp0 : 0 ≤ κp)
    (hκp : κp ≤ ϑ * γ) (hκm : γ / 2 ≤ κm) :
    Mixing.BN K Y2 Y3 Y4 c nN κp κm ≤ Real.sqrt 2 * ϑ * Mixing.BN K Y2 Y3 Y4 c nN γ γ := by
  have hw := Mixing.BN_window hK hY2 hY3 hY4 hc hn hγ hγ.le (le_refl γ) hκm
  have hX : 0 ≤ K * (Y4 / ((4 : ℕ) : ℝ) + ((3 : ℕ) : ℝ) * Y2 * Mixing.U2 c nN κm / ((16 : ℕ) : ℝ) +
      Y3 * Real.sqrt (Mixing.U2 c nN κm) / Real.sqrt ((8 : ℕ) : ℝ)) := by
    unfold Mixing.U2; positivity
  have h1 : Mixing.BN K Y2 Y3 Y4 c nN κp κm ≤ ϑ * Mixing.BN K Y2 Y3 Y4 c nN γ κm := by
    unfold Mixing.BN
    have := mul_le_mul_of_nonneg_right hκp hX
    calc κp * K * _ = κp * (K * _) := by ring
      _ ≤ ϑ * γ * (K * _) := this
      _ = ϑ * (γ * K * _) := by ring
  have hϑ : 0 ≤ ϑ := by
    by_contra h
    push Not at h
    nlinarith
  calc Mixing.BN K Y2 Y3 Y4 c nN κp κm ≤ ϑ * Mixing.BN K Y2 Y3 Y4 c nN γ κm := h1
    _ ≤ ϑ * (Real.sqrt 2 * Mixing.BN K Y2 Y3 Y4 c nN γ γ) := mul_le_mul_of_nonneg_left hw hϑ
    _ = Real.sqrt 2 * ϑ * Mixing.BN K Y2 Y3 Y4 c nN γ γ := by ring

/-- The quartics under the conditional two-sided one-step relation stay in the window: for
`n ≤ N + 1`, `λ₀ (1 - n e) ≤ λ_n ≤ (1 + e)ⁿ λ₀`. -/
theorem quartic_window_cond (lam : Fin 3 → ℕ → ℝ) (e ϑ : ℝ) (N : ℕ) (he : 0 ≤ e)
    (h0 : ∀ i, 0 < lam i 0)
    (hstep : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0) →
      ∀ i, lam i n * (1 - e) ≤ lam i (n + 1) ∧ lam i (n + 1) ≤ lam i n * (1 + e))
    (hN : ((N + 1 : ℕ) : ℝ) * e ≤ 1 / 2) (hϑ : (1 + e) ^ (N + 1) ≤ ϑ) (hϑ2 : ϑ ≤ 11 / 10) :
    ∀ n ≤ N + 1, ∀ i, lam i 0 * (1 - n * e) ≤ lam i n ∧ lam i n ≤ (1 + e) ^ n * lam i 0 := by
  intro n
  induction n with
  | zero => intro _ i; simp
  | succ n ih =>
    intro hn i
    have ihn := ih (by omega)
    have hne : (n : ℝ) * e ≤ 1 / 2 := by
      have : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ N + 1)
      nlinarith
    have hpow : (1 + e) ^ n ≤ ϑ :=
      le_trans (pow_le_pow_right₀ (by linarith) (by omega : n ≤ N + 1)) hϑ
    have hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0 := by
      intro i
      obtain ⟨a, b⟩ := ihn i
      have h0i := h0 i
      constructor
      · nlinarith
      · nlinarith
    obtain ⟨lo, hi⟩ := hstep n hwin i
    obtain ⟨a, b⟩ := ihn i
    have he1 : (n : ℝ) * e + e ≤ 1 / 2 := by
      have h1 : ((n + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      have h2 := mul_le_mul_of_nonneg_right h1 he
      have hN' := hN
      push_cast at h2 hN'
      linarith
    have h0i := h0 i
    constructor
    · push_cast
      have hl : 0 ≤ 1 - e := by nlinarith
      have hlam : 0 ≤ lam i n := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right a hl, mul_nonneg (mul_nonneg h0i.le (Nat.cast_nonneg n)) (mul_nonneg he he)]
    · rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right b (by linarith : (0 : ℝ) ≤ 1 + e)]

/-- **The scale window from the one-step relation of the quartics**: for every step `n ≤ N + 1`,
`λ_{i,0}/2 ≤ λ_{i,n} ≤ ϑ λ_{i,0}`. -/
theorem window_of_step (lam : Fin 3 → ℕ → ℝ) (δ χ ϑ : ℝ) (N : ℕ) (hδχ : 0 ≤ δ + χ)
    (h0 : ∀ i, 0 < lam i 0)
    (hqstep : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0) →
      ∀ i, lam i n * (1 - (δ + χ)) ≤ lam i (n + 1) ∧ lam i (n + 1) ≤ lam i n * (1 + (δ + χ)))
    (hN : ((N + 1 : ℕ) : ℝ) * (δ + χ) ≤ 1 / 2) (hϑ : (1 + (δ + χ)) ^ (N + 1) ≤ ϑ)
    (hϑ2 : ϑ ≤ 11 / 10) :
    ∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0 := by
  have hw := quartic_window_cond lam (δ + χ) ϑ N hδχ h0 hqstep hN hϑ hϑ2
  intro n hn i
  obtain ⟨a, b⟩ := hw n hn i
  have hne : (n : ℝ) * (δ + χ) ≤ 1 / 2 := by
    have : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    nlinarith
  have hpow : (1 + (δ + χ)) ^ n ≤ ϑ :=
    le_trans (pow_le_pow_right₀ (by linarith) hn) hϑ
  have h0i := h0 i
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Uniform iteration** (Theorem *Uniform iteration*). Let the block map obey the one-step
relations
`μ_{n+1} = 4 (μ_n + t_n + s_n)`, `t_n ≥ 0`, `|s_n| ≤ 2 C_g β_n²`;
`λ_{i,n} (1 - δ - χ) ≤ λ_{i,n+1} ≤ λ_{i,n} (1 + δ + χ)` while every quartic is within
`[λ_{i,0}/2, ϑ λ_{i,0}]` (a weaker requirement than the factor two of the paper, since `ϑ ≤ 11/10`); `r_{n+1} = J r_n + g_n`, `‖J‖ ≤ 1/4`, `‖g_n‖ ≤ C_g β_n²`; with the
envelopes `κ_n^± = γ₄ · max/min_i λ_{i,n}/λ_{i,0}`, the mixing bound `B_n = B(κ_n⁺, κ_n⁻)` and the
coefficient-level mixing `β_n = 𝒦_q κ_n⁺ Y₃/√8`. Under the small-cell condition
`10 B₀ < 1`, `8 C_g β₀² < μ₀` and the window `(N+1)(δ+χ) ≤ 1/2`, `(1+δ+χ)^{N+1} ≤ ϑ ≤ 11/10`, for
every `n ≤ N + 1`: (i) `λ_{i,0}/2 ≤ λ_{i,n} ≤ ϑ λ_{i,0}`; (ii) `B_n ≤ √2 ϑ B₀ ≤ 2 B₀ < 1/5` and
`β_n ≤ ϑ β₀`; (iii) `μ_n ≥ 3ⁿ μ₀`; (iv) `‖r_n‖ ≤ 4^{-n} ‖r₀‖ + (16/3) C_g β₀²`. -/
theorem uniform_iteration
    -- quartics and the window
    (lam : Fin 3 → ℕ → ℝ) (δ χ ϑ : ℝ) (N : ℕ) (hδχ : 0 ≤ δ + χ) (h0 : ∀ i, 0 < lam i 0)
    (hqstep : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0) →
      ∀ i, lam i n * (1 - (δ + χ)) ≤ lam i (n + 1) ∧ lam i (n + 1) ≤ lam i n * (1 + (δ + χ)))
    (hN : ((N + 1 : ℕ) : ℝ) * (δ + χ) ≤ 1 / 2) (hϑ : (1 + (δ + χ)) ^ (N + 1) ≤ ϑ)
    (hϑ2 : ϑ ≤ 11 / 10)
    -- envelopes, mixing bound and coefficient-level mixing
    (γ Kq Y2 Y3 Y4 c nN : ℝ) (hγ : 0 < γ) (hKq : 0 ≤ Kq) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3)
    (hY4 : 0 ≤ Y4) (hc : 0 < c) (hnN : 0 ≤ nN) (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = γ * max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = γ * min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = Kq * κp n * (Y3 / Real.sqrt 8))
    -- trace mass
    (μ t s : ℕ → ℝ) (Cg : ℝ) (hCg : 0 ≤ Cg) (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n))
    (ht : ∀ n ≤ N, 0 ≤ t n) (hs : ∀ n ≤ N, |s n| ≤ 2 * Cg * β n ^ 2)
    -- irrelevant couplings
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hJ : ‖J‖ ≤ 1 / 4)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hg : ∀ n ≤ N, ‖g n‖ ≤ Cg * β n ^ 2)
    -- small-cell condition
    (h10 : 10 * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ < 1) (hsmall : 8 * Cg * β 0 ^ 2 < μ 0) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN Kq Y2 Y3 Y4 c nN (κp n) (κm n) ≤
        Real.sqrt 2 * ϑ * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ ∧
      Real.sqrt 2 * ϑ * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ ≤ 2 * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ ∧
      2 * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ < 1 / 5 ∧ β n ≤ ϑ * β 0) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 16 / 3 * Cg * β 0 ^ 2) := by
  have hw := quartic_window_cond lam (δ + χ) ϑ N hδχ h0 hqstep hN hϑ hϑ2
  -- (i)
  have hi : ∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ ϑ * lam i 0 := by
    intro n hn i
    obtain ⟨a, b⟩ := hw n hn i
    have hne : (n : ℝ) * (δ + χ) ≤ 1 / 2 := by
      have : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      nlinarith
    have hpow : (1 + (δ + χ)) ^ n ≤ ϑ :=
      le_trans (pow_le_pow_right₀ (by linarith) hn) hϑ
    have h0i := h0 i
    exact ⟨by nlinarith, by nlinarith⟩
  -- ratios and envelopes
  have hrat : ∀ n ≤ N + 1, ∀ i, 1 / 2 ≤ lam i n / lam i 0 ∧ lam i n / lam i 0 ≤ ϑ := by
    intro n hn i
    obtain ⟨a, b⟩ := hi n hn i
    have h0i := h0 i
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ h0i]; linarith
    · rw [div_le_iff₀ h0i]; linarith
  have hκp_le : ∀ n ≤ N + 1, κp n ≤ ϑ * γ := by
    intro n hn
    rw [hκp n, mul_comm ϑ γ]
    apply mul_le_mul_of_nonneg_left _ hγ.le
    exact max_le (max_le (hrat n hn 0).2 (hrat n hn 1).2) (hrat n hn 2).2
  have hκp_nn : ∀ n ≤ N + 1, 0 ≤ κp n := by
    intro n hn
    rw [hκp n]
    apply mul_nonneg hγ.le
    exact le_trans (by linarith [(hrat n hn 0).1]) (le_max_left _ _ |>.trans (le_max_left _ _))
  have hκm_ge : ∀ n ≤ N + 1, γ / 2 ≤ κm n := by
    intro n hn
    rw [hκm n]
    have : 1 / 2 ≤ min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0) :=
      le_min (le_min (hrat n hn 0).1 (hrat n hn 1).1) (hrat n hn 2).1
    nlinarith
  have hκp0 : κp 0 = γ := by
    rw [hκp 0]
    simp [div_self (h0 0).ne', div_self (h0 1).ne', div_self (h0 2).ne']
  have hϑ0 : 1 ≤ ϑ := le_trans (one_le_pow₀ (by linarith)) hϑ
  have hβ_le : ∀ n ≤ N + 1, β n ≤ ϑ * β 0 := by
    intro n hn
    rw [hβ n, hβ 0, hκp0]
    exact CoeffSource.beta_window Kq (Y3 / Real.sqrt 8) γ (κp n) ϑ hKq (by positivity)
      (hκp_le n hn)
  have hβ0nn : 0 ≤ β 0 := by rw [hβ 0, hκp0]; positivity
  have hβnn : ∀ n ≤ N + 1, 0 ≤ β n := by
    intro n hn; rw [hβ n]; have := hκp_nn n hn; positivity
  -- (ii)
  have hB0 : 0 ≤ Mixing.BN Kq Y2 Y3 Y4 c nN γ γ := by unfold Mixing.BN Mixing.U2; positivity
  have hs2 : Real.sqrt 2 * ϑ ≤ 2 := by
    have : Real.sqrt 2 ≤ 1.4143 := by
      rw [show (1.4143 : ℝ) = Real.sqrt (1.4143 ^ 2) by rw [Real.sqrt_sq]; norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hii : ∀ n ≤ N + 1, Mixing.BN Kq Y2 Y3 Y4 c nN (κp n) (κm n) ≤
        Real.sqrt 2 * ϑ * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ ∧
      Real.sqrt 2 * ϑ * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ ≤ 2 * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ ∧
      2 * Mixing.BN Kq Y2 Y3 Y4 c nN γ γ < 1 / 5 ∧ β n ≤ ϑ * β 0 := by
    intro n hn
    exact ⟨BN_window_theta hKq hY2 hY3 hY4 hc hnN hγ (hκp_nn n hn) (hκp_le n hn) (hκm_ge n hn),
      mul_le_mul_of_nonneg_right hs2 hB0, by linarith, hβ_le n hn⟩
  -- (iii)
  have hsq : ∀ n ≤ N + 1, β n ^ 2 ≤ ϑ ^ 2 * β 0 ^ 2 := by
    intro n hn
    have := pow_le_pow_left₀ (hβnn n hn) (hβ_le n hn) 2
    rwa [mul_pow] at this
  have hiii : ∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ihn := ih (by omega)
      have hμ0 : 0 < μ 0 := lt_of_le_of_lt (by positivity) hsmall
      have hsn : |s n| ≤ μ n / 4 := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          have := hs 0 (Nat.zero_le _)
          simp at ihn
          nlinarith
        · have h3 : (3 : ℝ) ≤ 3 ^ n := by
            calc (3 : ℝ) = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) h
          have := hs n (by omega)
          have hq := hsq n (by omega)
          have hϑsq : ϑ ^ 2 ≤ 121 / 100 := by nlinarith
          have hb : 2 * Cg * β n ^ 2 ≤ 2 * Cg * (121 / 100 * β 0 ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            nlinarith [sq_nonneg (β 0)]
          nlinarith
      have := hflow n
      have := ht n (by omega)
      rw [pow_succ]
      nlinarith [neg_abs_le (s n)]
  -- (iv)
  have hiv : ∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 16 / 3 * Cg * β 0 ^ 2 := by
    let r' : ℕ → ℝ := fun n => if n ≤ N + 1 then ‖r n‖ else 0
    let β' : ℕ → ℝ := fun n => if n ≤ N + 1 then β n else 0
    have hβ'nn : ∀ n, 0 ≤ β' n := by
      intro n; simp only [β']; split_ifs with h
      · exact hβnn n h
      · exact le_refl 0
    have hβ'le : ∀ n, β' n ≤ 2 * β 0 := by
      intro n; simp only [β']; split_ifs with h
      · nlinarith [hβ_le n h]
      · linarith
    have hstep' : ∀ n, r' (n + 1) ≤ r' n / 4 + Cg * β' n ^ 2 := by
      intro n
      simp only [r', β']
      by_cases h1 : n + 1 ≤ N + 1
      · have h2 : n ≤ N + 1 := by omega
        rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, hr n]
        calc ‖J (r n) + g n‖ ≤ ‖J (r n)‖ + ‖g n‖ := norm_add_le _ _
          _ ≤ ‖J‖ * ‖r n‖ + Cg * β n ^ 2 := add_le_add (J.le_opNorm _) (hg n (by omega))
          _ ≤ 1 / 4 * ‖r n‖ + Cg * β n ^ 2 := by
              gcongr
          _ = ‖r n‖ / 4 + Cg * β n ^ 2 := by ring
      · rw [ite_eq_right h1]
        split_ifs <;> positivity
    have := irrelevant_floor_beta r' β' Cg (β 0) hCg hβ'nn hβ'le hstep'
    intro n hn
    have e1 : r' n = ‖r n‖ := ite_eq_left hn
    have e0 : r' 0 = ‖r 0‖ := ite_eq_left (by omega)
    rw [← e1, ← e0]
    exact this n
  exact ⟨hi, hii, hiii, hiv⟩

/-- **Determination of the higher-derivative couplings** (Theorem *Determination*). For
`r_{n+1} = J r_n + g_n` and `r'_{n+1} = J r'_n + g'_n` with `‖J‖ ≤ 1/4`, `‖g_n‖ ≤ γ_n`,
`‖g'_n‖ ≤ γ'_n`:
`‖r_n - r'_n‖ ≤ 4^{-n} ‖r₀ - r'₀‖ + ∑_{j<n} 4^{-(n-1-j)} (γ_j + γ'_j)`, and if
`γ_j + γ'_j ≤ M` for every `j`, the sum is at most `(4/3) M`. -/
theorem determination {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)
    (hJ : ‖J‖ ≤ 1 / 4) (r r' g g' : ℕ → V) (γ γ' : ℕ → ℝ) (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (hg : ∀ n, ‖g n‖ ≤ γ n) (hg' : ∀ n, ‖g' n‖ ≤ γ' n)
    (n : ℕ) :
    ‖r n - r' n‖ ≤ ‖r 0 - r' 0‖ / 4 ^ n +
      ∑ j ∈ Finset.range n, (γ j + γ' j) / 4 ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ‖r (n + 1) - r' (n + 1)‖ ≤ ‖r n - r' n‖ / 4 + (γ n + γ' n) := by
      rw [hr, hr']
      have e : J (r n) + g n - (J (r' n) + g' n) = J (r n - r' n) + (g n - g' n) := by
        rw [map_sub]; abel
      rw [e]
      calc ‖J (r n - r' n) + (g n - g' n)‖ ≤ ‖J (r n - r' n)‖ + ‖g n - g' n‖ := norm_add_le _ _
        _ ≤ ‖J‖ * ‖r n - r' n‖ + (‖g n‖ + ‖g' n‖) := add_le_add (J.le_opNorm _) (norm_sub_le _ _)
        _ ≤ 1 / 4 * ‖r n - r' n‖ + (γ n + γ' n) := by
            gcongr
            · exact hg n
            · exact hg' n
        _ = ‖r n - r' n‖ / 4 + (γ n + γ' n) := by ring
    refine hstep.trans ?_
    rw [Finset.sum_range_succ]
    have e1 : ∀ j ∈ Finset.range n, (γ j + γ' j) / 4 ^ (n + 1 - 1 - j) =
        ((γ j + γ' j) / 4 ^ (n - 1 - j)) / 4 := by
      intro j hj
      have hj' : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega, pow_succ]; field_simp
    rw [Finset.sum_congr rfl e1, show n + 1 - 1 - n = 0 by omega, pow_zero, div_one, pow_succ]
    have : ‖r n - r' n‖ / 4 ≤ (‖r 0 - r' 0‖ / 4 ^ n +
        ∑ j ∈ Finset.range n, (γ j + γ' j) / 4 ^ (n - 1 - j)) / 4 := by gcongr
    rw [← Finset.sum_div]
    calc ‖r n - r' n‖ / 4 + (γ n + γ' n) ≤ (‖r 0 - r' 0‖ / 4 ^ n +
          ∑ j ∈ Finset.range n, (γ j + γ' j) / 4 ^ (n - 1 - j)) / 4 + (γ n + γ' n) := by linarith
      _ = _ := by field_simp; ring

/-- The second form of the determination bound, with `γ_j + γ'_j ≤ M`. -/
theorem determination_sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (J : V →L[ℝ] V)
    (hJ : ‖J‖ ≤ 1 / 4) (r r' g g' : ℕ → V) (γ γ' : ℕ → ℝ) (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (hg : ∀ n, ‖g n‖ ≤ γ n) (hg' : ∀ n, ‖g' n‖ ≤ γ' n)
    (M : ℝ) (hM : ∀ j, γ j + γ' j ≤ M) (n : ℕ) :
    ‖r n - r' n‖ ≤ ‖r 0 - r' 0‖ / 4 ^ n + 4 / 3 * M := by
  refine (determination J hJ r r' g g' γ γ' hr hr' hg hg' n).trans ?_
  have hM0 : 0 ≤ M := le_trans (add_nonneg ((norm_nonneg _).trans (hg 0))
    ((norm_nonneg _).trans (hg' 0))) (hM 0)
  have : ∑ j ∈ Finset.range n, (γ j + γ' j) / 4 ^ (n - 1 - j) ≤
      ∑ j ∈ Finset.range n, M * ((1 : ℝ) / 4 ^ (n - 1 - j)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_one_div]; gcongr; exact hM j
  rw [← Finset.mul_sum] at this
  have hg4 := geom_quarter_le n
  nlinarith

/-- **The canonical trajectory** (Theorem *Canonical trajectory*). (i) The trajectory with
`r*₀ = 0` obeys `‖r*_n‖ ≤ (4/3) sup γ*`; (ii) every presentation obeys
`‖r_n - r*_n‖ ≤ 4^{-n} ‖r₀‖ + (4/3) sup (γ + γ*)`. -/
theorem canonical_trajectory {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (J : V →L[ℝ] V) (hJ : ‖J‖ ≤ 1 / 4) (r rs g gs : ℕ → V) (γ γs : ℕ → ℝ)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hrs : ∀ n, rs (n + 1) = J (rs n) + gs n)
    (hrs0 : rs 0 = 0) (hg : ∀ n, ‖g n‖ ≤ γ n) (hgs : ∀ n, ‖gs n‖ ≤ γs n) (Ms M : ℝ)
    (hMs : ∀ j, γs j ≤ Ms) (hM : ∀ j, γ j + γs j ≤ M) (n : ℕ) :
    ‖rs n‖ ≤ 4 / 3 * Ms ∧ ‖r n - rs n‖ ≤ ‖r 0‖ / 4 ^ n + 4 / 3 * M := by
  constructor
  · have := determination_sup J hJ rs (fun _ => 0) gs (fun _ => 0) γs (fun _ => 0) hrs
      (fun n => by simp) hgs (fun n => by simp) Ms (fun j => by simpa using hMs j) n
    simpa [hrs0] using this
  · have := determination_sup J hJ r rs g gs γ γs hr hrs hg hgs M hM n
    simpa [hrs0] using this

end QEG.Gravity.IterationPaper
