module

public import Mathlib
public import QEG.PaperVN.QuarticWindowN

/-!
# The marginal quartics are nonincreasing toward the infrared (Paper V, Thm 14.17 (iv); Supp. Thm S1.43)

The second-order Feshbach correction lowers every quartic by at least a positive multiple of its square: from the
explicit betas, `−δu_tt ≥ 18 J_tt u_tt²`, `−δu_ts ≥ 4 J_ts u_ts²`, `−δu_ss ≥ 26 J_ss u_ss²`, and on masses in
`[−ε, 1]` every shell factor is at least `7/4096` (`shell_ge`: every frequency is at most `2`). Hence if the
higher-order remainder is at most `η u_i` with `η ≤ 4·(7/4096)·(m/2)`, `m` the smallest initial quartic, every step
inside the window lowers every quartic: `quartic_nonincreasing`.
-/

@[expose] public section

open Finset

namespace QEG.PaperVN.QuarticMonotone

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta

theorem freq_le_two {μ : ℝ} (hμ : μ ≤ 1) (σ : Fin 3 → Bool) : freq μ σ ≤ 2 := by
  unfold freq
  have hw : (wt σ : ℝ) ≤ 3 := by
    have : wt σ ≤ 3 := by
      unfold wt; exact (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

theorem term_ge {ε μa μb : ℝ} (hε1 : ε < 1) (ha : -ε ≤ μa) (hb : -ε ≤ μb) (ha1 : μa ≤ 1) (hb1 : μb ≤ 1)
    {σ : Fin 3 → Bool} (h : σ ≠ fun _ => false) : 1 / 16 ≤ term μa μb σ := by
  have fa0 := (Real.sqrt_pos.2 (by linarith : (0:ℝ) < 1 - ε)).trans_le (QEG.PaperVN.QuarticWindow.freq_ge_neg hε1 ha h)
  have fb0 := (Real.sqrt_pos.2 (by linarith : (0:ℝ) < 1 - ε)).trans_le (QEG.PaperVN.QuarticWindow.freq_ge_neg hε1 hb h)
  have fa := freq_le_two ha1 σ
  have fb := freq_le_two hb1 σ
  unfold term
  apply one_div_le_one_div_of_le (by positivity)
  have h1 : freq μa σ * freq μb σ ≤ 4 := by nlinarith
  nlinarith [mul_pos fa0 fb0]

/-- **Lower bound of the shell factor** on masses in `[−ε, 1]`. -/
theorem shell_ge {ε μa μb : ℝ} (hε1 : ε < 1) (ha : -ε ≤ μa) (hb : -ε ≤ μb) (ha1 : μa ≤ 1) (hb1 : μb ≤ 1) :
    7 / 4096 ≤ shell μa μb := by
  unfold shell
  push_cast
  have hs : ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false), (1 / 16 : ℝ)
      ≤ ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false), term μa μb σ :=
    sum_le_sum fun σ hσ => term_ge hε1 ha hb ha1 hb1 (mem_filter.1 hσ).2
  rw [sum_const, card_nonzero, nsmul_eq_mul] at hs
  push_cast at hs
  linarith

/-- **Second-order descent**: each beta lowers its quartic by at least `4 J_min u_i²`. -/
theorem beta_descent (utt uts uss jtt jts jss j : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts) (h3 : 0 ≤ uss)
    (k1 : j ≤ jtt) (k2 : j ≤ jts) (k3 : j ≤ jss) (hj : 0 ≤ j) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 / 6 ≤ -4 * j * utt ^ 2 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 ≤ -4 * j * uts ^ 2 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 / 6 ≤ -4 * j * uss ^ 2 := by
  rw [beta_trace, beta_mixed, beta_shear]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg utt), mul_nonneg (hj.trans k3) (sq_nonneg uts)]
  · nlinarith [mul_le_mul_of_nonneg_right k2 (sq_nonneg uts), mul_nonneg (mul_nonneg (hj.trans k1) h1) h2,
      mul_nonneg (mul_nonneg (hj.trans k3) h3) h2]
  · nlinarith [mul_le_mul_of_nonneg_right k3 (sq_nonneg uss), mul_nonneg (hj.trans k1) (sq_nonneg uts)]

/-- **The quartics are nonincreasing toward the infrared** inside the window: with masses in `[−ε, 1]`, quartics in
`[u_i(0)/2, 2u_i(0)]` and the higher-order remainder `|ρ_i| ≤ η u_i` with `η ≤ (7/1024)·(m/2)`, every step lowers
every quartic. -/
theorem quartic_nonincreasing (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ) (η ε : ℝ) (n : ℕ) (hε1 : ε < 1)
    (hu0 : ∀ i, 0 < u i 0) (hm : -ε ≤ μτ n ∧ -ε ≤ μS n ∧ μτ n ≤ 1 ∧ μS n ≤ 1)
    (hw : ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0)
    (hρ : ∀ i, |ρ i n| ≤ η * u i n)
    (hη : η ≤ 7 / 1024 * (min (min (u 0 0) (u 1 0)) (u 2 0) / 2))
    (hstep :
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n) :
    ∀ i, u i (n + 1) ≤ u i n := by
  obtain ⟨a0, b0, a1, b1⟩ := hm
  set m := min (min (u 0 0) (u 1 0)) (u 2 0)
  have hmle : ∀ j, m ≤ u j 0 := fun j => by
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hpos : ∀ j, 0 < u j n := fun j => by linarith [(hw j).1, hu0 j]
  have hlow : ∀ j, m / 2 ≤ u j n := fun j => by linarith [(hw j).1, hmle j]
  have g1 := shell_ge hε1 a0 a0 a1 a1
  have g2 := shell_ge hε1 a0 b0 a1 b1
  have g3 := shell_ge hε1 b0 b0 b1 b1
  have hd := beta_descent (u 0 n) (u 1 n) (u 2 n) _ _ _ (7 / 4096) (hpos 0).le (hpos 1).le (hpos 2).le
    g1 g2 g3 (by norm_num)
  obtain ⟨s0, s1, s2⟩ := hstep
  have key : ∀ j, η * u j n ≤ 4 * (7 / 4096) * u j n ^ 2 := fun j => by
    have := mul_le_mul_of_nonneg_right (hη.trans (by nlinarith [hlow j] : 7 / 1024 * (m / 2) ≤ 7 / 1024 * u j n))
      (hpos j).le
    nlinarith
  intro i
  have hρi := hρ i
  rw [abs_le] at hρi
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hρi ⊢
    rw [s0]; unfold shellJ at *; nlinarith [hd.1, key 0]
  · simp only [Fin.mk_one, Fin.isValue] at hρi ⊢
    rw [s1]; unfold shellJ at *; nlinarith [hd.2.1, key 1]
  · simp only [Fin.reduceFinMk, Fin.isValue] at hρi ⊢
    rw [s2]; unfold shellJ at *; nlinarith [hd.2.2, key 2]

end QEG.PaperVN.QuarticMonotone
