module

public import Mathlib
public import QEG.N.Gravity.QuarticBeta
public import QEG.N.Gravity.ShellFactors
public import QEG.PaperVN.RGClosure

/-!
# Paper V: the quartic window through the scale range, with masses slightly below zero

Supp. Thm S1.43 (ii) on `n ≤ n_*`. On the pole orbit the shear mass lies in `(−5γ₄, 0]`, so the
massless shell majorant `7/512` (stated for masses `≥ 0`) is replaced by `7/(512 √(1−ε)³)` for
masses `≥ −ε`; the per-step drift of `quartic_step_derived` then holds with that constant, and the
accumulated drift over `n` steps stays inside the window while `n (δ + η) ≤ 1/2`.
-/

@[expose] public section

open Finset

namespace QEG.PaperVN.QuarticWindow

open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta

theorem freq_ge_neg {ε m : ℝ} (hε1 : ε < 1) (hm : -ε ≤ m) {σ : Fin 3 → Bool}
    (h : σ ≠ fun _ => false) : Real.sqrt (1 - ε) ≤ freq m σ := by
  unfold freq
  apply Real.sqrt_le_sqrt
  have : (1 : ℝ) ≤ wt σ := by exact_mod_cast wt_pos h
  linarith

theorem term_le_neg {ε μa μb : ℝ} (hε1 : ε < 1) (ha : -ε ≤ μa) (hb : -ε ≤ μb)
    {σ : Fin 3 → Bool} (h : σ ≠ fun _ => false) :
    term μa μb σ ≤ 1 / (2 * Real.sqrt (1 - ε) ^ 3) := by
  have s0 : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.2 (by linarith)
  have fa := freq_ge_neg hε1 ha h
  have fb := freq_ge_neg hε1 hb h
  unfold term
  apply one_div_le_one_div_of_le (by have := s0; positivity)
  have h1 : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) ≤ freq μa σ * freq μb σ :=
    mul_le_mul fa fb s0.le (s0.le.trans fa)
  have h2 : 2 * Real.sqrt (1 - ε) ≤ freq μa σ + freq μb σ := by linarith
  calc 2 * Real.sqrt (1 - ε) ^ 3
      = (Real.sqrt (1 - ε) * Real.sqrt (1 - ε)) * (2 * Real.sqrt (1 - ε)) := by ring
    _ ≤ (freq μa σ * freq μb σ) * (freq μa σ + freq μb σ) :=
        mul_le_mul h1 h2 (by positivity) (by nlinarith [s0.le.trans fa, s0.le.trans fb])

/-- **The shell majorant for masses `≥ −ε`.** -/
theorem shell_le_neg {ε μa μb : ℝ} (hε1 : ε < 1) (ha : -ε ≤ μa) (hb : -ε ≤ μb) :
    shell μa μb ≤ 7 / (512 * Real.sqrt (1 - ε) ^ 3) := by
  unfold shell
  push_cast
  have hs : ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false), term μa μb σ
      ≤ ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false),
          1 / (2 * Real.sqrt (1 - ε) ^ 3) :=
    sum_le_sum fun σ hσ => term_le_neg hε1 ha hb (mem_filter.1 hσ).2
  rw [sum_const, card_nonzero, nsmul_eq_mul] at hs
  have s0 : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.2 (by linarith)
  calc 1 / 256 * _ ≤ 1 / 256 * ((7 : ℕ) * (1 / (2 * Real.sqrt (1 - ε) ^ 3))) := by
        gcongr
    _ = 7 / (512 * Real.sqrt (1 - ε) ^ 3) := by field_simp; ring

/-- With `ε ≤ 10⁻⁹⁰` the constant is below `7/512 · (1 + 10⁻⁸⁹)`. -/
theorem shell_const_le {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1e-90) :
    7 / (512 * Real.sqrt (1 - ε) ^ 3) ≤ 7 / 512 * (1 + 1e-89) := by
  have hs : 1 - ε ≤ Real.sqrt (1 - ε) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]; nlinarith
  have hs0 : 0 < 1 - ε := by linarith
  have h3 : (1 - ε) ^ 3 ≤ Real.sqrt (1 - ε) ^ 3 := pow_le_pow_left₀ hs0.le hs 3
  rw [div_le_iff₀ (by positivity)]
  have : 1 ≤ (1 + 1e-89) * (1 - ε) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 - 1e-90) (show 1 - 1e-90 ≤ 1 - ε by linarith) 3]
  nlinarith

/-- **The quartic drift per step with masses `≥ −ε`** (`quartic_step_derived` with the majorant
`J = 7/(512 √(1−ε)³)`). -/
theorem quartic_step_neg (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ) (η ε : ℝ) (N : ℕ) (hε1 : ε < 1)
    (hu0 : ∀ i, 0 < u i 0) (hm : ∀ n < N, -ε ≤ μτ n ∧ -ε ≤ μS n)
    (hρ : ∀ n < N, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) → ∀ i, |ρ i n| ≤ η * u i n)
    (hstep : ∀ n < N,
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n) :
    let M := max (max (u 0 0) (u 1 0)) (u 2 0)
    let m := min (min (u 0 0) (u 1 0)) (u 2 0)
    let δ := 27 * (4 * M / m) * (2 * M) * (7 / (512 * Real.sqrt (1 - ε) ^ 3))
    ∀ n < N, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η) := by
  intro M m δ n hn hw i
  have hm0 : 0 < m := lt_min (lt_min (hu0 0) (hu0 1)) (hu0 2)
  have hmle : ∀ j, m ≤ u j 0 := fun j => by
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hMge : ∀ j, u j 0 ≤ M := fun j => by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hpos : ∀ j, 0 < u j n := fun j => by linarith [(hw j).1, hu0 j]
  have hU : ∀ j, u j n ≤ 2 * M := fun j => by linarith [(hw j).2, hMge j]
  have hR : ∀ j, 2 * M ≤ (4 * M / m) * u j n := fun j => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    have h1 := (hw j).1; have h2 := hmle j
    have hM0 : 0 ≤ M := le_trans (hu0 0).le (hMge 0)
    nlinarith
  have hR1 : 1 ≤ 4 * M / m := by
    rw [le_div_iff₀ hm0]; linarith [hmle 0, hMge 0]
  obtain ⟨τ0, τ1⟩ := hm n hn
  have j1 := shell_nonneg (μτ n) (μτ n); have j2 := shell_nonneg (μτ n) (μS n)
  have j3 := shell_nonneg (μS n) (μS n)
  have k1 := shell_le_neg hε1 τ0 τ0
  have k2 := shell_le_neg hε1 τ0 τ1
  have k3 := shell_le_neg hε1 τ1 τ1
  have hb := beta_relative (u 0 n) (u 1 n) (u 2 n) _ _ _ (2 * M) (4 * M / m)
    (7 / (512 * Real.sqrt (1 - ε) ^ 3))
    (hpos 0) (hpos 1) (hpos 2) (hU 0) (hU 1) (hU 2) (hR 0) (hR 1) (hR 2) hR1 j1 j2 j3 k1 k2 k3
  have hs := beta_signs (u 0 n) (u 1 n) (u 2 n) _ _ _ (hpos 0).le (hpos 1).le (hpos 2).le j1 j2 j3
  obtain ⟨s0, s1, s2⟩ := hstep n hn
  have hρi := hρ n hn hw i
  rw [abs_le] at hρi
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hρi ⊢
    rw [s0]; unfold shellJ at *; simp only [δ]
    constructor <;> nlinarith [hb.1, hs.1]
  · simp only [Fin.mk_one, Fin.isValue] at hρi ⊢
    rw [s1]; unfold shellJ at *; simp only [δ]
    constructor <;> nlinarith [hb.2.1, hs.2.1]
  · simp only [Fin.reduceFinMk, Fin.isValue] at hρi ⊢
    rw [s2]; unfold shellJ at *; simp only [δ]
    constructor <;> nlinarith [hb.2.2, hs.2.2]

/-- **Accumulation over the scale range.** If inside the window every step changes `x` by at most
`d` downwards and `η` upwards (relatively), and `N d ≤ 1/2`, `N η ≤ 1/2`, then `x` stays in the
window `[x₀/2, 2x₀]` through `N` steps, with `x₀(1 − n d) ≤ x_n ≤ x₀ e^{nη}`. -/
theorem window_accumulate (x : Fin 3 → ℕ → ℝ) (d η : ℝ) (N : ℕ) (hd : 0 ≤ d) (hη : 0 ≤ η)
    (hx0 : ∀ i, 0 < x i 0) (hNd : (N : ℝ) * d ≤ 1 / 2) (hNη : (N : ℝ) * η ≤ 1 / 2)
    (hstep : ∀ n < N, (∀ i, x i 0 / 2 ≤ x i n ∧ x i n ≤ 2 * x i 0) →
      ∀ i, x i n * (1 - d) ≤ x i (n + 1) ∧ x i (n + 1) ≤ x i n * (1 + η)) :
    ∀ n ≤ N, ∀ i, x i 0 * (1 - n * d) ≤ x i n ∧ x i n ≤ x i 0 * Real.exp (n * η) ∧
      x i 0 / 2 ≤ x i n ∧ x i n ≤ 2 * x i 0 := by
  have e2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  intro n
  induction n with
  | zero =>
    intro _ i
    have := hx0 i
    refine ⟨by simp, by simp, by linarith, by linarith⟩
  | succ n ih =>
    intro hn i
    have hw : ∀ j, x j 0 / 2 ≤ x j n ∧ x j n ≤ 2 * x j 0 := fun j =>
      ⟨(ih (by omega) j).2.2.1, (ih (by omega) j).2.2.2⟩
    obtain ⟨a1, a2⟩ := hstep n (by omega) hw i
    obtain ⟨b1, b2, -, -⟩ := ih (by omega) i
    have hn' : ((n + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hn
    have hxn : 0 < x i n := by linarith [(hw i).1, hx0 i]
    have hd1 : d ≤ 1 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · omega
      · have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    have L : x i 0 * (1 - ((n + 1 : ℕ) : ℝ) * d) ≤ x i (n + 1) := by
      push_cast
      have : x i 0 * (1 - (n + 1) * d) ≤ x i 0 * (1 - n * d) * (1 - d) := by
        have hx := hx0 i
        have : 0 ≤ x i 0 * (n * (d * d)) :=
          mul_nonneg hx.le (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hd hd))
        nlinarith
      calc _ ≤ x i 0 * (1 - n * d) * (1 - d) := this
        _ ≤ x i n * (1 - d) := mul_le_mul_of_nonneg_right b1 (by linarith)
        _ ≤ _ := a1
    have U : x i (n + 1) ≤ x i 0 * Real.exp (((n + 1 : ℕ) : ℝ) * η) := by
      push_cast
      calc x i (n + 1) ≤ x i n * (1 + η) := a2
        _ ≤ x i 0 * Real.exp (n * η) * Real.exp η :=
            mul_le_mul b2 (by linarith [Real.add_one_le_exp η]) (by linarith) (by have := hx0 i; positivity)
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    refine ⟨L, U, ?_, ?_⟩
    · have : ((n + 1 : ℕ) : ℝ) * d ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hn' hd) hNd
      have := hx0 i; nlinarith
    · have h1 : ((n + 1 : ℕ) : ℝ) * η ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hn' hη) hNη
      have := Real.exp_le_exp.2 h1
      have := hx0 i; nlinarith

/-- The scale range `n_* = ⌊1/(108 R₀² U₀ 𝔍₁)⌋` at the carrier point (`R₀ = 9`, `U₀ = 9γ₄`, `𝔍₁ = 7/512`). -/
noncomputable def nstar (γ : ℝ) : ℕ := ⌊1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512))⌋₊

theorem nstar_le (γ : ℝ) (hγ : 0 < γ) : (nstar γ : ℝ) * (108 * 9 ^ 2 * (9 * γ) * (7 / 512)) ≤ 1 := by
  have h := Nat.floor_le (show 0 ≤ 1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512)) by positivity)
  unfold nstar
  rw [le_div_iff₀ (by positivity)] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **Thm S1.43 (ii) on `n ≤ n_*` at the carrier point.** With the initial quartic ray
`(9γ₄, 6γ₄, γ₄)`, masses `≥ −5γ₄` (the pole orbit of Prop. S1.30), higher-order quartic remainders
bounded relatively by `η ≤ 10⁻¹²⁰`, and `γ₄ ≤ 5.228·10⁻⁹⁶`: every quartic stays within a factor two of
its initial value through `n ≤ n_*`, and decreases by at most a relative `2/9 (1 + 10⁻⁸⁹) + 10⁻²⁷`. -/
theorem carrier_window_nstar (γ η : ℝ) (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hη : 0 ≤ η)
    (hη1 : η ≤ 1e-120)
    (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ)
    (h0 : u 0 0 = 9 * γ ∧ u 1 0 = 6 * γ ∧ u 2 0 = γ)
    (hm : ∀ n < nstar γ, -(5 * γ) ≤ μτ n ∧ -(5 * γ) ≤ μS n)
    (hρ : ∀ n < nstar γ, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) → ∀ i, |ρ i n| ≤ η * u i n)
    (hstep : ∀ n < nstar γ,
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n) :
    ∀ n ≤ nstar γ, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0 ∧
      u i 0 * (7 / 9 - 1e-24) ≤ u i n ∧ u i n ≤ u i 0 * (1 + 1e-24) ∧
      u i 0 * (1 - n * 2e-93) ≤ u i n ∧ u i n ≤ u i 0 * (1 + n * 2e-93) := by
  obtain ⟨e0, e1, e2⟩ := h0
  have hγl := hγ
  replace hγ : 0 < γ := by linarith
  have hu0 : ∀ i, 0 < u i 0 := fun i => by fin_cases i <;> simp [e0, e1, e2] <;> linarith
  have hε1 : 5 * γ < 1 := by linarith
  have S := quartic_step_neg u ρ μτ μS η (5 * γ) (nstar γ) hε1 hu0 hm hρ hstep
  simp only [e0, e1, e2] at S
  have hM : max (max (9 * γ) (6 * γ)) γ = 9 * γ := by
    rw [max_eq_left (show 6 * γ ≤ 9 * γ by linarith), max_eq_left (show γ ≤ 9 * γ by linarith)]
  have hmin : min (min (9 * γ) (6 * γ)) γ = γ := by
    rw [min_eq_right (show 6 * γ ≤ 9 * γ by linarith), min_eq_right (show γ ≤ 6 * γ by linarith)]
  rw [hM, hmin] at S
  set J := 7 / (512 * Real.sqrt (1 - 5 * γ) ^ 3) with hJ
  have hJ1 : J ≤ 7 / 512 * (1 + 1e-89) := shell_const_le (by linarith) (by linarith)
  have hJ0 : 0 ≤ J := by positivity
  set d := 27 * (4 * (9 * γ) / γ) * (2 * (9 * γ)) * J + η with hd
  have hdd : 27 * (4 * (9 * γ) / γ) * (2 * (9 * γ)) * J = 17496 * γ * J := by
    field_simp; ring
  have hN := nstar_le γ hγ
  have hNdf : (nstar γ : ℝ) * d ≤ 2 / 9 + 1e-24 := by
    rw [hd, hdd]
    have hN0 : (0 : ℝ) ≤ nstar γ := Nat.cast_nonneg _
    have k : (nstar γ : ℝ) * γ ≤ 1 / (108 * 81 * 9 * (7 / 512)) := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have k2 : (nstar γ : ℝ) * η ≤ 1e-25 := by
      have : (nstar γ : ℝ) ≤ 1e95 := by
        have : (nstar γ : ℝ) * 5.227e-96 ≤ (nstar γ : ℝ) * γ := mul_le_mul_of_nonneg_left hγl hN0
        have : (1 : ℝ) / (108 * 81 * 9 * (7 / 512)) ≤ 1e-2 := by norm_num
        nlinarith
      nlinarith
    have : (nstar γ : ℝ) * (17496 * γ * J) ≤ 17496 * (1 / (108 * 81 * 9 * (7 / 512))) * (7 / 512 * (1 + 1e-89)) := by
      have := mul_le_mul k hJ1 hJ0 (by positivity)
      nlinarith
    nlinarith
  have hNd : (nstar γ : ℝ) * d ≤ 1 / 2 := by linarith
  have hNη : (nstar γ : ℝ) * η ≤ 1 / 2 := by
    have : (nstar γ : ℝ) * η ≤ (nstar γ : ℝ) * d := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [hd]; have : 0 ≤ 27 * (4 * (9 * γ) / γ) * (2 * (9 * γ)) * J := by positivity
      linarith
    linarith
  have W := window_accumulate u d η (nstar γ) (by rw [hd]; positivity) hη hu0 hNd hNη
    (fun n hn hw i => by
      obtain ⟨a, b⟩ := S n hn (by simpa [e0, e1, e2] using hw) i
      exact ⟨by simpa [e0, e1, e2, hd] using a, b⟩)
  intro n hn i
  obtain ⟨L, U, w1, w2⟩ := W n hn i
  have hn' : (n : ℝ) ≤ nstar γ := by exact_mod_cast hn
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hx0 := hu0 i
  have nd : (n : ℝ) * d ≤ 2 / 9 + 1e-24 := le_trans (mul_le_mul_of_nonneg_right hn' hd0) hNdf
  have nη : (n : ℝ) * η ≤ 1e-25 := by
    have : (nstar γ : ℝ) * η ≤ 1e-25 := by
      have hN0 : (0 : ℝ) ≤ nstar γ := Nat.cast_nonneg _
      have hN := nstar_le γ hγ
      have : (nstar γ : ℝ) * 5.227e-96 ≤ (nstar γ : ℝ) * γ := mul_le_mul_of_nonneg_left hγl hN0
      have : (nstar γ : ℝ) ≤ 1e95 := by nlinarith
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_right hn' hη) this
  have ex : Real.exp ((n : ℝ) * η) ≤ 1 + 1e-24 := by
    have hnη0 : 0 ≤ (n : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη
    have := Real.exp_bound_div_one_sub_of_interval hnη0 (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hdd2 : d ≤ 2e-93 := by
    rw [hd, hdd]
    have : 17496 * γ * J ≤ 17496 * 5.228e-96 * (7 / 512 * (1 + 1e-89)) := by
      have := mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤ 17496 * γ)
      nlinarith
    nlinarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ex2 : Real.exp ((n : ℝ) * η) ≤ 1 + n * 2e-93 := by
    have hnη0 : 0 ≤ (n : ℝ) * η := mul_nonneg hn0 hη
    have := Real.exp_bound_div_one_sub_of_interval hnη0 (by linarith)
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : (n : ℝ) * η ≤ n * 1e-120 := mul_le_mul_of_nonneg_left hη1 hn0
    nlinarith
  refine ⟨w1, w2, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · calc u i n ≤ u i 0 * Real.exp (n * η) := U
      _ ≤ u i 0 * (1 + 1e-24) := mul_le_mul_of_nonneg_left ex hx0.le
  · have : (n : ℝ) * d ≤ n * 2e-93 := mul_le_mul_of_nonneg_left hdd2 hn0
    nlinarith
  · calc u i n ≤ u i 0 * Real.exp (n * η) := U
      _ ≤ u i 0 * (1 + n * 2e-93) := mul_le_mul_of_nonneg_left ex2 hx0.le

end QEG.PaperVN.QuarticWindow
