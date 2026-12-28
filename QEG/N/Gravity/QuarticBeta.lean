module

public import Mathlib

/-!
# Quantum gravity, tanda 11: the second-order quartic block beta (Paper V chain)

The quartic part of the carrier on the block retains one trace component (index `0`) and
five shear components (indices `1,…,5`). The most general symmetric four-leg tensor invariant
under rotations of the shear five-plet is
`Λ_abcd = c(n) (δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc)`, where `n` is the number of trace legs and
`c(4) = 2u_ττ`, `c(2) = u_τS`, `c(0) = 2u_SS`; the three running quartic coordinates are
`(u_ττ, u_τS, u_SS)`. The second Feshbach term contracts two internal legs, with the shell
factor of their types, in the three channels:
`δΛ_abcd = -(S_ab,cd + S_ac,bd + S_ad,bc)`, `S_ab,cd = Σ_ef Λ_abef 𝒥_ef Λ_efcd`.

This file computes the contraction exactly and derives the beta map of Paper V:
* `beta_trace`:  `δΛ_ττττ / 6 = -18 𝒥_ττ u_ττ² - (5/2) 𝒥_SS u_τS²`;
* `beta_mixed`:  `δΛ_ττ11 = -2 u_τS (3 𝒥_ττ u_ττ + 2 𝒥_τS u_τS + 7 𝒥_SS u_SS)`;
* `beta_shear`:  `δΛ_1111 / 6 = -(1/2) 𝒥_ττ u_τS² - 26 𝒥_SS u_SS²`;
together with the sign of every coefficient (`beta_signs`) and the one-step relative bound
of every quartic (`beta_relative`).
-/

@[expose] public section

namespace QEG.N.Gravity.QuarticBeta

open Finset

/-- Kronecker delta on the six block components. -/
def dl (a b : Fin 6) : ℝ := if a = b then 1 else 0

/-- The symmetric delta sum `δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc`. -/
def S3 (a b c d : Fin 6) : ℝ := dl a b * dl c d + dl a c * dl b d + dl a d * dl b c

/-- Number of trace legs. -/
def ntr (a b c d : Fin 6) : ℕ :=
  (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0) +
    (if d = 0 then 1 else 0)

/-- The quartic chart. -/
def Lam (utt uts uss : ℝ) (a b c d : Fin 6) : ℝ :=
  (if ntr a b c d = 4 then ((2 : ℕ) : ℝ) * utt else if ntr a b c d = 2 then uts
    else ((2 : ℕ) : ℝ) * uss) * S3 a b c d

/-- The shell factor attached to an internal pair of legs. -/
def Jp (jtt jts jss : ℝ) (e f : Fin 6) : ℝ :=
  if e = 0 ∧ f = 0 then jtt else if e = 0 ∨ f = 0 then jts else jss

/-- One channel of the second Feshbach term. -/
def chan (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ)
    (a b c d : Fin 6) : ℝ :=
  ∑ e, ∑ f, L a b e f * J e f * L e f c d

/-- The second-order correction to the quartic tensor. -/
def dLam (L : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (J : Fin 6 → Fin 6 → ℝ)
    (a b c d : Fin 6) : ℝ :=
  -(chan L J a b c d + chan L J a c b d + chan L J a d b c)

theorem chart_values (utt uts uss : ℝ) :
    Lam utt uts uss 0 0 0 0 = 6 * utt ∧ Lam utt uts uss 0 0 1 1 = uts ∧
    Lam utt uts uss 1 1 1 1 = 6 * uss := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Lam, ntr, S3, dl] <;> ring

/-- **Trace beta.** -/
theorem beta_trace (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 / 6 =
      -18 * jtt * utt ^ 2 - 5 / 2 * jss * uts ^ 2 := by
  simp [dLam, chan, Lam, Jp, ntr, S3, dl, Fin.sum_univ_succ]
  ring

/-- **Mixed beta.** -/
theorem beta_mixed (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 =
      -2 * uts * (3 * jtt * utt + 2 * jts * uts + 7 * jss * uss) := by
  simp [dLam, chan, Lam, Jp, ntr, S3, dl, Fin.sum_univ_succ]
  ring

/-- **Shear beta.** -/
theorem beta_shear (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 / 6 =
      -(1 / 2) * jtt * uts ^ 2 - 26 * jss * uss ^ 2 := by
  simp [dLam, chan, Lam, Jp, ntr, S3, dl, Fin.sum_univ_succ]
  ring

/-- **Every quadratic beta coefficient decreases the coupling.** -/
theorem beta_signs (utt uts uss jtt jts jss : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts) (j3 : 0 ≤ jss) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 ≤ 0 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 ≤ 0 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 ≤ 0 := by
  have t := beta_trace utt uts uss jtt jts jss
  have m := beta_mixed utt uts uss jtt jts jss
  have s := beta_shear utt uts uss jtt jts jss
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg j1 (sq_nonneg utt), mul_nonneg j3 (sq_nonneg uts)]
  · rw [m]
    have : 0 ≤ 3 * jtt * utt + 2 * jts * uts + 7 * jss * uss := by positivity
    nlinarith
  · nlinarith [mul_nonneg j1 (sq_nonneg uts), mul_nonneg j3 (sq_nonneg uss)]

/-- **One-step relative bound.** If every quartic lies in `(0, U]` with `U ≤ R u_i` (`R ≥ 1`)
and every shell factor lies in `[0, 𝔍]`, each quartic changes at second order by at most
`27 R U 𝔍` times itself. -/
theorem beta_relative (utt uts uss jtt jts jss U R J : ℝ)
    (p1 : 0 < utt) (p2 : 0 < uts) (p3 : 0 < uss)
    (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U)
    (r1 : U ≤ R * utt) (r2 : U ≤ R * uts) (r3 : U ≤ R * uss) (_hR : 1 ≤ R)
    (j1 : 0 ≤ jtt) (_j2 : 0 ≤ jts) (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) :
    -dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 / 6 ≤ 27 * R * U * J * utt ∧
    -dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 ≤ 27 * R * U * J * uts ∧
    -dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 / 6 ≤ 27 * R * U * J * uss := by
  have t := beta_trace utt uts uss jtt jts jss
  have m := beta_mixed utt uts uss jtt jts jss
  have s := beta_shear utt uts uss jtt jts jss
  have hU : 0 < U := lt_of_lt_of_le p1 b1
  have hJ : 0 ≤ J := j1.trans k1
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_div, t]
    -- 18 jtt utt² ≤ 18 J U utt, (5/2) jss uts² ≤ (5/2) J U² ≤ (5/2) J U R utt
    have e1 : jtt * utt ^ 2 ≤ J * U * utt := by
      have : jtt * utt ≤ J * U := mul_le_mul k1 b1 p1.le hJ
      nlinarith
    have e2 : jss * uts ^ 2 ≤ J * U * (R * utt) := by
      have : jss * uts ^ 2 ≤ J * U ^ 2 := by
        have : uts ^ 2 ≤ U ^ 2 := by nlinarith
        nlinarith [mul_le_mul k3 this (sq_nonneg uts) hJ]
      nlinarith [mul_le_mul_of_nonneg_left r1 (mul_nonneg hJ hU.le)]
    have e3 : J * U * utt ≤ R * (J * U * utt) := by
      nlinarith [mul_nonneg (mul_nonneg hJ hU.le) p1.le]
    nlinarith
  · rw [m]
    have e : 3 * jtt * utt + 2 * jts * uts + 7 * jss * uss ≤ 12 * J * U := by
      nlinarith [mul_le_mul k1 b1 p1.le hJ, mul_le_mul k2 b2 p2.le hJ, mul_le_mul k3 b3 p3.le hJ]
    have : 0 ≤ J * U := mul_nonneg hJ hU.le
    nlinarith [mul_nonneg this p2.le]
  · rw [neg_div, s]
    have e1 : jss * uss ^ 2 ≤ J * U * uss := by
      have : jss * uss ≤ J * U := mul_le_mul k3 b3 p3.le hJ
      nlinarith
    have e2 : jtt * uts ^ 2 ≤ J * U * (R * uss) := by
      have : jtt * uts ^ 2 ≤ J * U ^ 2 := by
        have : uts ^ 2 ≤ U ^ 2 := by nlinarith
        nlinarith [mul_le_mul k1 this (sq_nonneg uts) hJ]
      nlinarith [mul_le_mul_of_nonneg_left r3 (mul_nonneg hJ hU.le)]
    have e3 : J * U * uss ≤ R * (J * U * uss) := by
      nlinarith [mul_nonneg (mul_nonneg hJ hU.le) p3.le]
    nlinarith

/-- **The quartic window.** Suppose each quartic changes in one step by a relative amount of at
most `δ` downwards (second order) and `η` in either direction (higher order) as long as every
quartic stays within a factor two of its initial value. Then through `N` steps with
`N (δ + η) ≤ 1/2` and `(1+η)^N ≤ 2`, every quartic `u_i(n)` lies between
`u_i(0) (1-δ-η)^n ≥ u_i(0)/2` and `u_i(0) (1+η)^n ≤ 2 u_i(0)`. -/
theorem quartic_window (u : Fin 3 → ℕ → ℝ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hpos : ∀ i, 0 < u i 0)
    (hstep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η))
    (N : ℕ) (hN : N * (δ + η) ≤ 1 / 2) (hNη : (1 + η) ^ N ≤ 2) :
    ∀ n ≤ N, ∀ i, u i 0 * (1 - (δ + η)) ^ n ≤ u i n ∧ u i n ≤ u i 0 * (1 + η) ^ n := by
  intro n
  induction n with
  | zero => intro _ i; simp
  | succ n ih =>
    intro hn i
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_iff.2 (Nat.lt_of_lt_of_le
      (Nat.succ_pos n) hn))
    have hd : δ + η ≤ 1 / 2 := by nlinarith
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_succ_le hn)
    have IH := ih (Nat.le_of_succ_le hn)
    have hwin : ∀ j, u j 0 / 2 ≤ u j n ∧ u j n ≤ 2 * u j 0 := by
      intro j
      obtain ⟨lo, hi⟩ := IH j
      have b1 : 1 + (n : ℝ) * (-(δ + η)) ≤ (1 + -(δ + η)) ^ n :=
        one_add_mul_le_pow (by linarith) n
      have b2 : (1 + η) ^ n ≤ (1 + η) ^ N := pow_le_pow_right₀ (by linarith) (Nat.le_of_succ_le hn)
      have hp := hpos j
      constructor
      · have : (1 : ℝ) / 2 ≤ (1 - (δ + η)) ^ n := by
          have : (n : ℝ) * (δ + η) ≤ 1 / 2 := by nlinarith
          rw [sub_eq_add_neg]; nlinarith
        nlinarith
      · nlinarith
    obtain ⟨s1, s2⟩ := hstep n hwin i
    obtain ⟨lo, hi⟩ := IH i
    have h1d : 0 ≤ 1 - (δ + η) := by linarith
    constructor
    · calc u i 0 * (1 - (δ + η)) ^ (n + 1) = (u i 0 * (1 - (δ + η)) ^ n) * (1 - (δ + η)) := by
            ring
        _ ≤ u i n * (1 - (δ + η)) := by gcongr
        _ ≤ u i (n + 1) := s1
    · calc u i (n + 1) ≤ u i n * (1 + η) := s2
        _ ≤ (u i 0 * (1 + η) ^ n) * (1 + η) := by gcongr
        _ = u i 0 * (1 + η) ^ (n + 1) := by ring

/-- **The drift constant of Paper V.** Inside the factor-two window the running ratio is at most
`4R₀` and the running maximum at most `2U₀`, so `beta_relative` gives a per-step drift of at
most `27 (4R₀)(2U₀) 𝔍 = 216 R₀ U₀ 𝔍`, which is bounded by `54 R₀² U₀ 𝔍` once `R₀ ≥ 4`; at the
source branch `R₀ = 9`. Hence the scale range `n_* = ⌊1/(108 R₀² U₀ 𝔍₁)⌋` keeps
`n_* δ ≤ 1/2`. -/
theorem drift_constant (R U J : ℝ) (hR : 4 ≤ R) (hU : 0 ≤ U) (hJ : 0 ≤ J) :
    27 * (4 * R) * (2 * U) * J ≤ 54 * R ^ 2 * U * J := by
  have : 0 ≤ U * J := mul_nonneg hU hJ
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ R) (by linarith : (0:ℝ) ≤ R - 4)) this]

end QEG.N.Gravity.QuarticBeta
