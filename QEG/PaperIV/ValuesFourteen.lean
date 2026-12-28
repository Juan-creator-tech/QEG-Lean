module

public import Mathlib
public import QEG.Unification.Chain.PhaseFast
public import QEG.PaperIV.MuonCubic

/-!
# Paper IV, Propositions 14.12 and 14.13: values of the charged-family ratios

Neutral copies of `exp_enclosure` (`Numerics`) and of `muon_ratio_value`, `muon_c3`,
`tau_ratio_value`, `muon_closed_value` (`ShadowRange`, whose import closure reaches `Numerics`), and
their composition with the derived fine-structure window `137.035998 ≤ 1/α ≤ 137.036`
(`PhaseCarrier.return_window`, Paper III row 4987).
-/

@[expose] public section

open Real Finset

namespace QEG.PaperIV.ValuesFourteen

/-- Certified Taylor enclosure of `exp` on `[-1, 1]`. -/
lemma exp_enclosure {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ range n, y ^ m / m.factorial) - |y| ^ n * (n.succ / (n.factorial * n)) ≤ exp y ∧
    exp y ≤ (∑ m ∈ range n, y ^ m / m.factorial) + |y| ^ n * (n.succ / (n.factorial * n)) := by
  have := Real.exp_bound hy hn
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

section Window
variable {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036)
include h1 h2

/-- **Values of the muon ratio** on the substrate window of `α = 1/A`: the second-order
truncation `(3/(2α))(1 + 4α/5 + 33α²/25)` lies in `(206.768445, 206.768449)`, and
`(3/2)α³ ∈ (5.828·10⁻⁷, 5.830·10⁻⁷)`. -/
theorem muon_ratio_value :
    (206.768445 < 3 / (2 * (1 / A)) * (1 + 4 / 5 * (1 / A) + 33 / 25 * (1 / A) ^ 2) ∧
      3 / (2 * (1 / A)) * (1 + 4 / 5 * (1 / A) + 33 / 25 * (1 / A) ^ 2) < 206.768449) ∧
    (5.828e-7 < 3 / 2 * (1 / A) ^ 3 ∧ 3 / 2 * (1 / A) ^ 3 < 5.830e-7) := by
  have hA : 0 < A := by linarith
  have e : 3 / (2 * (1 / A)) * (1 + 4 / 5 * (1 / A) + 33 / 25 * (1 / A) ^ 2) =
      3 * A / 2 + 6 / 5 + 99 / (50 * A) := by field_simp; ring
  rw [e]
  have i1 : 99 / (50 * 137.036) ≤ 99 / (50 * A) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
  have i2 : 99 / (50 * A) ≤ 99 / (50 * 137.035998) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have c1 : (1 / 137.036 : ℝ) ≤ 1 / A := by
    apply div_le_div_of_nonneg_left (by norm_num) hA h2
  have c2 : 1 / A ≤ (1 / 137.035998 : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have p1 := pow_le_pow_left₀ (by norm_num) c1 3
  have p2 := pow_le_pow_left₀ (by positivity) c2 3
  refine ⟨⟨by norm_num at i1 ⊢; linarith, by norm_num at i2 ⊢; linarith⟩, ?_, ?_⟩
  · norm_num at p1 ⊢; linarith
  · norm_num at p2 ⊢; linarith

/-- **Value of the tau ratio** on the substrate window: `(8π/α) e^{4α/3}/D_e(α)` with the
second-order `D_e = 1 + α/(18π) + α²/(162π²)` lies in `(3477.3153, 3477.3154)`. -/
theorem tau_ratio_value :
    3477.3153 < 8 * π / (1 / A) * Real.exp (4 / 3 * (1 / A)) /
        (1 + (1 / A) / (18 * π) + (1 / A) ^ 2 / (162 * π ^ 2)) ∧
      8 * π / (1 / A) * Real.exp (4 / 3 * (1 / A)) /
        (1 + (1 / A) / (18 * π) + (1 / A) ^ 2 / (162 * π ^ 2)) < 3477.3154 := by
  have hA : 0 < A := by linarith
  have hp1 : 3.14159265358979 < π := by linarith [Real.pi_gt_d20]
  have hp2 : π < 3.14159265358980 := by linarith [Real.pi_lt_d20]
  have hπ := Real.pi_pos
  set a := 1 / A with ha
  have c1 : (1 / 137.036 : ℝ) ≤ a := by
    apply div_le_div_of_nonneg_left (by norm_num) hA h2
  have c2 : a ≤ (1 / 137.035998 : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) c1
  -- exponential factor
  have ex1 : Real.exp (4 / 3 * (1 / 137.036)) ≤ Real.exp (4 / 3 * a) :=
    Real.exp_le_exp.mpr (by linarith)
  have ex2 : Real.exp (4 / 3 * a) ≤ Real.exp (4 / 3 * (1 / 137.035998)) :=
    Real.exp_le_exp.mpr (by linarith)
  have eL : (1.00977729178 : ℝ) ≤ Real.exp (4 / 3 * (1 / 137.036)) := by
    have hy : |(4 / 3 * (1 / 137.036) : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (exp_enclosure hy 5 (by norm_num)).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4 / 3 * (1 / 137.036))] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢; linarith
  have eU : Real.exp (4 / 3 * (1 / 137.035998)) ≤ (1.00977729194 : ℝ) := by
    have hy : |(4 / 3 * (1 / 137.035998) : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (exp_enclosure hy 5 (by norm_num)).2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 4 / 3 * (1 / 137.035998))] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    norm_num at h ⊢; linarith
  set E := Real.exp (4 / 3 * a)
  set Dn := 1 + a / (18 * π) + a ^ 2 / (162 * π ^ 2)
  have hE1 : 1.00977729178 ≤ E := le_trans eL ex1
  have hE2 : E ≤ 1.00977729194 := le_trans ex2 eU
  -- bounds on the denominator
  have hq1 : a / (18 * π) ≤ (1 / 137.035998) / (18 * 3.14159265358979) := by
    apply div_le_div₀ (by norm_num) c2 (by norm_num) (by linarith)
  have hq2 : (1 / 137.036) / (18 * 3.14159265358980) ≤ a / (18 * π) := by
    apply div_le_div₀ hapos.le c1 (by positivity) (by linarith)
  have hπ2a : 3.14159265358979 ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hp1.le 2
  have hπ2b : π ^ 2 ≤ 3.14159265358980 ^ 2 := pow_le_pow_left₀ hπ.le hp2.le 2
  have ha2a : (1 / 137.036 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) c1 2
  have ha2b : a ^ 2 ≤ (1 / 137.035998 : ℝ) ^ 2 := pow_le_pow_left₀ hapos.le c2 2
  have hr1 : a ^ 2 / (162 * π ^ 2) ≤ (1 / 137.035998) ^ 2 / (162 * 3.14159265358979 ^ 2) :=
    div_le_div₀ (by positivity) ha2b (by positivity) (by linarith)
  have hr2 : (1 / 137.036) ^ 2 / (162 * 3.14159265358980 ^ 2) ≤ a ^ 2 / (162 * π ^ 2) :=
    div_le_div₀ (by positivity) ha2a (by positivity) (by linarith)
  have hD1 : Dn ≤ 1 + (1 / 137.035998) / (18 * 3.14159265358979) +
      (1 / 137.035998) ^ 2 / (162 * 3.14159265358979 ^ 2) := by simp only [Dn]; linarith
  have hD2 : 1 + (1 / 137.036) / (18 * 3.14159265358980) +
      (1 / 137.036) ^ 2 / (162 * 3.14159265358980 ^ 2) ≤ Dn := by simp only [Dn]; linarith
  have hDpos : 0 < Dn := lt_of_lt_of_le (by norm_num) hD2
  have hT : 8 * π / a * E / Dn = 8 * π * A * E / Dn := by
    simp only [ha]; field_simp
  rw [hT]
  have hn1 : 8 * 3.14159265358979 * 137.035998 * 1.00977729178 ≤ 8 * π * A * E := by
    have := mul_le_mul (mul_le_mul (by linarith : 8 * 3.14159265358979 ≤ 8 * π) h1 (by norm_num)
      (by positivity)) hE1 (by norm_num) (by positivity)
    linarith
  have hn2 : 8 * π * A * E ≤ 8 * 3.14159265358980 * 137.036 * 1.00977729194 := by
    have := mul_le_mul (mul_le_mul (by linarith : 8 * π ≤ 8 * 3.14159265358980) h2 (by positivity)
      (by positivity)) hE2 (by positivity) (by positivity)
    linarith
  constructor
  · rw [lt_div_iff₀ hDpos]
    calc 3477.3153 * Dn ≤ 3477.3153 * (1 + (1 / 137.035998) / (18 * 3.14159265358979) +
          (1 / 137.035998) ^ 2 / (162 * 3.14159265358979 ^ 2)) := by linarith
      _ < 8 * 3.14159265358979 * 137.035998 * 1.00977729178 := by norm_num
      _ ≤ 8 * π * A * E := hn1
  · rw [div_lt_iff₀ hDpos]
    calc 8 * π * A * E ≤ 8 * 3.14159265358980 * 137.036 * 1.00977729194 := hn2
      _ < 3477.3154 * (1 + (1 / 137.036) / (18 * 3.14159265358980) +
          (1 / 137.036) ^ 2 / (162 * 3.14159265358980 ^ 2)) := by norm_num
      _ ≤ 3477.3154 * Dn := by linarith

/-- **Closed form of the muon ratio** on the substrate window:
`(3/(2α)) e^{α} √((1-α/5)/(1+α/5)) (1 + α²/(1+3α)) ∈ (206.768280, 206.768284)`. -/
theorem muon_closed_value :
    206.768280 < 3 / (2 * (1 / A)) * Real.exp (1 / A) * √((1 - (1 / A) / 5) / (1 + (1 / A) / 5)) *
        (1 + (1 / A) ^ 2 / (1 + 3 * (1 / A))) ∧
      3 / (2 * (1 / A)) * Real.exp (1 / A) * √((1 - (1 / A) / 5) / (1 + (1 / A) / 5)) *
        (1 + (1 / A) ^ 2 / (1 + 3 * (1 / A))) < 206.768284 := by
  have hA : 0 < A := by linarith
  set a := 1 / A with ha
  have c1 : (1 / 137.036 : ℝ) ≤ a := by
    apply div_le_div_of_nonneg_left (by norm_num) hA h2
  have c2 : a ≤ (1 / 137.035998 : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) c1
  -- exponential
  have eL : (1.007324043081 : ℝ) ≤ Real.exp a := by
    have hy : |(1 / 137.036 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (exp_enclosure hy 5 (by norm_num)).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 137.036)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have := Real.exp_le_exp.mpr c1
    norm_num at h ⊢; linarith
  have eU : Real.exp a ≤ (1.007324043189 : ℝ) := by
    have hy : |(1 / 137.035998 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (exp_enclosure hy 5 (by norm_num)).2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 137.035998)] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    have := Real.exp_le_exp.mpr c2
    norm_num at h ⊢; linarith
  -- square root
  have hden : 0 < 1 + a / 5 := by linarith
  have sL : (0.998541592949 : ℝ) ≤ √((1 - a / 5) / (1 + a / 5)) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hden]; norm_num; linarith
  have sU : √((1 - a / 5) / (1 + a / 5)) ≤ (0.998541592971 : ℝ) := by
    rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hden]; norm_num; linarith
  -- closed return
  have hd3 : 0 < 1 + 3 * a := by linarith
  have a2L : (1 / 137.036 : ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) c1 2
  have a2U : a ^ 2 ≤ (1 / 137.035998 : ℝ) ^ 2 := pow_le_pow_left₀ hapos.le c2 2
  have cL : (1.000052110546 : ℝ) ≤ 1 + a ^ 2 / (1 + 3 * a) := by
    have : (0.000052110546 : ℝ) ≤ a ^ 2 / (1 + 3 * a) := by
      rw [le_div_iff₀ hd3]; norm_num at a2L c2 ⊢; nlinarith
    linarith
  have cU : 1 + a ^ 2 / (1 + 3 * a) ≤ (1.000052110549 : ℝ) := by
    have : a ^ 2 / (1 + 3 * a) ≤ (0.000052110549 : ℝ) := by
      rw [div_le_iff₀ hd3]; norm_num at a2U c1 ⊢; nlinarith
    linarith
  have hT : 3 / (2 * a) = 3 / 2 * A := by simp only [ha]; field_simp
  rw [hT]
  set E := Real.exp a
  set S := √((1 - a / 5) / (1 + a / 5))
  set C := 1 + a ^ 2 / (1 + 3 * a)
  constructor
  · calc (206.768280 : ℝ) < 3 / 2 * 137.035998 * 1.007324043081 * 0.998541592949 * 1.000052110546 :=
          by norm_num
      _ ≤ 3 / 2 * A * E * S * C := by gcongr
  · calc 3 / 2 * A * E * S * C ≤ 3 / 2 * 137.036 * 1.007324043189 * 0.998541592971 * 1.000052110549 := by
          gcongr
      _ < 206.768284 := by norm_num

end Window

/-- `c₃ = 31/375 + 4/5 - 3 = -794/375`. -/
theorem muon_c3 : (31 / 375 : ℝ) + 4 / 5 - 3 = -794 / 375 := by norm_num

open QEG.Unification.Chain QEG.PaperI in
/-- **Proposition 14.12 on the derived window**: with `α = P.returned`, the closed form of the muon
ratio lies in `(206.768280, 206.768284)` and its second-order truncation in
`(206.768445, 206.768449)`. -/
theorem muon_values_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    let A := 1 / P.returned
    (206.768280 < 3 / (2 * (1 / A)) * Real.exp (1 / A) * √((1 - (1 / A) / 5) / (1 + (1 / A) / 5)) *
        (1 + (1 / A) ^ 2 / (1 + 3 * (1 / A))) ∧
      3 / (2 * (1 / A)) * Real.exp (1 / A) * √((1 - (1 / A) / 5) / (1 + (1 / A) / 5)) *
        (1 + (1 / A) ^ 2 / (1 + 3 * (1 / A))) < 206.768284) ∧
    (206.768445 < 3 / (2 * (1 / A)) * (1 + 4 / 5 * (1 / A) + 33 / 25 * (1 / A) ^ 2) ∧
      3 / (2 * (1 / A)) * (1 + 4 / 5 * (1 / A) + 33 / 25 * (1 / A) ^ 2) < 206.768449) := by
  intro A
  obtain ⟨w1, w2, -⟩ := P.return_window h𝒲
  exact ⟨muon_closed_value w1 w2, (muon_ratio_value w1 w2).1⟩

open QEG.Unification.Chain QEG.PaperI in
/-- **Proposition 14.13 on the derived window**. -/
theorem tau_value_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    let A := 1 / P.returned
    3477.3153 < 8 * π / (1 / A) * Real.exp (4 / 3 * (1 / A)) /
        (1 + (1 / A) / (18 * π) + (1 / A) ^ 2 / (162 * π ^ 2)) ∧
      8 * π / (1 / A) * Real.exp (4 / 3 * (1 / A)) /
        (1 + (1 / A) / (18 * π) + (1 / A) ^ 2 / (162 * π ^ 2)) < 3477.3154 := by
  intro A
  obtain ⟨w1, w2, -⟩ := P.return_window h𝒲
  exact tau_ratio_value w1 w2


open QEG.Unification.Chain QEG.PaperI in
/-- **Theorem 10.14 (order) at the derived `α`**: the muon and tau ratios of Theorem 10.18 and
Proposition 10.19, in the forms evaluated in Propositions 14.12–14.13, satisfy
`1 < 𝓡_{μ/e} < 𝓡_{τ/e}`. -/
theorem charged_order_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    let a := P.returned
    1 < 3 / (2 * a) * Real.exp a * √((1 - a / 5) / (1 + a / 5)) * (1 + a ^ 2 / (1 + 3 * a)) ∧
    3 / (2 * a) * Real.exp a * √((1 - a / 5) / (1 + a / 5)) * (1 + a ^ 2 / (1 + 3 * a)) <
      8 * π / a * Real.exp (4 / 3 * a) / (1 + a / (18 * π) + a ^ 2 / (162 * π ^ 2)) := by
  intro a
  obtain ⟨w1, w2, w0⟩ := P.return_window h𝒲
  have hm := muon_closed_value w1 w2
  have ht := tau_ratio_value w1 w2
  have e : 1 / (1 / P.returned) = P.returned := by field_simp
  simp only [e] at hm ht
  exact ⟨by linarith [hm.1], by linarith [hm.2, ht.1]⟩


open QEG.Unification.Chain QEG.PaperI in
/-- **Proposition 14.12, fourth-order sensitivity** on the derived window: `(3/2)α³`. -/
theorem c4_shift_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    5.828e-7 < 3 / 2 * (1 / (1 / P.returned)) ^ 3 ∧ 3 / 2 * (1 / (1 / P.returned)) ^ 3 < 5.830e-7 := by
  obtain ⟨w1, w2, -⟩ := P.return_window h𝒲
  exact MuonCubic.c4_shift w1 w2

end QEG.PaperIV.ValuesFourteen
