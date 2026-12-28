module

public import Mathlib

/-!
# Paper IV, Proposition 14.12: third-order coefficient of the muon bracket (neutral copy)

Neutral copies (Mathlib only) of `exp_cubic`, `rho_half_cubic` and `muon_bracket_cubic` from
`ShadowRange`, plus the expansion of the closed-return factor `1 + α²/(1+3α)` and the cubic
coefficient of the fixed-action reading `√(1 + 2α²/(1+3α))`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace QEG.PaperIV.MuonCubic

lemma exp_cubic : (fun a : ℝ => Real.exp a - (1 + a + a ^ 2 / 2 + a ^ 3 / 6)) =O[𝓝 0]
    fun a => a ^ 4 := by
  refine IsBigO.of_bound (5 / 96) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with a ha
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha
  have h := Real.exp_bound ha.le (n := 4) (by norm_num)
  have e : ∑ m ∈ Finset.range 4, a ^ m / (m.factorial : ℝ) = 1 + a + a ^ 2 / 2 + a ^ 3 / 6 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [e] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have : ((Nat.succ 4 : ℕ) : ℝ) / ((Nat.factorial 4 : ℕ) * (4 : ℕ)) = 5 / 96 := by
    simp [Nat.factorial]; norm_num
  rw [this] at h
  linarith

/-- `ρ_Σ^{-1/2} = √((1 - α/5)/(1 + α/5)) = 1 - α/5 + α²/50 - α³/250 + O(α⁴)`. -/
lemma rho_half_cubic : (fun a : ℝ => √((1 - a / 5) / (1 + a / 5)) -
    (1 - a / 5 + a ^ 2 / 50 - a ^ 3 / 250)) =O[𝓝 0] fun a => a ^ 4 := by
  refine IsBigO.of_bound (1 / 100) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0:ℝ) < 1 / 2)] with a ha
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ha
  have ha1 := (abs_lt.mp ha).1; have ha2 := (abs_lt.mp ha).2
  have hpp : 1 / 2 < 1 - a / 5 + a ^ 2 / 50 - a ^ 3 / 250 := by
    have : |a ^ 3| ≤ 1 / 8 := by
      rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg a) ha.le 3; norm_num at this ⊢; linarith
    have := (abs_le.mp this).2
    nlinarith [sq_nonneg a]
  set p := 1 - a / 5 + a ^ 2 / 50 - a ^ 3 / 250
  have hq : 0 < (1 - a / 5) / (1 + a / 5) := div_pos (by linarith) (by linarith)
  set s := √((1 - a / 5) / (1 + a / 5))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (1 - a / 5) / (1 + a / 5) := Real.sq_sqrt hq.le
  have hdiff : s ^ 2 - p ^ 2 = -a ^ 4 * ((a - 5) * (a ^ 2 + 75)) / (62500 * (a + 5)) := by
    have hn1 : (1 + a / 5) ≠ 0 := by linarith
    have hn2 : (a + 5) ≠ 0 := by linarith
    have hn3 : (5 + a) ≠ 0 := by linarith
    rw [hs2]; simp only [p]; field_simp; ring
  have hfac : s - p = (s ^ 2 - p ^ 2) / (s + p) := by
    have : 0 < s + p := by linarith
    field_simp; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hfac, hdiff, abs_div, abs_div, abs_of_pos (by linarith :
    (0:ℝ) < s + p), abs_mul, abs_neg, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 62500 * (a + 5))]
  have h4 : 0 ≤ |a ^ 4| := abs_nonneg _
  have hb : |a - 5| * |a ^ 2 + 75| ≤ 5.5 * 75.25 := by
    have e1 : |a - 5| ≤ 5.5 := by rw [abs_le]; constructor <;> linarith
    have e2 : |a ^ 2 + 75| ≤ 75.25 := by
      rw [abs_of_pos (by positivity)]; nlinarith
    exact mul_le_mul e1 e2 (abs_nonneg _) (by norm_num)
  have hden : 1 / 2 * (62500 * 4.5) ≤ (s + p) * (62500 * (a + 5)) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  rw [div_div, div_le_iff₀ (by linarith)]
  have h1 : |a ^ 4| * (|a - 5| * |a ^ 2 + 75|) ≤ |a ^ 4| * (5.5 * 75.25) :=
    mul_le_mul_of_nonneg_left hb h4
  have h2 : |a ^ 4| * (1 / 2 * (62500 * 4.5)) ≤ |a ^ 4| * ((s + p) * (62500 * (a + 5))) :=
    mul_le_mul_of_nonneg_left hden h4
  nlinarith

/-- **Third-order coefficient of the muon bracket.** With the closed-return factor
`1 + α²/(1+3α)`, `e^α ρ_Σ^{-1/2}(1 + α²/(1+3α)) = 1 + 4α/5 + 33α²/25 - 794α³/375 + O(α⁴)`,
i.e. `c₃ = 31/375 + 4/5 - 3`. -/
theorem muon_bracket_cubic : (fun a : ℝ => Real.exp a * √((1 - a / 5) / (1 + a / 5)) *
    (1 + a ^ 2 / (1 + 3 * a)) - (1 + 4 / 5 * a + 33 / 25 * a ^ 2 - 794 / 375 * a ^ 3)) =O[𝓝 0]
    fun a => a ^ 4 := by
  have hE := exp_cubic
  have hS := rho_half_cubic
  set e3 : ℝ → ℝ := fun a => 1 + a + a ^ 2 / 2 + a ^ 3 / 6
  set s3 : ℝ → ℝ := fun a => 1 - a / 5 + a ^ 2 / 50 - a ^ 3 / 250
  have hb1 : (fun a : ℝ => Real.exp a) =O[𝓝 0] fun _ => (1 : ℝ) :=
    Real.continuous_exp.continuousAt.isBigO_one ℝ
  have hb2 : s3 =O[𝓝 0] fun _ => (1 : ℝ) :=
    (by simp only [s3]; fun_prop : Continuous s3).continuousAt.isBigO_one ℝ
  have hcr : (fun a : ℝ => (1 + a ^ 2 / (1 + 3 * a))) =O[𝓝 0] fun _ => (1 : ℝ) := by
    have : ContinuousAt (fun a : ℝ => 1 + a ^ 2 / (1 + 3 * a)) 0 := by
      refine continuousAt_const.add ((continuous_pow 2).continuousAt.div
        (by fun_prop : Continuous fun a : ℝ => 1 + 3 * a).continuousAt
          (by show (1:ℝ) + 3 * 0 ≠ 0; norm_num))
    exact this.isBigO_one ℝ
  -- product of the two expansions
  have hprod : (fun a : ℝ => Real.exp a * √((1 - a / 5) / (1 + a / 5)) - e3 a * s3 a)
      =O[𝓝 0] fun a => a ^ 4 := by
    have e : ∀ a : ℝ, Real.exp a * √((1 - a / 5) / (1 + a / 5)) - e3 a * s3 a =
        Real.exp a * (√((1 - a / 5) / (1 + a / 5)) - s3 a) + (Real.exp a - e3 a) * s3 a := by
      intro a; ring
    simp only [e]
    exact ((hb1.mul hS).congr_right (fun a => by ring)).add
      ((hE.mul hb2).congr_right (fun a => by ring))
  -- polynomial part: e3·s3·(1 + a²/(1+3a)) - target = a⁴·(bounded)
  have hpoly : (fun a : ℝ => e3 a * s3 a * (1 + a ^ 2 / (1 + 3 * a)) -
      (1 + 4 / 5 * a + 33 / 25 * a ^ 2 - 794 / 375 * a ^ 3)) =O[𝓝 0] fun a => a ^ 4 := by
    set Q : ℝ → ℝ := fun a => -(a ^ 4 + a ^ 3 + 36 * a ^ 2 - 3 * a - 10339) / (1500 * (1 + 3 * a))
    have hQ : Q =O[𝓝 0] fun _ => (1 : ℝ) := by
      have : ContinuousAt Q 0 := by
        simp only [Q]
        exact (by fun_prop : Continuous fun a : ℝ => -(a ^ 4 + a ^ 3 + 36 * a ^ 2 - 3 * a - 10339)).continuousAt.div
          (by fun_prop : Continuous fun a : ℝ => 1500 * (1 + 3 * a)).continuousAt (by simp)
      exact this.isBigO_one ℝ
    have hev : ∀ᶠ a in 𝓝 (0:ℝ), 1 + 3 * a ≠ 0 :=
      (by fun_prop : Continuous fun a : ℝ => 1 + 3 * a).continuousAt.eventually_ne (by norm_num)
    refine ((isBigO_refl (fun a : ℝ => a ^ 4) _).mul hQ).congr' ?_ (Eventually.of_forall fun a => by ring)
    filter_upwards [hev] with a ha
    simp only [Q, e3, s3]
    have ht : (1 + 3 * a) * (1 + 3 * a)⁻¹ = 1 := mul_inv_cancel₀ ha
    rw [div_eq_mul_inv (a ^ 2), div_eq_mul_inv _ (1500 * (1 + 3 * a)), mul_inv]
    linear_combination (((1 + a + a ^ 2 / 2 + a ^ 3 / 6) * (1 - a / 5 + a ^ 2 / 50 - a ^ 3 / 250) -
      (1 + 4 / 5 * a + 33 / 25 * a ^ 2 - 794 / 375 * a ^ 3))) * ht
  have htot : ∀ a : ℝ, Real.exp a * √((1 - a / 5) / (1 + a / 5)) * (1 + a ^ 2 / (1 + 3 * a)) -
      (1 + 4 / 5 * a + 33 / 25 * a ^ 2 - 794 / 375 * a ^ 3) =
      (Real.exp a * √((1 - a / 5) / (1 + a / 5)) - e3 a * s3 a) * (1 + a ^ 2 / (1 + 3 * a)) +
      (e3 a * s3 a * (1 + a ^ 2 / (1 + 3 * a)) -
        (1 + 4 / 5 * a + 33 / 25 * a ^ 2 - 794 / 375 * a ^ 3)) := by intro a; ring
  simp only [htot]
  exact ((hprod.mul hcr).congr_right (fun a => by ring)).add hpoly

/-- `c₃ = 31/375 + 4/5 - 3 = -794/375`. -/
theorem muon_c3 : (31 / 375 : ℝ) + 4 / 5 - 3 = -794 / 375 := by norm_num


/-- The closed-return factor: `1 + α²/(1+3α) = 1 + α² − 3α³ + 9α⁴/(1+3α)` exactly, so `r₃ = −3`. -/
theorem closed_return_expansion (a : ℝ) (ha : 1 + 3 * a ≠ 0) :
    1 + a ^ 2 / (1 + 3 * a) = 1 + a ^ 2 - 3 * a ^ 3 + 9 * a ^ 4 / (1 + 3 * a) := by
  have ha' : 1 + a * 3 ≠ 0 := by rwa [mul_comm]
  field_simp; ring

/-- The fixed-action reading `√(1 + 2α²/(1+3α))` has the same cubic coefficient `−3`:
`(1 + α² − 3α³)² − (1 + 2α²/(1+3α)) = α⁴(27α³ − 9α² − 3α − 17)/(1+3α)`, of order `α⁴`. -/
theorem fixed_action_square (a : ℝ) (ha : 1 + 3 * a ≠ 0) :
    (1 + a ^ 2 - 3 * a ^ 3) ^ 2 - (1 + 2 * a ^ 2 / (1 + 3 * a)) =
      a ^ 4 * (27 * a ^ 3 - 9 * a ^ 2 - 3 * a - 17) / (1 + 3 * a) := by
  have ha' : 1 + a * 3 ≠ 0 := by rwa [mul_comm]
  field_simp; ring

/-- Size of a fourth-order term: on the window `137.035998 ≤ α⁻¹ ≤ 137.036`,
`(3/2)α³ ∈ (5.828·10⁻⁷, 5.830·10⁻⁷)`. -/
theorem c4_shift {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036) :
    5.828e-7 < 3 / 2 * (1 / A) ^ 3 ∧ 3 / 2 * (1 / A) ^ 3 < 5.830e-7 := by
  have hA : 0 < A := by linarith
  rw [div_pow, one_pow]
  constructor
  · rw [show (3 : ℝ) / 2 * (1 / A ^ 3) = 3 / (2 * A ^ 3) by field_simp,
      lt_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hA.le h2 3]
  · rw [show (3 : ℝ) / 2 * (1 / A ^ 3) = 3 / (2 * A ^ 3) by field_simp,
      div_lt_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 137.035998) h1 3]

end QEG.PaperIV.MuonCubic
