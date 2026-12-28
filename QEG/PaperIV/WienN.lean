module

public import Mathlib

/-!
# Paper IV, Theorem 12.8: the Wien constant (neutral copy of the Wien part of `Numerics`)
-/

@[expose] public section

open Real Finset

namespace QEG.PaperIV.WienN


/-- Certified Taylor enclosure of `exp` on `[-1, 1]`. -/
lemma exp_enclosure {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ range n, y ^ m / m.factorial) - |y| ^ n * (n.succ / (n.factorial * n)) ≤ exp y ∧
    exp y ≤ (∑ m ∈ range n, y ^ m / m.factorial) + |y| ^ n * (n.succ / (n.factorial * n)) := by
  have := Real.exp_bound hy hn
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]


/-- `wienG x = 5(1 - e^{-x}) - x`. -/
noncomputable def wienG (x : ℝ) : ℝ := 5 * (1 - exp (-x)) - x

lemma wienG_pos_iff (y : ℝ) : 0 < wienG (5 - y) ↔ exp y < y / 5 * exp 1 ^ 5 := by
  unfold wienG
  have h5 : exp (-(5 - y)) = exp y / exp 1 ^ 5 := by
    rw [← Real.exp_natCast_mul, show -(5 - y) = y - (5:ℕ) * 1 by push_cast; ring, Real.exp_sub]
  rw [h5]
  have hp : 0 < exp 1 ^ 5 := by positivity
  constructor
  · intro h
    have : exp y / exp 1 ^ 5 < y / 5 := by linarith
    rwa [div_lt_iff₀ hp] at this
  · intro h
    have : exp y / exp 1 ^ 5 < y / 5 := by rwa [div_lt_iff₀ hp]
    linarith

lemma wienG_neg_iff (y : ℝ) : wienG (5 - y) < 0 ↔ y / 5 * exp 1 ^ 5 < exp y := by
  unfold wienG
  have h5 : exp (-(5 - y)) = exp y / exp 1 ^ 5 := by
    rw [← Real.exp_natCast_mul, show -(5 - y) = y - (5:ℕ) * 1 by push_cast; ring, Real.exp_sub]
  rw [h5]
  have hp : 0 < exp 1 ^ 5 := by positivity
  constructor
  · intro h
    have : y / 5 < exp y / exp 1 ^ 5 := by linarith
    rwa [lt_div_iff₀ hp] at this
  · intro h
    have : y / 5 < exp y / exp 1 ^ 5 := by rwa [lt_div_iff₀ hp]
    linarith

theorem wien_lower : 0 < wienG 4.965114 := by
  have e : (4.965114 : ℝ) = 5 - 0.034886 := by norm_num
  rw [e, wienG_pos_iff]
  have hy : |(0.034886 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := (exp_enclosure hy 6 (by norm_num)).2
  have he := Real.exp_one_gt_d9
  have he5 : (2.7182818283 : ℝ) ^ 5 < exp 1 ^ 5 := by gcongr
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.034886)] at h
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith

theorem wien_upper : wienG 4.965115 < 0 := by
  have e : (4.965115 : ℝ) = 5 - 0.034885 := by norm_num
  rw [e, wienG_neg_iff]
  have hy : |(0.034885 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h := (exp_enclosure hy 6 (by norm_num)).1
  have he := Real.exp_one_lt_d9
  have he5 : exp 1 ^ 5 < (2.7182818286 : ℝ) ^ 5 := by gcongr
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.034885)] at h
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
  norm_num at h
  nlinarith

lemma wienG_cont : Continuous wienG := by unfold wienG; fun_prop

/-- The nonzero stationarity equation has at most one positive root (strict concavity). -/
theorem wien_root_unique {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hgx : wienG x = 0)
    (hgy : wienG y = 0) : False := by
  unfold wienG at hgx hgy
  set s := x / y
  have hy : 0 < y := hx.trans hxy
  have hs0 : 0 < s := div_pos hx hy
  have hs1 : s < 1 := (div_lt_one hy).mpr hxy
  have hc := strictConvexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-y)) (by linarith)
    (show 0 < 1 - s by linarith) hs0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have hsx : s * -y = -x := by simp only [s]; field_simp
  rw [hsx] at hc
  have ex : exp (-x) = 1 - x / 5 := by linarith
  have ey : exp (-y) = 1 - y / 5 := by linarith
  rw [ex, ey] at hc
  have : s * y = x := by simp only [s]; field_simp
  nlinarith

/-- Wien's constant: the positive root `x_λ` of `5(1 - e^{-x}) = x` is unique and
`4.965114 < x_λ < 4.965115`. -/
theorem wien_constant : ∃! x : ℝ, 0 < x ∧ 5 * (1 - exp (-x)) = x ∧ 4.965114 < x ∧ x < 4.965115 := by
  have hivt := intermediate_value_Ioo' (show (4.965114 : ℝ) ≤ 4.965115 by norm_num)
    wienG_cont.continuousOn
  obtain ⟨x, hx, hx0⟩ := hivt ⟨wien_upper, wien_lower⟩
  have hxg : 5 * (1 - exp (-x)) = x := by unfold wienG at hx0; linarith
  refine ⟨x, ⟨by linarith [hx.1], hxg, hx.1, hx.2⟩, ?_⟩
  rintro z ⟨hz0, hz, -, -⟩
  have hgz : wienG z = 0 := by unfold wienG; linarith
  rcases lt_trichotomy z x with h | h | h
  · exact (wien_root_unique hz0 h hgz hx0).elim
  · exact h
  · exact (wien_root_unique (by linarith [hx.1]) h hx0 hgz).elim




end QEG.PaperIV.WienN
