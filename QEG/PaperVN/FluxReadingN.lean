module

public import Mathlib

/-!
# Paper V, main Props. 13.6 and 13.7: transition radius and supernova offset

* `separation_norm`, `separation_inverse_mean`: two uniform points of a ball of radius `r` have
  separation density `3u²g_r(u)/r³` on `[0, 2r]`, `g_r(u) = 1 − 3u/(4r) + u³/(16r³)` (CITED: distance
  between two uniform points of a ball); it integrates to one and `E[1/u] = 6/(5r)`, so the homogeneous
  pair energy `½G M² E[1/u]` is the formation energy `(3/5)GM²/r` of Prop. 13.1 and both double integrals
  of the proof of Prop. 13.6 reduce to the single integrals of Eq. (v133ratio).
* `reading_location`: the flux reading is selected by exclusion. Of the six places where a Gauss-sphere
  normalization of a received flux could sit, five contradict an observation or the locality of the
  reading (the list of the text, each a CITED observation); one place is realized, because the offset is
  observed (CITED); hence it is the received flux.
* `offset_value`: `ΔM = (5/2) log₁₀(6/5) ∈ (0.1979, 0.1981)`.
* `ladder_value`: `H_DL = √(6/5) H_QEG`: `h_DL ∈ (0.73880, 0.73893)`, error `∈ (0.00280, 0.00283)`.
-/

@[expose] public section

open Real

namespace QEG.PaperVN.FluxReadingN

/-- The separation profile `g_r(u)`. -/
noncomputable def gr (r u : ℝ) : ℝ := 1 - 3 * u / (4 * r) + u ^ 3 / (16 * r ^ 3)

/-- **The separation density integrates to one.** -/
theorem separation_norm {r : ℝ} (hr : 0 < r) :
    ∫ u in (0 : ℝ)..(2 * r), 3 * u ^ 2 / r ^ 3 * gr r u = 1 := by
  have hr0 : r ≠ 0 := hr.ne'
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * r),
      HasDerivAt (fun u : ℝ => u ^ 3 / r ^ 3 - 9 * u ^ 4 / (16 * r ^ 4) + u ^ 6 / (32 * r ^ 6))
        (3 * x ^ 2 / r ^ 3 * gr r x) x := by
    intro x _
    have h := (((hasDerivAt_pow 3 x).div_const (r ^ 3)).sub
      (((hasDerivAt_pow 4 x).const_mul 9).div_const (16 * r ^ 4))).add
      ((hasDerivAt_pow 6 x).div_const (32 * r ^ 6))
    convert h using 1
    unfold gr; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · field_simp; ring
  · apply Continuous.intervalIntegrable; unfold gr; fun_prop

/-- **The mean inverse separation** is `6/(5r)`. -/
theorem separation_inverse_mean {r : ℝ} (hr : 0 < r) :
    ∫ u in (0 : ℝ)..(2 * r), 3 * u / r ^ 3 * gr r u = 6 / (5 * r) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hF : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * r),
      HasDerivAt (fun u : ℝ => 3 * u ^ 2 / (2 * r ^ 3) - 3 * u ^ 3 / (4 * r ^ 4) + 3 * u ^ 5 / (80 * r ^ 6))
        (3 * x / r ^ 3 * gr r x) x := by
    intro x _
    have h := ((((hasDerivAt_pow 2 x).const_mul 3).div_const (2 * r ^ 3)).sub
      (((hasDerivAt_pow 3 x).const_mul 3).div_const (4 * r ^ 4))).add
      (((hasDerivAt_pow 5 x).const_mul 3).div_const (80 * r ^ 6))
    convert h using 1
    unfold gr; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · field_simp; ring
  · apply Continuous.intervalIntegrable; unfold gr; fun_prop

/-- **The homogeneous pair energy is the formation energy**: `½ G M² E[1/u] = (3/5) G M²/r`. -/
theorem homogeneous_pair {G M r : ℝ} (hr : 0 < r) :
    1 / 2 * G * M ^ 2 * (∫ u in (0 : ℝ)..(2 * r), 3 * u / r ^ 3 * gr r u) = 3 / 5 * G * M ^ 2 / r := by
  rw [separation_inverse_mean hr]; field_simp; ring

/-- The places where a Gauss-sphere normalization of a received flux could sit (the list of the text). -/
inductive Place
  | localHubbleFlow | globalExpansion | stellarCalibrators | geometricAnchors
  | radiationEnergyOrAreaDistance | intrinsicLuminosity | receivedFlux
  deriving DecidableEq

/-- **The flux reading by exclusion.** If the reading sits at some place (the offset is observed,
CITED) and each place of the list other than the received flux contradicts an observation or the
locality of the reading (CITED observations of the text), the reading is in the received flux. -/
theorem reading_location (sits : Place → Prop) (hsome : ∃ p, sits p)
    (h1 : ¬ sits .localHubbleFlow) (h2 : ¬ sits .globalExpansion) (h3 : ¬ sits .stellarCalibrators)
    (h4 : ¬ sits .geometricAnchors) (h5 : ¬ sits .radiationEnergyOrAreaDistance)
    (h6 : ¬ sits .intrinsicLuminosity) : sits .receivedFlux := by
  obtain ⟨p, hp⟩ := hsome
  cases p <;> first | exact hp | exact absurd hp ‹_›

/-- `log(6/5) = −log(1 − 1/6)` to `10⁻⁷`. -/
theorem log_six_fifths : 0.1823215 < Real.log (6 / 5) ∧ Real.log (6 / 5) < 0.1823217 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(1 / 6 : ℝ)| < 1 by norm_num [abs_of_pos]) 9
  have e : Real.log (6 / 5) = -Real.log (1 - 1 / 6) := by
    rw [show (1 : ℝ) - 1 / 6 = (6 / 5)⁻¹ by norm_num, Real.log_inv]; ring
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [abs_of_pos] at h
  rw [abs_le] at h
  constructor <;> nlinarith [h.1, h.2]

/-- `log 10 = 3 log 2 − log(1 − 1/5)` to `10⁻⁷`. -/
theorem log_ten : 2.3025850 < Real.log 10 ∧ Real.log 10 < 2.3025852 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(1 / 5 : ℝ)| < 1 by norm_num [abs_of_pos]) 11
  have e : Real.log 10 = 3 * Real.log 2 - Real.log (1 - 1 / 5) := by
    rw [show (1 : ℝ) - 1 / 5 = 8 / 10 by norm_num, Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  rw [e]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [abs_of_pos] at h
  rw [abs_le] at h
  have l1 := Real.log_two_gt_d9; have l2 := Real.log_two_lt_d9
  constructor <;> nlinarith [h.1, h.2]

/-- **The supernova offset** `ΔM = (5/2) log₁₀(6/5) ∈ (0.1979, 0.1981)`. -/
theorem offset_value :
    0.1979 < 5 / 2 * Real.logb 10 (6 / 5) ∧ 5 / 2 * Real.logb 10 (6 / 5) < 0.1981 := by
  obtain ⟨a1, a2⟩ := log_six_fifths
  obtain ⟨b1, b2⟩ := log_ten
  unfold Real.logb
  constructor
  · rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]; nlinarith
  · rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith

/-- **The distance-ladder rate** `h_DL = √(6/5) h` and its error, for `h` and `δh` of Prop. 13.4. -/
theorem ladder_value {h dh : ℝ} (hh1 : 0.67444 < h) (hh2 : h < 0.67454)
    (hd1 : 0.00256 < dh) (hd2 : dh < 0.00258) :
    0.73880 < Real.sqrt (6 / 5) * h ∧ Real.sqrt (6 / 5) * h < 0.73893 ∧
      0.00280 < Real.sqrt (6 / 5) * dh ∧ Real.sqrt (6 / 5) * dh < 0.00283 := by
  have s1 : 1.095445 < Real.sqrt (6 / 5) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have s2 : Real.sqrt (6 / 5) < 1.095446 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end QEG.PaperVN.FluxReadingN
