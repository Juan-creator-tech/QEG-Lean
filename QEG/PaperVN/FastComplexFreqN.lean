module

public import QEG.PaperVN.FastComplexREN

/-!
# Frequencies and amplitudes at complex masses (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», seventh part)

A mode with squared frequency `a = S + M(μ)` has, at complex masses, `Re a ≥ a₀ > 0` and a small imaginary part. Its
frequency and amplitude continue holomorphically by the principal branch,
`ω = exp(½ log a)`, `σ = 2^{-1/2} exp(−¼ log a)`. Relative to the real part `a₀`, the amplitude is `κσ(a₀)` with
`κ = exp(−¼(log a − log a₀))`:

* `abs_arg_le`: `|arg a| ≤ |Im a|/Re a`;
* `omegaC_re`: `Re ω ≥ √(Re a)(1 − (arg a)²/8)`;
* `kappa`, `kappa_re_pos`, `kappa_im_le`, `kappa_norm_le`: `Re κ > 0`, `|Im κ| ≤ (|arg a|/2) Re κ`, `|κ| ≤ 1`;
* `omegaC_ofReal`, `kappa_ofReal`: at real `a` the frequency is `√a` and `κ = 1`.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexFreq

open Complex

/-- the frequency of a mode with complex squared frequency `a` -/
noncomputable def omegaC (a : ℂ) : ℂ := exp (log a / 2)

/-- the amplitude relative to the real part: `κ = exp(−¼(log a − log Re a))` -/
noncomputable def kappa (a : ℂ) : ℂ := exp (-(log a - log (a.re : ℂ)) / 4)

theorem abs_arg_le {a : ℂ} (ha : 0 < a.re) : |arg a| ≤ |a.im| / a.re := by
  have hlt : |arg a| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have ht := tan_arg a
  rcases le_total 0 (arg a) with h | h
  · rw [abs_of_nonneg h]
    have h2 : arg a < Real.pi / 2 := by rw [abs_of_nonneg h] at hlt; exact hlt
    calc arg a ≤ Real.tan (arg a) := Real.le_tan h h2
      _ = a.im / a.re := ht
      _ ≤ |a.im| / a.re := div_le_div_of_nonneg_right (le_abs_self _) ha.le
  · rw [abs_of_nonpos h]
    have h2 : -arg a < Real.pi / 2 := by rw [abs_of_nonpos h] at hlt; exact hlt
    have := Real.le_tan (neg_nonneg.mpr h) h2
    rw [Real.tan_neg, ht] at this
    calc -arg a ≤ -(a.im / a.re) := this
      _ = -a.im / a.re := by ring
      _ ≤ |a.im| / a.re := div_le_div_of_nonneg_right (neg_le_abs _) ha.le

theorem norm_ge_re {a : ℂ} (ha : 0 < a.re) : a.re ≤ ‖a‖ := (le_abs_self _).trans (abs_re_le_norm a)

/-- **The real part of the complex frequency.** -/
theorem omegaC_re {a : ℂ} (ha : 0 < a.re) :
    Real.sqrt a.re * (1 - arg a ^ 2 / 8) ≤ (omegaC a).re := by
  unfold omegaC
  rw [exp_re]
  have hre : (log a / 2).re = Real.log ‖a‖ / 2 := by
    rw [div_ofNat_re, log_re]
  have him : (log a / 2).im = arg a / 2 := by rw [div_ofNat_im, log_im]
  rw [hre, him]
  have hn : 0 < ‖a‖ := lt_of_lt_of_le ha (norm_ge_re ha)
  have hs : Real.exp (Real.log ‖a‖ / 2) = Real.sqrt ‖a‖ := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_log hn, ← Real.exp_mul, Real.log_exp]; ring_nf
  rw [hs]
  have h1 : Real.sqrt a.re ≤ Real.sqrt ‖a‖ := Real.sqrt_le_sqrt (norm_ge_re ha)
  have h2 : 1 - arg a ^ 2 / 8 ≤ Real.cos (arg a / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := arg a / 2); nlinarith
  rcases le_total 0 (1 - arg a ^ 2 / 8) with h | h
  · exact mul_le_mul h1 h2 h (Real.sqrt_nonneg _)
  · calc Real.sqrt a.re * (1 - arg a ^ 2 / 8) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h
      _ ≤ Real.sqrt ‖a‖ * Real.cos (arg a / 2) := by
          refine mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
          · have := neg_pi_lt_arg a; linarith [Real.pi_pos]
          · have := arg_le_pi a; linarith [Real.pi_pos]

/-- the two parts of `κ` -/
theorem kappa_parts {a : ℂ} (ha : 0 < a.re) :
    (kappa a).re = Real.exp (-(Real.log ‖a‖ - Real.log a.re) / 4) * Real.cos (-arg a / 4) ∧
      (kappa a).im = Real.exp (-(Real.log ‖a‖ - Real.log a.re) / 4) * Real.sin (-arg a / 4) := by
  have hl : log (a.re : ℂ) = (Real.log a.re : ℂ) := (ofReal_log ha.le).symm
  have hre : (-(log a - log (a.re : ℂ)) / 4).re = -(Real.log ‖a‖ - Real.log a.re) / 4 := by
    rw [hl, div_ofNat_re, neg_re, sub_re, log_re, ofReal_re]
  have him : (-(log a - log (a.re : ℂ)) / 4).im = -arg a / 4 := by
    rw [hl, div_ofNat_im, neg_im, sub_im, log_im, ofReal_im, sub_zero]
  unfold kappa
  rw [exp_re, exp_im, hre, him]
  exact ⟨rfl, rfl⟩

theorem kappa_re_pos {a : ℂ} (ha : 0 < a.re) : 0 < (kappa a).re := by
  rw [(kappa_parts ha).1]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := arg_le_pi a; linarith [Real.pi_pos]
  · have := neg_pi_lt_arg a; linarith [Real.pi_pos]

/-- **The imaginary part of `κ` is small relative to its real part.** For `|arg a| ≤ 1`:
`|Im κ| ≤ (|arg a|/2) Re κ`. -/
theorem kappa_im_le {a : ℂ} (ha : 0 < a.re) (harg : |arg a| ≤ 1) :
    |(kappa a).im| ≤ |arg a| / 2 * (kappa a).re := by
  obtain ⟨hr, hi⟩ := kappa_parts ha
  rw [hr, hi]
  set e := Real.exp (-(Real.log ‖a‖ - Real.log a.re) / 4)
  have he : 0 < e := Real.exp_pos _
  have hs : |Real.sin (-arg a / 4)| ≤ |arg a| / 4 := by
    refine Real.abs_sin_le_abs.trans (le_of_eq ?_)
    rw [abs_div, abs_neg]; norm_num
  have hc : 1 / 2 ≤ Real.cos (-arg a / 4) := by
    have := Real.one_sub_sq_div_two_le_cos (x := -arg a / 4)
    have h2 : (-arg a / 4) ^ 2 ≤ 1 / 16 := by
      rw [div_pow, neg_sq]
      have : arg a ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (arg a)]
      linarith
    linarith
  rw [abs_mul, abs_of_pos he]
  have hA := abs_nonneg (arg a)
  calc e * |Real.sin (-arg a / 4)| ≤ e * (|arg a| / 4) := mul_le_mul_of_nonneg_left hs he.le
    _ = |arg a| / 2 * (e * (1 / 2)) := by ring
    _ ≤ |arg a| / 2 * (e * Real.cos (-arg a / 4)) := by gcongr

/-- `|κ| ≤ 1` -/
theorem kappa_norm_le {a : ℂ} (ha : 0 < a.re) : ‖kappa a‖ ≤ 1 := by
  unfold kappa
  rw [norm_exp]
  have hl : log (a.re : ℂ) = (Real.log a.re : ℂ) := (ofReal_log ha.le).symm
  rw [hl, div_ofNat_re, neg_re, sub_re, log_re, ofReal_re, Real.exp_le_one_iff]
  have : Real.log a.re ≤ Real.log ‖a‖ := Real.log_le_log ha (norm_ge_re ha)
  linarith

theorem abs_kappa_re_le {a : ℂ} (ha : 0 < a.re) : |(kappa a).re| ≤ 1 :=
  (abs_re_le_norm _).trans (kappa_norm_le ha)

/-- at real `a > 0` the frequency is `√a` -/
theorem omegaC_ofReal {a : ℝ} (ha : 0 < a) : omegaC (a : ℂ) = (Real.sqrt a : ℂ) := by
  unfold omegaC
  rw [← ofReal_log ha.le, show ((Real.log a : ℂ) / 2) = ((Real.log a / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_exp]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ha]; ring_nf

/-- at real `a > 0`, `κ = 1` -/
theorem kappa_ofReal {a : ℝ} (ha : 0 < a) : kappa (a : ℂ) = 1 := by
  unfold kappa; simp

end QEG.PaperVN.FastComplexFreq
