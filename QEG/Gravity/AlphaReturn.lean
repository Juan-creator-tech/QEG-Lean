module

public import QEG.Gravity.LambdaChain

/-!
# Quantum gravity, tanda 21: the fine-structure return (Paper III chain)

Paper III closes the fine-structure invariant as the exact return of the primitive phase
coupling `z = α_prim = (1/16π) √(5/(12π))` through the canonical homogeneous vacuum:

  `α_ret⁻¹ = z⁻¹ - 1 + 2z / (1 + z q(ε_α))`,  `ε_α = 4π² (1 - e^{-z})`,
  `q(ε) = 1 + (86/9) R(ε)`,
  `R(ε) = [3/(2-ε) + 3/(2(2√2-ε)) + 1/(3(2√3-ε))] / [3/2 + 3/(4√2) + 1/(6√3)]`.

This file derives

* `renewal_sum`, `return_inverse`: the renewal series `Σ z (z r)ⁿ = z/(1 - z r)` and, with the
  spectral return `r = 1 - 2z/(1 + q z)`, the closed form of `α_ret⁻¹`;
* `history_load`: the instantaneous load `4π² z` accumulated with the history character
  `e^{-z t}` over the normalized depth is `4π² (1 - e^{-z})`;
* `seed_residue`: `z = 1/(16π √(4π σ_C))` with the bulk residue `σ_C = 3/5`;
* `moment_normalization`: `R(0) = 1`, `q(0) = 95/9`, `86/9 = (18 + 10/9)/2`;
* `alpha_window`: `137.035998 ≤ α_ret⁻¹ ≤ 137.036`, hence `7.2973·10⁻³ ≤ α_ret ≤ 7.2974·10⁻³`;
* `lambda_from_return`: the local quartic coupling at `α = α_ret` lies in
  `[2.3844, 2.3847]·10⁻⁴⁴`.
-/

@[expose] public section

namespace QEG.Gravity.Alpha

open Real

/-- **Renewal series.** One traversal of amplitude `z` with first-return scalar `r`, resummed
over all returns, gives `z / (1 - z r)`. -/
theorem renewal_sum (z r : ℝ) (h : |z * r| < 1) :
    HasSum (fun n : ℕ => z * (z * r) ^ n) (z / (1 - z * r)) := by
  have := (hasSum_geometric_of_abs_lt_one h).mul_left z
  simpa [div_eq_mul_inv] using this

/-- **Closed return.** With the spectral return `r = 1 - 2z/(1 + q z)`,
`(z/(1 - z r))⁻¹ = z⁻¹ - 1 + 2z/(1 + z q)`. -/
theorem return_inverse (z q : ℝ) (hz : 0 < z) (hq : 0 < 1 + z * q)
    (_hr : 0 < 1 - z * (1 - 2 * z / (1 + q * z))) :
    1 / (z / (1 - z * (1 - 2 * z / (1 + q * z)))) = 1 / z - 1 + 2 * z / (1 + z * q) := by
  have hq' : 1 + q * z = 1 + z * q := by ring
  rw [hq']
  field_simp
  ring

/-- **Finite-history load.** `∫₀¹ 4π² z e^{-z t} dt = 4π² (1 - e^{-z})`. -/
theorem history_load (z : ℝ) :
    ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t) = 4 * π ^ 2 * (1 - Real.exp (-z)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -(4 * π ^ 2) * Real.exp (-z * t))
        (4 * π ^ 2 * z * Real.exp (-z * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => -z * t) (-z) t := by
      simpa using (hasDerivAt_id t).const_mul (-z)
    have h2 := (h1.exp).const_mul (-(4 * π ^ 2))
    convert h2 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp; ring
  · apply Continuous.intervalIntegrable; fun_prop

/-- **Storage seed.** `(1/16π) √(5/(12π)) = 1/(16π √(4π σ_C))` with `σ_C = 3/5`. -/
theorem seed_residue :
    1 / (16 * π) * √(5 / (12 * π)) = 1 / (16 * π * √(4 * π * (3 / 5))) := by
  have hπ : 0 < π := pi_pos
  have h1 : (5 / (12 * π)) = 1 / (4 * π * (3 / 5)) := by field_simp; ring
  rw [h1, one_div (4 * π * (3 / 5)), Real.sqrt_inv]
  field_simp

/-- **Moment normalization.** `R(0) = 1`, so `q(0) = 95/9`; and `86/9 = (18 + 10/9)/2`. -/
theorem moment_normalization :
    (3 / (2 - 0) + 3 / (2 * (2 * √2 - 0)) + 1 / (3 * (2 * √3 - 0))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) = 1 ∧
    1 + 86 / 9 * 1 = (95 : ℝ) / 9 ∧ (86 : ℝ) / 9 = (18 + 10 / 9) / 2 := by
  have h2 : 0 < √2 := by positivity
  have h3 : 0 < √3 := by positivity
  refine ⟨?_, by norm_num, by norm_num⟩
  have hD : 0 < 3 / 2 + 3 / (4 * √2) + 1 / (6 * √3) := by positivity
  rw [div_eq_one_iff_eq hD.ne']
  simp only [sub_zero]
  field_simp
  ring

/-- **The fine-structure return.** With `z = (1/16π)√(5/(12π))`, `ε = 4π²(1 - e^{-z})`,
`q = 1 + (86/9) R(ε)` and `a = z⁻¹ - 1 + 2z/(1 + z q)`, one has
`137.035998 ≤ a ≤ 137.036` and `7.2973·10⁻³ ≤ 1/a ≤ 7.2974·10⁻³`. -/
theorem alpha_window (z ε q a : ℝ) (hz : z = 1 / (16 * π) * √(5 / (12 * π)))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3))))
    (ha : a = 1 / z - 1 + 2 * z / (1 + z * q)) :
    137.035998 ≤ a ∧ a ≤ 137.036 ∧ 7.2973e-3 ≤ 1 / a ∧ 1 / a ≤ 7.2974e-3 := by
  have hp1 : 3.1415926535 < π := by linarith [Real.pi_gt_d20]
  have hp2 : π < 3.1415926536 := by linarith [Real.pi_lt_d20]
  have hπ : 0 < π := pi_pos
  set s := √(5 / (12 * π)) with hs
  have hs1 : 0.3641828101 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hs2 : s ≤ 0.3641828103 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs0 : 0 < s := by linarith
  have hz' : z = s / (16 * π) := by rw [hz]; ring
  have hz1 : 0.0072451868 ≤ z := by
    rw [hz', le_div_iff₀ (by positivity)]; nlinarith
  have hz2 : z ≤ 0.0072451869 := by
    rw [hz', div_le_iff₀ (by positivity)]; nlinarith
  have hz0 : 0 < z := by linarith
  -- `1/z`
  have hiz : 1 / z = 16 * π / s := by rw [hz']; field_simp
  have hiz1 : 138.0226661 ≤ 1 / z := by
    rw [hiz, le_div_iff₀ hs0]; nlinarith
  have hiz2 : 1 / z ≤ 138.0226663 := by
    rw [hiz, div_le_iff₀ hs0]; nlinarith
  -- the load
  set w := 1 - Real.exp (-z) with hw
  have hw2 : w ≤ z := by have := Real.add_one_le_exp (-z); simp only [hw]; linarith
  have hw1 : z ≤ w * (1 + z) := by
    have h1 := Real.add_one_le_exp z
    have h2 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-z) := Real.exp_pos _
    simp only [hw]; nlinarith
  have hw1' : 0.007193 ≤ w := by nlinarith
  have hε1 : 0.2839 ≤ ε := by
    rw [hε]
    have : 3.1415926535 ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hp1.le 2
    nlinarith
  have hε2 : ε ≤ 0.2861 := by
    rw [hε]
    have : π ^ 2 ≤ 3.1415926536 ^ 2 := pow_le_pow_left₀ hπ.le hp2.le 2
    have hw0 : 0 ≤ w := by linarith
    nlinarith
  -- square roots
  have r2a : 1.41421356 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r2b : √2 ≤ 1.41421357 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have r3a : 1.73205080 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r3b : √3 ≤ 1.73205081 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  -- the three terms of the numerator and the denominator
  have t1a : 1.748149 ≤ 3 / (2 - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  have t1b : 3 / (2 - ε) ≤ 1.750394 := by rw [div_le_iff₀ (by linarith)]; linarith
  have t2a : 0.5895 ≤ 3 / (2 * (2 * √2 - ε)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have t2b : 3 / (2 * (2 * √2 - ε)) ≤ 0.590011 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have t3a : 0.104815 ≤ 1 / (3 * (2 * √3 - ε)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have t3b : 1 / (3 * (2 * √3 - ε)) ≤ 0.104888 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have d2a : 3 / (4 * 1.41421357) ≤ 3 / (4 * √2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
  have d2b : 3 / (4 * √2) ≤ 3 / (4 * 1.41421356) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have d3a : 1 / (6 * 1.73205081) ≤ 1 / (6 * √3) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
  have d3b : 1 / (6 * √3) ≤ 1 / (6 * 1.73205080) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  set N := 3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε)) with hN
  set D := 3 / 2 + 3 / (4 * √2) + 1 / (6 * √3) with hD
  have hDa : 2.126555 ≤ D := by
    have : (2.126555 : ℝ) ≤ 3 / 2 + 3 / (4 * 1.41421357) + 1 / (6 * 1.73205081) := by norm_num
    linarith
  have hDb : D ≤ 2.126556 := by
    have : 3 / 2 + 3 / (4 * 1.41421356) + 1 / (6 * 1.73205080) ≤ (2.126556 : ℝ) := by norm_num
    linarith
  have hD0 : 0 < D := by linarith
  have hND1 : 1.14855 ≤ N / D := by rw [le_div_iff₀ hD0]; linarith
  have hND2 : N / D ≤ 1.14989 := by rw [div_le_iff₀ hD0]; linarith
  have hq1 : 11.975 ≤ q := by rw [hq]; linarith
  have hq2 : q ≤ 11.988 := by rw [hq]; linarith
  -- the returned term
  have hzq1 : z * q ≤ 0.0072451869 * 11.988 := by
    have := mul_le_mul hz2 hq2 (by linarith) (by norm_num); linarith
  have hzq2 : 0.0072451868 * 11.975 ≤ z * q := by
    have := mul_le_mul hz1 hq1 (by norm_num) hz0.le; linarith
  have hden : 0 < 1 + z * q := by linarith
  have hT1 : 0.0133323 ≤ 2 * z / (1 + z * q) := by
    rw [le_div_iff₀ hden]; linarith only [hz1, hzq1]
  have hT2 : 2 * z / (1 + z * q) ≤ 0.0133336 := by
    rw [div_le_iff₀ hden]; linarith only [hz2, hzq2]
  have ha1 : 137.035998 ≤ a := by rw [ha]; linarith only [hiz1, hT1]
  have ha2 : a ≤ 137.036 := by rw [ha]; linarith only [hiz2, hT2]
  have ha0 : 0 < a := by linarith only [ha1]
  refine ⟨ha1, ha2, ?_, ?_⟩
  · rw [le_div_iff₀ ha0]; linarith only [ha2]
  · rw [div_le_iff₀ ha0]; linarith only [ha1]

/-- **Quartic coupling at the returned fine-structure invariant.** -/
theorem lambda_from_return (α : ℝ) (h1 : 7.2973e-3 ≤ α) (h2 : α ≤ 7.2974e-3) :
    2.3844e-44 ≤ 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2)
      ≤ 2.3847e-44 :=
  LambdaChain.lambda_range α (by linarith) (by linarith)

end QEG.Gravity.Alpha
