module

public import Mathlib

/-!
# Neutral mathematics used by Paper III

Pure mathematics, with no dependence on the old layers (`QEG.Gravity`, `QEG.Principle`):
* `wt`, `walsh`, `flipAt`, `walsh_eigen`: weight and Walsh character on `{0,1}³` (moved from `QEG.Gravity.AlphaStructure`);
* `uniform_minimizer`, `shell_assembly`, `alpha_window`, `atlas_sum`, `bubble_ratio`, `renewal_sum`, `return_inverse` (from `QEG.Gravity.AlphaStructure`, `AlphaReturn`),
  `cayley_transfer`, `cayley_readout` (from `QEG.Gravity.CayleyReturn`);
* `quarter_orbit_jacobi` (moved from `PaperIII/ClosureAssembly`);
* `invariant_counting_form`, `record_entropy` (Lemma 9.5, moved from `PaperIII/RecordsBorn`).
-/

@[expose] public section

namespace QEG.Gravity.Alpha

open Finset

/-- Weight of a binary string of `{0,1}³`. -/
def wt (σ : Fin 3 → Bool) : ℕ := ∑ i, if σ i then 1 else 0

/-- Walsh character `w_σ(c) = ∏ᵢ (-1)^{σᵢ cᵢ}` (unnormalized). -/
def walsh (σ c : Fin 3 → Bool) : ℝ := ∏ i, if σ i && c i then -1 else 1

/-- Flip of the `i`-th endpoint. -/
def flipAt (c : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool := Function.update c i (!c i)

/-- **Primitive spectrum.** The three odd projectors `(P_{-,i} f)(c) = (f(c) - f(cⁱ))/2` add up
to `|σ|` on the character `w_σ`. -/
theorem walsh_eigen (σ c : Fin 3 → Bool) :
    ∑ i, (walsh σ c - walsh σ (flipAt c i)) / 2 = (wt σ : ℝ) * walsh σ c := by
  simp only [walsh, flipAt, wt, Fin.sum_univ_three, Fin.prod_univ_three, Function.update_apply]
  simp
  generalize σ 0 = a0, σ 1 = a1, σ 2 = a2, c 0 = b0, c 1 = b1, c 2 = b2
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> norm_num

open Real MeasureTheory

/-- **Bubble over the atlas.** Summing `f(|σ|)` over the seven eliminated characters gives
`3 f(1) + 3 f(2) + f(3)`. -/
theorem atlas_sum (f : ℕ → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0), f (wt σ) = 3 * f 1 + 3 * f 2 + f 3 := by
  rw [Finset.sum_comp f wt]
  have himg : (univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).image wt = {1, 2, 3} := by
    decide
  have c1 : ((univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).filter (fun σ => wt σ = 1)).card
      = 3 := by decide
  have c2 : ((univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).filter (fun σ => wt σ = 2)).card
      = 3 := by decide
  have c3 : ((univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).filter (fun σ => wt σ = 3)).card
      = 1 := by decide
  rw [himg, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    c1, c2, c3]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

/-- **Energy-dependent bubble ratio.** With frequencies `ω_σ = √|σ|`, the bubble
`Σ_{σ≠0} 1/(ω_σ²(2ω_σ - ε))`, normalized by its zero-energy value, is the ratio `R(ε)` of
`alpha_window`. -/
theorem bubble_ratio (ε : ℝ) :
    (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
        1 / ((wt σ : ℝ) * (2 * √(wt σ) - ε))) /
      (∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0),
        1 / ((wt σ : ℝ) * (2 * √(wt σ) - 0)))
    = (3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)) := by
  rw [atlas_sum (fun k => 1 / ((k : ℝ) * (2 * √(k : ℝ) - ε))),
    atlas_sum (fun k => 1 / ((k : ℝ) * (2 * √(k : ℝ) - 0)))]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.sqrt_one, sub_zero, one_mul]
  congr 1
  · ring
  · have h2 : 0 < √2 := by positivity
    have h3 : 0 < √3 := by positivity
    field_simp
    ring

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

/-- **Homogeneous order-zero profile.** On a finite measure space of total volume `V > 0`, a
square-integrable profile of total weight `Q` satisfies `∫ρ² = Q²/V + ∫(ρ - Q/V)²`. -/
theorem uniform_minimizer {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ρ : X → ℝ) (hρ : Integrable ρ μ) (hρ2 : Integrable (fun x => ρ x ^ 2) μ)
    (V Q : ℝ) (hV : V = μ.real Set.univ) (hV0 : 0 < V) (hQ : ∫ x, ρ x ∂μ = Q) :
    ∫ x, ρ x ^ 2 ∂μ = Q ^ 2 / V + ∫ x, (ρ x - Q / V) ^ 2 ∂μ := by
  have hexp : ∀ x, (ρ x - Q / V) ^ 2 = ρ x ^ 2 - 2 * (Q / V) * ρ x + (Q / V) ^ 2 :=
    fun x => by ring
  simp_rw [hexp]
  have h1 : Integrable (fun x => ρ x ^ 2 - 2 * (Q / V) * ρ x) μ := hρ2.sub (hρ.const_mul _)
  have h2 : Integrable (fun x => 2 * (Q / V) * ρ x) μ := hρ.const_mul _
  rw [integral_add h1 (integrable_const _), integral_sub hρ2 h2, integral_const_mul, hQ,
    integral_const, smul_eq_mul, ← hV]
  field_simp
  ring

/-- **Spherical capacitance residue.** The shell-assembly work of the homogeneous ball,
`∫₀ᴿ Q(r)/(4πκ r) dQ(r)` with `Q(r) = Q (r/R)³`, is `(3/5) Q²/(4πκR)`. -/
theorem shell_assembly (Q R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) :
    ∫ r in (0 : ℝ)..R, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
      = 3 / 5 * (Q ^ 2 / (4 * π * κ * R)) := by
  have hπ : 0 < π := pi_pos
  have hpt : ∀ r : ℝ, Q * (r / R) ^ 3 / (4 * π * κ * r) * (3 * Q * r ^ 2 / R ^ 3)
      = 3 * Q ^ 2 / (4 * π * κ * R ^ 6) * r ^ 4 := by
    intro r
    by_cases h : r = 0
    · subst h; simp
    · field_simp; try ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, integral_pow]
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

end QEG.Gravity.Alpha

namespace QEG.Gravity.Cayley

open Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- **Cayley transfer of a rank-one positive generator.** With `Σ x = ⟨u, x⟩ u` and
`C x = x - (2z/(1 + z⟨u,u⟩)) ⟨u, x⟩ u`, one has `C (x + z Σ x) = x - z Σ x`; and `x + z Σ x = 0`
forces `x = 0` for `z ≥ 0`. -/
theorem cayley_transfer (u x : E) (z : ℝ) (hz : 0 ≤ z) :
    let s := 2 * z / (1 + z * ⟪u, u⟫)
    let y := x + (z * ⟪u, x⟫) • u
    (y - (s * ⟪u, y⟫) • u = x - (z * ⟪u, x⟫) • u) ∧ (y = 0 → x = 0) := by
  intro s y
  have huu : 0 ≤ ⟪u, u⟫ := real_inner_self_nonneg
  have hd : 0 < 1 + z * ⟪u, u⟫ := by positivity
  have hy : ⟪u, y⟫ = ⟪u, x⟫ * (1 + z * ⟪u, u⟫) := by
    simp only [y, inner_add_right, inner_smul_right]; ring
  constructor
  · have hs : s * ⟪u, y⟫ = 2 * z * ⟪u, x⟫ := by
      rw [hy]; simp only [s]; field_simp
    rw [hs]
    simp only [y]
    rw [show (2 * z * ⟪u, x⟫) = z * ⟪u, x⟫ + z * ⟪u, x⟫ by ring, add_smul]
    abel
  · intro h0
    have h1 : ⟪u, y⟫ = 0 := by rw [h0, inner_zero_right]
    rw [hy] at h1
    have ha : ⟪u, x⟫ = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    have : y = x := by simp only [y, ha, mul_zero, zero_smul, add_zero]
    rw [← this]; exact h0

/-- **Spectral return.** Read on the retained trace `b` (`⟨b,b⟩ = 1`), the Cayley transfer of the
enlarged generator `u = b + w`, `w ⟂ b`, `q = ⟨u,u⟩`, is `1 - 2z/(1 + qz)`. -/
theorem cayley_readout (b w : E) (z : ℝ) (hb : ⟪b, b⟫ = 1) (hbw : ⟪b, w⟫ = 0) :
    let u := b + w
    let q := ⟪u, u⟫
    ⟪b, b - (2 * z / (1 + z * q) * ⟪u, b⟫) • u⟫ = 1 - 2 * z / (1 + q * z) ∧
      q = 1 + ⟪w, w⟫ := by
  intro u q
  have hwb : ⟪w, b⟫ = 0 := by rw [real_inner_comm]; exact hbw
  have hub : ⟪u, b⟫ = 1 := by simp only [u, inner_add_left, hb, hwb, add_zero]
  have hbu : ⟪b, u⟫ = 1 := by simp only [u, inner_add_right, hb, hbw, add_zero]
  have hq : q = 1 + ⟪w, w⟫ := by
    simp only [q, u, inner_add_left, inner_add_right, hb, hbw, hwb]; ring
  refine ⟨?_, hq⟩
  rw [inner_sub_right, inner_smul_right, hb, hub, hbu, mul_one, mul_one, mul_comm z q]

end QEG.Gravity.Cayley

namespace QEG.PaperIII

open Filter Topology Finset

/-- The quarter-orbit Jacobi factor `Υ(x) = x/sin x` at the quarter turn is `π/2`, and the Wallis
product `∏ 4n²/(4n² - 1)` converges to the same value. -/

theorem invariant_counting_form (f : ℝ → ℝ) (hinv : ∀ a Ω, 0 < a → 0 < Ω → f (a * Ω) * a = f Ω)
    (h1 : f 1 = 1) : ∀ Ω, 0 < Ω → f Ω = 1 / Ω := by
  intro Ω hΩ
  have := hinv Ω 1 hΩ one_pos
  rw [mul_one, h1] at this
  field_simp; linarith

theorem record_entropy (Ω Ω₁ Ω₂ k m₁ mR a : ℝ) (hΩ : 1 ≤ Ω) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂)
    (hk : 0 < k) (hm : 0 < m₁) (hmR : m₁ ≤ mR) :
    ∫ x in (1 : ℝ)..Ω, 1 / x = Real.log Ω ∧
      Real.log (Ω₁ * Ω₂) = Real.log Ω₁ + Real.log Ω₂ ∧
      (k * mR) / (k * m₁) = mR / m₁ ∧ 1 ≤ mR / m₁ ∧
      (1 < Ω → a ≠ 1 → Ω ^ a ≠ Ω) := by
  have hΩp : 0 < Ω := by linarith
  refine ⟨?_, Real.log_mul hΩ₁.ne' hΩ₂.ne', by field_simp, ?_, fun h ha => ?_⟩
  · rw [integral_one_div_of_pos one_pos hΩp, div_one]
  · rw [le_div_iff₀ hm]; linarith
  · intro heq
    have := congrArg Real.log heq
    rw [Real.log_rpow hΩp] at this
    have hl : 0 < Real.log Ω := Real.log_pos h
    exact ha (by nlinarith [mul_right_cancel₀ hl.ne' (this.trans (one_mul _).symm)])

theorem quarter_orbit_jacobi :
    (Real.pi / 2) / Real.sin (Real.pi / 2) = Real.pi / 2 ∧
      Tendsto (fun k => ∏ i ∈ range k, 4 * ((i : ℝ) + 1) ^ 2 / (4 * ((i : ℝ) + 1) ^ 2 - 1))
        atTop (𝓝 ((Real.pi / 2) / Real.sin (Real.pi / 2))) := by
  have hs : (Real.pi / 2) / Real.sin (Real.pi / 2) = Real.pi / 2 := by
    rw [Real.sin_pi_div_two, div_one]
  refine ⟨hs, ?_⟩
  rw [hs]
  convert Real.tendsto_prod_pi_div_two using 1
  funext k
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (0 : ℝ) < 2 * i + 1 := by positivity
  have h2 : (0 : ℝ) < 2 * i + 3 := by positivity
  have h3 : (4 * ((i : ℝ) + 1) ^ 2 - 1) = (2 * i + 1) * (2 * i + 3) := by ring
  rw [h3]
  field_simp
  ring

end QEG.PaperIII
