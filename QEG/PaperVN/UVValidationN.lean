module

public import QEG.PaperVN.UniformAttractionN
public import QEG.PaperIII.NeutralMath
public import QEG.N.Gravity.RemainderTransfer

/-!
# UV validation of the scalar remainder (Paper V, Supplement, Prop. S1.45)

At the first step of the carrier orbit (source ray `u₀ = (9γ₄, 6γ₄, γ₄)`, `U₀ = 9γ₄`, the step realized by the fast
block, Lemma S1.44):

* `eta3_bound`: the trace component of the analytic remainder of degree at least three obeys
  `|R^{(3)}_ττ| ≤ U₀η₃` with `η₃ = 6.4·10¹⁷γ₄³/U₀ < 2·10⁻¹⁷⁴`;
* `q_shift_bound`: it shifts the Cayley generator `q = 1 + δ₂/2` (`δ₂` normalized by `𝒥_τ(0)U₀²`) by at most
  `η₃/(𝒥_τ(0)U₀) < 5.2·10⁻⁷⁸` (`moment_shift`, `shell_massless`);
* `alpha_shift_bound`: with the closed return `α⁻¹ = z⁻¹ − 1 + 2z/(1 + zq)` at the carrier values of `z`, `q`
  (`alpha_window`), the inverse coupling moves by at most `2z²|δq|/((1 + zq)(1 + zq')) < 4.8·10⁻⁸²`
  (`return_shift`).
-/

@[expose] public section

namespace QEG.PaperVN.UVValidation

open QEG.PaperVN.EtaRemainder QEG.N.Gravity.Shell

/-- **`|R^{(3)}_ττ| ≤ U₀η₃`, `η₃ < 2·10⁻¹⁷⁴`** at a step realized by the fast block at the source scale. -/
theorem eta3_bound {γ : ℝ} (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96) (u v : Fin 3 → ℝ) (μτ μS : ℝ)
    (hμ : -(1 / 10 ^ 80) ≤ min μτ μS) (h : StepRealization γ u v μτ μS) :
    |rem u v μτ μS 0| ≤ 9 * γ * (6.4e17 * γ ^ 3 / (9 * γ)) ∧ 6.4e17 * γ ^ 3 / (9 * γ) < 2e-174 := by
  have hγ0 : 0 < γ := by linarith
  have hb := step_bound γ hγ0.le hγ2 u v μτ μS hμ h 0
  refine ⟨by rw [mul_div_cancel₀ _ (by positivity)]; exact hb, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have : γ ^ 2 ≤ 5.228e-96 ^ 2 := pow_le_pow_left₀ hγ0.le hγ2 2
  nlinarith [pow_pos hγ0 3]

theorem shell_tau_zero : 0.0664 ≤ shell 0 0 ∧ shell 0 0 ≤ 0.0665 := by
  rw [shell_massless]
  have h2 : (1.41421356 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2' : Real.sqrt 2 ≤ 1.41421357 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 : (1.7320508 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h3' : Real.sqrt 3 ≤ 1.7320509 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have a1 : 2.8284271 ≤ Real.sqrt 2 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) h2 3]
  have a2 : Real.sqrt 2 ^ 3 ≤ 2.8284272 := by nlinarith [pow_le_pow_left₀ (by positivity) h2' 3]
  have b1 : 5.1961523 ≤ Real.sqrt 3 ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) h3 3]
  have b2 : Real.sqrt 3 ^ 3 ≤ 5.1961533 := by nlinarith [pow_le_pow_left₀ (by positivity) h3' 3]
  have c1 : 3 / (2 * 2.8284272) ≤ 3 / (2 * Real.sqrt 2 ^ 3) := by gcongr
  have c2 : 3 / (2 * Real.sqrt 2 ^ 3) ≤ 3 / (2 * 2.8284271) := by gcongr
  have d1 : 1 / (2 * 5.1961533) ≤ 1 / (2 * Real.sqrt 3 ^ 3) := by gcongr
  have d2 : 1 / (2 * Real.sqrt 3 ^ 3) ≤ 1 / (2 * 5.1961523) := by gcongr
  constructor
  · rw [le_div_iff₀ (by norm_num)]; norm_num at c1 d1 ⊢; linarith
  · rw [div_le_iff₀ (by norm_num)]; norm_num at c2 d2 ⊢; linarith

/-- **The shift of `q`**: `|δq| = |R|/(2𝒥_τ(0)U₀²) ≤ η₃/(𝒥_τ(0)U₀) < 5.2·10⁻⁷⁸`. -/
theorem q_shift_bound {γ R : ℝ} (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96)
    (hR : |R| ≤ 9 * γ * (6.4e17 * γ ^ 3 / (9 * γ))) :
    |R| / (2 * shell 0 0 * (9 * γ) ^ 2) ≤ (6.4e17 * γ ^ 3 / (9 * γ)) / (shell 0 0 * (9 * γ)) ∧
      (6.4e17 * γ ^ 3 / (9 * γ)) / (shell 0 0 * (9 * γ)) < 5.2e-78 := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨j1, j2⟩ := shell_tau_zero
  have hJ : 0 < shell 0 0 := by linarith
  set η := 6.4e17 * γ ^ 3 / (9 * γ)
  have hη : η = 6.4e17 * γ ^ 2 / 9 := by simp only [η]; field_simp
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 ≤ |R| := abs_nonneg _
    have : |R| * (shell 0 0 * (9 * γ)) ≤ 9 * γ * η * (shell 0 0 * (9 * γ)) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    nlinarith [mul_pos hJ hγ0]
  · rw [hη, div_lt_iff₀ (by positivity)]
    have : γ ^ 2 ≤ 5.228e-96 * γ := by nlinarith
    nlinarith [mul_pos hJ hγ0]

/-- **The shift of the inverse coupling** `< 4.8·10⁻⁸²` at the carrier values of `z` and `q`. -/
theorem alpha_shift_bound (z ε q q' a : ℝ) (hz : z = 1 / (16 * Real.pi) * √(5 / (12 * Real.pi)))
    (hε : ε = 4 * Real.pi ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3))))
    (ha : a = 1 / z - 1 + 2 * z / (1 + z * q)) (hδ : |q' - q| < 5.2e-78) :
    |(1 / z - 1 + 2 * z / (1 + z * q')) - (1 / z - 1 + 2 * z / (1 + z * q))| < 4.8e-82 := by
  have hp1 : 3.1415926535 < Real.pi := by linarith [Real.pi_gt_d20]
  have hp2 : Real.pi < 3.1415926536 := by linarith [Real.pi_lt_d20]
  -- the window of `z` and `q` from the proof of `alpha_window`
  have hzq := QEG.Gravity.Alpha.alpha_window z ε q a hz hε hq ha
  set s := √(5 / (12 * Real.pi)) with hs
  have hs1 : 0.3641828101 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hs2 : s ≤ 0.3641828103 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hz' : z = s / (16 * Real.pi) := by rw [hz]; ring
  have hz1 : 0.0072451868 ≤ z := by rw [hz', le_div_iff₀ (by positivity)]; nlinarith
  have hz2 : z ≤ 0.0072451869 := by rw [hz', div_le_iff₀ (by positivity)]; nlinarith
  have hz0 : 0 < z := by linarith
  have hs0 : 0 < s := by linarith
  have hiz : 1 / z = 16 * Real.pi / s := by rw [hz']; field_simp
  have hiz1 : 138.0226661 ≤ 1 / z := by rw [hiz, le_div_iff₀ hs0]; nlinarith
  obtain ⟨ha1, ha2, -, -⟩ := hzq
  have hT : 2 * z / (1 + z * q) = a - 1 / z + 1 := by rw [ha]; ring
  have hT1 : 2 * z / (1 + z * q) ≤ 0.0133339 := by rw [hT]; linarith
  have hT0 : 0 < 2 * z / (1 + z * q) := by
    by_contra hc
    push_neg at hc
    rw [hT] at hc
    have : 1 / z ≤ 138.0227 := by rw [hiz, div_le_iff₀ hs0]; nlinarith
    linarith
  have hpos : 0 < 1 + z * q := by
    rcases lt_or_ge 0 (1 + z * q) with h | h
    · exact h
    · have := div_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 * z) h; linarith
  have hlow : 1.0867 ≤ 1 + z * q := by
    rw [div_le_iff₀ hpos] at hT1; nlinarith
  have hpos' : 0 < 1 + z * q' := by
    have := abs_lt.1 hδ
    nlinarith
  rw [QEG.N.Gravity.RemainderTransfer.return_shift z q q' hpos hpos', abs_div, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * z ^ 2), abs_of_pos (mul_pos hpos hpos'), abs_sub_comm]
  have hq'low : 1.0866 ≤ 1 + z * q' := by
    have := abs_lt.1 hδ
    nlinarith
  have hden : 1.0867 * 1.0866 ≤ (1 + z * q) * (1 + z * q') :=
    mul_le_mul hlow hq'low (by norm_num) hpos.le
  rw [div_lt_iff₀ (mul_pos hpos hpos')]
  have hz2' : z ^ 2 ≤ 0.0072451869 ^ 2 := pow_le_pow_left₀ hz0.le hz2 2
  have : 2 * z ^ 2 * |q' - q| ≤ 2 * 0.0072451869 ^ 2 * 5.2e-78 := by
    have := mul_le_mul hz2' hδ.le (abs_nonneg _) (by positivity)
    nlinarith
  nlinarith

/-- **Cor. S1.46 (numerical margin at the carrier point)**, with the corrected shell normalization `𝔍₁ = 7/64`:
`μ_{τ,0} ∈ [1.6442095, 1.6442097]·10⁻⁵²` (carrier value of S1.30, trace target `3ν/4` of the volume weight `c₂ = ρ_vac/8`), `U₀ = 9γ₄ ∈ [4.7048644, 4.7048645]·10⁻⁹⁵`,
`n_* ∈ [2.22, 2.23]·10⁹¹`, `5B_{0,0} ≤ 3.32·10⁻⁴⁵`, the higher-order entry `𝔎_N R₀U₀𝔍₁/27 ≤ 1.72·10⁻⁹⁶𝔎_N` (below one
for every `𝔎_N ≤ 5.8·10⁹⁵`) and the Schur-to-mass entry `4𝔎_N B_{0,0}²/((1 − B_{0,0})μ_{τ,0}) ≤ 1.08·10⁻³⁸𝔎_N`;
so the carrier point lies inside the uniformly small domain of Def. S1.42 for every `𝔎_N ≤ 9.2·10³⁷` (the
Schur-to-mass entry is the binding one; `𝔎₀ = 1` at `N = 0`). -/
theorem attraction_margin {μτ0 K KN : ℝ}
    (hT1 : 1.5853635e-43 < 1 / 4 - μτ0 / (3 * QEG.N.Principle.nuQEG))
    (hT2 : 1 / 4 - μτ0 / (3 * QEG.N.Principle.nuQEG) < 1.5853645e-43) (hK0 : 0 ≤ K) (hK : K ≤ 9.0001)
    (hKN0 : 0 ≤ KN) (hKN : KN ≤ 9.2e37) :
    let γ := QEG.N.Principle.gammaQEG
    let B := QEG.PaperVN.WindowMargin.BNcar K γ 0
    (1.6442095e-52 ≤ μτ0 ∧ μτ0 ≤ 1.6442097e-52) ∧ (4.7048644e-95 ≤ 9 * γ ∧ 9 * γ ≤ 4.7048645e-95) ∧
      ((2.22e91 : ℝ) ≤ QEG.PaperVN.QuarticWindow.nstar γ ∧ (QEG.PaperVN.QuarticWindow.nstar γ : ℝ) ≤ 2.23e91) ∧ 5 * B ≤ 3.32e-45 ∧
      KN * 9 * (9 * γ) * (7 / 64) / 27 ≤ 1.72e-96 * KN ∧
      4 * KN * B ^ 2 / ((1 - B) * μτ0) ≤ 1.08e-38 * KN ∧
      max (5 * B) (max (KN * 9 * (9 * γ) * (7 / 64) / 27) (4 * KN * B ^ 2 / ((1 - B) * μτ0))) < 1 := by
  intro γ B
  obtain ⟨n1, n2⟩ := QEG.PaperVN.WindowDigits.nu_fine
  obtain ⟨g1, g2⟩ := QEG.PaperVN.WindowDigits.gamma_fine
  obtain ⟨w1, w2⟩ := QEG.N.Principle.gammaQEG_window
  have hν0 : 0 < QEG.N.Principle.nuQEG := by linarith
  have hγ0 : 0 < γ := by linarith
  set a := μτ0 / (3 * QEG.N.Principle.nuQEG) with ha
  have hτ : μτ0 = 3 * QEG.N.Principle.nuQEG * a := by rw [ha]; field_simp
  have ha1 : 1 / 4 - 1.5853645e-43 < a := by linarith
  have ha2 : a < 1 / 4 := by linarith
  have hμ1 : 1.6442095e-52 ≤ μτ0 := by rw [hτ]; nlinarith
  have hμ2 : μτ0 ≤ 1.6442097e-52 := by rw [hτ]; nlinarith
  have hB := (QEG.PaperVN.WindowMargin.window_margin γ K w1 w2 hK0 hK).1
  have hB0 : 0 ≤ B := by
    simp only [B]; unfold QEG.PaperVN.WindowMargin.BNcar QEG.N.Gravity.Mixing.BN QEG.N.Gravity.Mixing.U2
    positivity
  have hE2 : KN * 9 * (9 * γ) * (7 / 64) / 27 ≤ 1.72e-96 * KN := by nlinarith
  have hE3 : 4 * KN * B ^ 2 / ((1 - B) * μτ0) ≤ 1.08e-38 * KN := by
    have hden : 0 < (1 - B) * μτ0 := mul_pos (by linarith) (by linarith)
    rw [div_le_iff₀ hden]
    have hB2 : B ^ 2 ≤ 6.64e-46 ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have : (1 - 6.64e-46) * 1.6442095e-52 ≤ (1 - B) * μτ0 := mul_le_mul (by linarith) hμ1 (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hB2 hKN0]
  -- the scale range
  have hDl : 108 * 9 ^ 2 * (9 * 5.2276271389e-96) * (7 / 64) ≤ 108 * 9 ^ 2 * (9 * γ) * (7 / 64) := by
    nlinarith
  have hDu : 108 * 9 ^ 2 * (9 * γ) * (7 / 64) ≤ 108 * 9 ^ 2 * (9 * 5.2276271830e-96) * (7 / 64) := by nlinarith
  have hD0 : (0 : ℝ) < 108 * 9 ^ 2 * (9 * γ) * (7 / 64) := by positivity
  have hup : 1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 64)) ≤ 2.2214e91 := by
    rw [div_le_iff₀ hD0]; nlinarith
  have hlo : 2.2213e91 ≤ 1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 64)) := by
    rw [le_div_iff₀ hD0]; nlinarith
  have hfl : (QEG.PaperVN.QuarticWindow.nstar γ : ℝ) =
      ((⌊1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 64))⌋₊ : ℕ) : ℝ) := rfl
  have hN1 : (2.22e91 : ℝ) ≤ QEG.PaperVN.QuarticWindow.nstar γ := by
    have h := Nat.lt_floor_add_one (1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 64)))
    rw [hfl]; linarith
  have hN2 : (QEG.PaperVN.QuarticWindow.nstar γ : ℝ) ≤ 2.23e91 := by
    have h := Nat.floor_le (le_of_lt (one_div_pos.2 hD0))
    rw [hfl]; linarith
  have hlt2 : KN * 9 * (9 * γ) * (7 / 64) / 27 < 1 := by linarith
  have hlt3 : 4 * KN * B ^ 2 / ((1 - B) * μτ0) < 1 := by linarith
  refine ⟨⟨hμ1, hμ2⟩, ⟨by linarith, by linarith⟩, ⟨hN1, hN2⟩, by linarith, hE2, hE3, ?_⟩
  exact max_lt (by linarith) (max_lt hlt2 hlt3)

end QEG.PaperVN.UVValidation
