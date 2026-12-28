module

public import Mathlib
public import QEG.PaperIV.Series
public import QEG.PaperIV.MassiveBranch
public import QEG.Unification.Chain.PhaseFast

/-!
# Paper IV, §14: electroweak core values (neutral copy of the electroweak part of `Numerics`)

The window lemmas take `137.035998 ≤ A ≤ 137.036` as hypotheses; the substrate theorems
discharge them with the derived return window `PhaseCarrier.return_window`.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperIV.EWN

section
variable {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036)
include h1 h2

omit h2 in
lemma coreR_inv : coreR (1 / A) = (A + 5) * (5 * A + 12) / (5 * (A + 3) * (A + 4)) := by
  have : 0 < A := by linarith
  unfold coreR; field_simp

lemma coreR_bounds : 1.002775396175 ≤ coreR (1 / A) ∧ coreR (1 / A) ≤ 1.002775396214 := by
  rw [coreR_inv h1]
  have hd : 0 < 5 * (A + 3) * (A + 4) := by nlinarith
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

lemma Fmu_inv_bounds : 0.97143591607 ≤ (1 - 1 / A) / (1 + 3 * (1 / A)) ∧
    (1 - 1 / A) / (1 + 3 * (1 / A)) ≤ 0.97143591648 := by
  have hA : 0 < A := by linarith
  have e : (1 - 1 / A) / (1 + 3 * (1 / A)) = (A - 1) / (A + 3) := by field_simp
  rw [e, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  constructor <;> nlinarith

/-- Core mixing angle on the substrate window of `α`:
`s_W² = 1 - (25/32) r⁻² ∈ (0.2230685696, 0.2230685697)`. -/
theorem sw2_value : 0.2230685696 < 1 - 25 / 32 * (coreR (1 / A))⁻¹ ^ 2 ∧
    1 - 25 / 32 * (coreR (1 / A))⁻¹ ^ 2 < 0.2230685697 := by
  obtain ⟨r1, r2⟩ := coreR_bounds h1 h2
  set r := coreR (1 / A)
  have hr : 0 < r := by linarith
  have e : 25 / 32 * r⁻¹ ^ 2 = 25 / (32 * r ^ 2) := by field_simp
  rw [e]
  have hr2 : (1.002775396175 : ℝ) ^ 2 ≤ r ^ 2 := by gcongr
  have hr3 : r ^ 2 ≤ (1.002775396214 : ℝ) ^ 2 := by gcongr
  constructor
  · have : 25 / (32 * r ^ 2) < 1 - 0.2230685696 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 1 - 0.2230685697 < 25 / (32 * r ^ 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith

/-- Scalar-to-`Z` ratio on the substrate window: `√2 (1-α)/(1+3α) ∈ (1.3738178474, 1.3738178481)`. -/
theorem higgs_value : 1.3738178474 < √2 * ((1 - 1 / A) / (1 + 3 * (1 / A))) ∧
    √2 * ((1 - 1 / A) / (1 + 3 * (1 / A))) < 1.3738178481 := by
  obtain ⟨q1, q2⟩ := Fmu_inv_bounds h1 h2
  set q := (1 - 1 / A) / (1 + 3 * (1 / A))
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  constructor
  · have hlo : (1.41421356237 : ℝ) < √2 := by
      rw [show (1.41421356237 : ℝ) = √(1.41421356237 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  · have hhi : √2 < (1.41421356238 : ℝ) := by
      rw [show (1.41421356238 : ℝ) = √(1.41421356238 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith

set_option maxHeartbeats 2000000 in
/-- Electroweak couplings and scale on the substrate window of `α` (core masses, tree level):
`g = e/s_W`, `g' = e/c_W`, `v/M = 5/(4 g F_Z)`, `λ_Φ = h_c²/(2 (v/M)²)`, with `e² = 4πα`,
`F_Z = √r`, `h_c = F_Z/F_μ`. -/
theorem electroweak_values :
    let a := 1 / A
    let s2 := 1 - 25 / 32 * (coreR a)⁻¹ ^ 2
    let g := √(4 * π * a) / √s2
    let g' := √(4 * π * a) / √(1 - s2)
    let vM := 5 / (4 * g * √(coreR a))
    let lam := (√(coreR a) / ((1 + 3 * a) / (1 - a))) ^ 2 / (2 * vM ^ 2)
    (0.6411629287 < g ∧ g < 0.6411629336) ∧ (0.3435549812 < g' ∧ g' < 0.3435549839) ∧
    (1.9468826321 < vM ∧ vM < 1.946882647) ∧ (0.1248309967 < lam ∧ lam < 0.1248309988) := by
  intro a s2 g g' vM lam
  have s1 : 0.2230685696 < s2 := (sw2_value h1 h2).1
  have s2' : s2 < 0.2230685697 := (sw2_value h1 h2).2
  obtain ⟨r1, r2⟩ := coreR_bounds h1 h2
  obtain ⟨q1, q2⟩ := Fmu_inv_bounds h1 h2
  have hp1 : 3.14159265358 < π := by linarith [Real.pi_gt_d20]
  have hp2 : π < 3.14159265359 := by linarith [Real.pi_lt_d20]
  have hA : 0 < A := by linarith
  have ha : 0 < a := by positivity
  set r := coreR a with hr_def
  set q := (1 - a) / (1 + 3 * a) with hq_def
  have hr : 0 < r := by linarith
  have hs2 : 0 < s2 := by linarith
  have hc2 : 0 < 1 - s2 := by linarith
  have hπ : 0 < π := pi_pos
  -- squares
  have hg2 : g ^ 2 = 4 * π / (A * s2) := by
    simp only [g, div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 4 * π * a), Real.sq_sqrt hs2.le, a]
    field_simp
  have hgp2 : g' ^ 2 = 4 * π / (A * (1 - s2)) := by
    simp only [g', div_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 4 * π * a), Real.sq_sqrt hc2.le, a]
    field_simp
  have hg : 0 < g := div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hs2)
  have hgp : 0 < g' := div_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hc2)
  have hvM_def : vM = 5 / (4 * g * √r) := rfl
  have hvM2 : vM ^ 2 = 25 * A * s2 / (64 * π * r) := by
    rw [hvM_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hr.le, hg2]; field_simp; ring
  have hvM : 0 < vM := by simp only [vM]; positivity
  have hlam : lam = 32 * π * r ^ 2 * q ^ 2 / (25 * A * s2) := by
    have hq' : (1 + 3 * a) / (1 - a) = q⁻¹ := by rw [hq_def, inv_div]
    have hlam_def : lam = (√r / ((1 + 3 * a) / (1 - a))) ^ 2 / (2 * vM ^ 2) := rfl
    rw [hlam_def, hvM2, hq', div_pow, Real.sq_sqrt hr.le]
    have : 0 < q := by linarith
    field_simp; norm_num
  -- products of window bounds
  have hAs_lo : 137.035998 * 0.2230685696 ≤ A * s2 := by nlinarith
  have hAs_hi : A * s2 ≤ 137.036 * 0.2230685697 := by nlinarith
  have hAc_lo : 137.035998 * (1 - 0.2230685697) ≤ A * (1 - s2) := by nlinarith
  have hAc_hi : A * (1 - s2) ≤ 137.036 * (1 - 0.2230685696) := by nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← abs_of_pos hg, ← Real.sqrt_sq_eq_abs, hg2, Real.lt_sqrt (by norm_num),
      lt_div_iff₀ (by positivity)]; nlinarith
  · rw [← abs_of_pos hg, ← Real.sqrt_sq_eq_abs, hg2, Real.sqrt_lt' (by norm_num),
      div_lt_iff₀ (by positivity)]; nlinarith
  · rw [← abs_of_pos hgp, ← Real.sqrt_sq_eq_abs, hgp2, Real.lt_sqrt (by norm_num),
      lt_div_iff₀ (by positivity)]; nlinarith
  · rw [← abs_of_pos hgp, ← Real.sqrt_sq_eq_abs, hgp2, Real.sqrt_lt' (by norm_num),
      div_lt_iff₀ (by positivity)]; nlinarith
  · have hπr : π * r ≤ 3.14159265359 * 1.002775396214 := by nlinarith
    rw [← abs_of_pos hvM, ← Real.sqrt_sq_eq_abs, hvM2, Real.lt_sqrt (by norm_num),
      lt_div_iff₀ (by positivity)]; nlinarith
  · have hπr : 3.14159265358 * 1.002775396175 ≤ π * r := by nlinarith
    rw [← abs_of_pos hvM, ← Real.sqrt_sq_eq_abs, hvM2, Real.sqrt_lt' (by norm_num),
      div_lt_iff₀ (by positivity)]; nlinarith
  · rw [hlam, lt_div_iff₀ (by positivity)]
    have : (1.002775396175 : ℝ) ^ 2 * 0.97143591607 ^ 2 ≤ r ^ 2 * q ^ 2 := by
      have := mul_le_mul (pow_le_pow_left₀ (by norm_num) r1 2) (pow_le_pow_left₀ (by norm_num) q1 2)
        (by positivity) (by positivity)
      linarith
    have hπrq : 3.14159265358 * ((1.002775396175 : ℝ) ^ 2 * 0.97143591607 ^ 2) ≤ π * (r ^ 2 * q ^ 2) := by
      nlinarith
    nlinarith
  · rw [hlam, div_lt_iff₀ (by positivity)]
    have : r ^ 2 * q ^ 2 ≤ (1.002775396214 : ℝ) ^ 2 * 0.97143591648 ^ 2 := by
      have := mul_le_mul (pow_le_pow_left₀ (by linarith) r2 2) (pow_le_pow_left₀ (by linarith) q2 2)
        (by positivity) (by positivity)
      linarith
    have hπrq : π * (r ^ 2 * q ^ 2) ≤ 3.14159265359 * ((1.002775396214 : ℝ) ^ 2 * 0.97143591648 ^ 2) := by
      nlinarith
    nlinarith

end

open QEG.Unification.Chain QEG.PaperI in
/-- **Core values on the derived window**: with `α = P.returned`, `s_W² ∈ (0.2230685696, 0.2230685697)`,
`m_H/m_{Z,core} ∈ (1.3738178474, 1.3738178481)`, and the couplings of `electroweak_values`. -/
theorem electroweak_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    let A := 1 / P.returned
    (0.2230685696 < 1 - 25 / 32 * (coreR (1 / A))⁻¹ ^ 2 ∧
      1 - 25 / 32 * (coreR (1 / A))⁻¹ ^ 2 < 0.2230685697) ∧
    (1.3738178474 < √2 * ((1 - 1 / A) / (1 + 3 * (1 / A))) ∧
      √2 * ((1 - 1 / A) / (1 + 3 * (1 / A))) < 1.3738178481) := by
  intro A
  obtain ⟨w1, w2, -⟩ := P.return_window h𝒲
  exact ⟨sw2_value w1 w2, higgs_value w1 w2⟩

open QEG.Unification.Chain QEG.PaperI in
/-- **Couplings on the derived window** (Thm 14.11). -/
theorem couplings_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    let A := 1 / P.returned
    let a := 1 / A
    let s2 := 1 - 25 / 32 * (coreR a)⁻¹ ^ 2
    let g := √(4 * π * a) / √s2
    let g' := √(4 * π * a) / √(1 - s2)
    let vM := 5 / (4 * g * √(coreR a))
    let lam := (√(coreR a) / ((1 + 3 * a) / (1 - a))) ^ 2 / (2 * vM ^ 2)
    (0.6411629287 < g ∧ g < 0.6411629336) ∧ (0.3435549812 < g' ∧ g' < 0.3435549839) ∧
    (1.9468826321 < vM ∧ vM < 1.946882647) ∧ (0.1248309967 < lam ∧ lam < 0.1248309988) := by
  intro A
  obtain ⟨w1, w2, -⟩ := P.return_window h𝒲
  exact electroweak_values w1 w2

open QEG.Unification.Chain QEG.PaperI in
/-- **Weight-type window on the derived `α`**: `0.99 ≤ r⁻² ≤ 1` for `r = coreR(α)`, so
`MassiveBranch.weight_types_selected` applies: only the (trace, amplitude) assignment gives
`m_{W,core} < m_{Z,core}`. -/
theorem weight_window_substrate {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    0.99 ≤ (coreR P.returned)⁻¹ ^ 2 ∧ (coreR P.returned)⁻¹ ^ 2 ≤ 1 := by
  obtain ⟨w1, w2, hp⟩ := P.return_window h𝒲
  have e : P.returned = 1 / (1 / P.returned) := by field_simp
  obtain ⟨r1, r2⟩ := coreR_bounds w1 w2
  rw [← e] at r1 r2
  set r := coreR P.returned
  have hr : 0 < r := by linarith
  have h1 : (r⁻¹) ^ 2 = 1 / r ^ 2 := by field_simp
  rw [h1]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end QEG.PaperIV.EWN
