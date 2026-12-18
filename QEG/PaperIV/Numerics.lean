module

public import Mathlib
public import QEG.PaperIV.Series
public import QEG.Principle.ResidueForced

/-!
# Paper IV: certified numerical values

Numerical statements of Paper IV are certified by rational enclosures: Taylor bounds for `exp`
on `[-1, 1]`, the bounds of `e` and `π` in Mathlib, and the substrate window
`137.035998 ≤ α⁻¹ ≤ 137.036` of `QEG.Principle.alpha_window_structural` as the only input for `α`.

* Wien's constant (main text, thermal mode state): `wien_root_unique`, `wien_constant`
  (`4.965114 < x_λ < 4.965115`).
* Core mixing angle and scalar-to-`Z` ratio (Section 14): `sw2_value`, `higgs_value`.
* Electroweak couplings from the core masses (Section 14): `electroweak_values`.
* Chain to the substrate: `alphaInvRet`, `alphaInvRet_window`, `electroweak_from_substrate`,
  `couplings_from_substrate`.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperIV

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

/-- The inverse fine-structure return of the substrate: the closed return of
`QEG.Principle.alpha_window_structural`. -/
noncomputable def alphaInvRet : ℝ :=
  let z := QEG.Principle.alphaPrim
  let ε := ∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t)
  let q := 1 + QEG.Principle.gramMoment ε
  1 / z - 1 + 2 * z / (1 + z * q)

/-- The substrate window `137.035998 ≤ α⁻¹ ≤ 137.036`. -/
theorem alphaInvRet_window : 137.035998 ≤ alphaInvRet ∧ alphaInvRet ≤ 137.036 :=
  ⟨QEG.Principle.alpha_window_structural.1, QEG.Principle.alpha_window_structural.2.1⟩

/-- Section 14 numbers from the single substrate: with `α = 1/alphaInvRet`, the core mixing angle,
the scalar-to-`Z` ratio, the couplings `g`, `g'`, the scale `v/M` and the quartic `λ_Φ` lie in
the certified enclosures. -/
theorem electroweak_from_substrate :
    (0.2230685696 < 1 - 25 / 32 * (coreR (1 / alphaInvRet))⁻¹ ^ 2 ∧
      1 - 25 / 32 * (coreR (1 / alphaInvRet))⁻¹ ^ 2 < 0.2230685697) ∧
    (1.3738178474 < √2 * ((1 - 1 / alphaInvRet) / (1 + 3 * (1 / alphaInvRet))) ∧
      √2 * ((1 - 1 / alphaInvRet) / (1 + 3 * (1 / alphaInvRet))) < 1.3738178481) :=
  ⟨sw2_value alphaInvRet_window.1 alphaInvRet_window.2,
    higgs_value alphaInvRet_window.1 alphaInvRet_window.2⟩

/-- The couplings and scale of `electroweak_values` at the substrate value of `α`. -/
theorem couplings_from_substrate :
    let a := 1 / alphaInvRet
    let s2 := 1 - 25 / 32 * (coreR a)⁻¹ ^ 2
    let g := √(4 * π * a) / √s2
    let g' := √(4 * π * a) / √(1 - s2)
    let vM := 5 / (4 * g * √(coreR a))
    let lam := (√(coreR a) / ((1 + 3 * a) / (1 - a))) ^ 2 / (2 * vM ^ 2)
    (0.6411629287 < g ∧ g < 0.6411629336) ∧ (0.3435549812 < g' ∧ g' < 0.3435549839) ∧
    (1.9468826321 < vM ∧ vM < 1.946882647) ∧ (0.1248309967 < lam ∧ lam < 0.1248309988) :=
  electroweak_values alphaInvRet_window.1 alphaInvRet_window.2

end QEG.PaperIV
