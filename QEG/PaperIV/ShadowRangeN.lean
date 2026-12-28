module

public import Mathlib
public import QEG.PaperIV.PhotonSeriesN

/-! Neutral copy of `ShadowRange` (imports only neutral modules).

# Paper IV: range of the shadow coordinate, analytic photon branch, lepton values

* `shadow_anti`, `shadow_range`: the shadow coordinate `b² = G(x_ph(u), u)` decreases strictly in
  `u`, so `Δ(u)` lies between its endpoint value at `u = 4/27` and `0`;
* `photon_branch_analytic`: the outer photon root is a real-analytic function of `u` on
  `[0, 4/27]` (analytic inverse of the polynomial `hph`);
* `eta_ext_value`: `0.529133 < η_ext = (4/27)^{1/3} < 0.529134`;
* `muon_ratio_value`, `tau_ratio_value`: certified values of the muon and tau ratios on the
  substrate window of `α`;
* `muon_bracket_cubic`, `muon_closed_value`: the third-order coefficient `c₃ = -794/375` of the
  muon bracket and the certified closed-form value of the muon ratio.
-/

@[expose] public section

open Real

namespace QEG.PaperIV.ShadowN

/-- `b²` as a function of the orbit radius: `G(x, u) = x²(x³+u)/(x³+u-x²)`. -/
noncomputable def shadowG (u x : ℝ) : ℝ := x ^ 2 * (x ^ 3 + u) / (x ^ 3 + u - x ^ 2)

/-- Factorization of the photon polynomial in the root variable. -/
lemma photon_factor (u y : ℝ) :
    2 * ((y ^ 2) ^ 3 + u) ^ 2 - 3 * (y ^ 2) ^ 5 =
      2 * (u - hph y) * (u - hph y + 2 * √(3 / 2) * y ^ 5) := by
  unfold hph
  have h := ph_c_sq
  linear_combination (2 * y ^ 10) * h

/-- Beyond the outer root the photon polynomial is nonnegative. -/
lemma photon_P_nonneg {u x x₀ : ℝ} (hu : 0 ≤ u) (hx₀ : 25 / 24 < x₀ ∧ 2 * (x₀ ^ 3 + u) ^ 2 = 3 * x₀ ^ 5)
    (hx : x₀ ≤ x) : 0 ≤ 2 * (x ^ 3 + u) ^ 2 - 3 * x ^ 5 := by
  have hp0 : 0 < x₀ := by linarith [hx₀.1]
  have hp : 0 < x := by linarith
  have e0 : 2 * ((√x₀ ^ 2) ^ 3 + u) ^ 2 = 3 * (√x₀ ^ 2) ^ 5 := by
    rw [Real.sq_sqrt hp0.le]; exact hx₀.2
  have h0 := (photon_iff hu (Real.sqrt_pos.mpr hp0)).mp e0
  have hy0 : 0 < 5 * √(3 / 2 : ℝ) / 6 := by have := ph_c_pos; positivity
  have hy0sq : (5 * √(3 / 2 : ℝ) / 6) ^ 2 = 25 / 24 := by
    rw [div_pow, mul_pow, ph_c_sq]; norm_num
  have hs0 : 5 * √(3 / 2 : ℝ) / 6 < √x₀ := by
    rw [← Real.sqrt_sq hy0.le, hy0sq]; exact Real.sqrt_lt_sqrt (by norm_num) hx₀.1
  have hsx : √x₀ ≤ √x := Real.sqrt_le_sqrt hx
  have hmono : hph √x ≤ hph √x₀ := by
    rcases eq_or_lt_of_le hsx with h | h
    · rw [h]
    · exact (hph_anti (Set.mem_Ici.mpr hs0.le) (Set.mem_Ici.mpr (hs0.le.trans hsx)) h).le
  have hf := photon_factor u (√x)
  rw [Real.sq_sqrt hp.le] at hf
  rw [hf]
  have hc := ph_c_pos
  have : 0 ≤ u - hph √x := by linarith
  have : 0 ≤ √x ^ 5 := by positivity
  positivity

lemma hasDerivAt_shadowG (u : ℝ) {x : ℝ} (hD : x ^ 3 + u - x ^ 2 ≠ 0) :
    HasDerivAt (shadowG u)
      (x * (2 * (x ^ 3 + u) ^ 2 - 3 * x ^ 5) / (x ^ 3 + u - x ^ 2) ^ 2) x := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 2 * (x ^ 3 + u))
      (2 * x * (x ^ 3 + u) + x ^ 2 * (3 * x ^ 2)) x := by
    have := (hasDerivAt_pow 2 x).mul ((hasDerivAt_pow 3 x).add_const u)
    convert this using 1; push_cast; ring
  have hDd : HasDerivAt (fun x : ℝ => x ^ 3 + u - x ^ 2) (3 * x ^ 2 - 2 * x) x := by
    have := ((hasDerivAt_pow 3 x).add_const u).sub (hasDerivAt_pow 2 x)
    convert this using 1; push_cast; ring
  have := hN.div hDd hD
  refine this.congr_deriv ?_
  field_simp; ring

/-- **Monotonicity of the shadow.** For `0 ≤ u₁ < u₂` with outer photon spheres `x₁`, `x₂`, the
critical impact parameter decreases: `G(x₂, u₂) < G(x₁, u₁)`. -/
theorem shadow_anti {u₁ u₂ x₁ x₂ : ℝ} (hu1 : 0 ≤ u₁) (h12 : u₁ < u₂)
    (hx₁ : 25 / 24 < x₁ ∧ 2 * (x₁ ^ 3 + u₁) ^ 2 = 3 * x₁ ^ 5)
    (hx₂ : 25 / 24 < x₂ ∧ 2 * (x₂ ^ 3 + u₂) ^ 2 = 3 * x₂ ^ 5) :
    shadowG u₂ x₂ < shadowG u₁ x₁ := by
  have hu2 : 0 ≤ u₂ := by linarith
  have hlt : x₂ < x₁ := photon_root_anti hu1 h12 hx₁ hx₂
  have hD : ∀ x : ℝ, 1 < x → ∀ u : ℝ, 0 ≤ u → 0 < x ^ 3 + u - x ^ 2 := by
    intro x hx u hu
    have : x ^ 2 * (x - 1) > 0 := by have := sub_pos.mpr hx; positivity
    nlinarith
  -- monotone in x on [x₂, x₁] at u₂
  have hmono : MonotoneOn (shadowG u₂) (Set.Icc x₂ x₁) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro x hx
      exact (hasDerivAt_shadowG u₂ (hD x (by linarith [hx.1, hx₂.1]) u₂ hu2).ne').continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_shadowG u₂ (hD x (by linarith [hx.1, hx₂.1]) u₂ hu2).ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_shadowG u₂ (hD x (by linarith [hx.1, hx₂.1]) u₂ hu2).ne').deriv]
      have hP := photon_P_nonneg hu2 hx₂ hx.1.le
      have : 0 < x := by linarith [hx.1, hx₂.1]
      positivity
  have h1 : shadowG u₂ x₂ ≤ shadowG u₂ x₁ :=
    hmono ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  -- strictly decreasing in u at fixed x₁
  have h2 : shadowG u₂ x₁ < shadowG u₁ x₁ := by
    unfold shadowG
    have hx1 : 1 < x₁ := by linarith [hx₁.1]
    have hd1 := hD x₁ hx1 u₁ hu1
    have hd2 := hD x₁ hx1 u₂ hu2
    rw [div_lt_div_iff₀ hd2 hd1]
    have hx2pos : 0 < x₁ ^ 2 := by positivity
    have : 0 < x₁ ^ 2 * x₁ ^ 2 * (u₂ - u₁) := by
      have := sub_pos.mpr h12; positivity
    nlinarith
  linarith

/-- The impact parameter is `√G`. -/
lemma shadow_b_eq {u x : ℝ} (hu : 0 ≤ u) (hx : 1 < x) :
    x / √(1 - x ^ 2 / (x ^ 3 + u)) = √(shadowG u x) := by
  have hxp : 0 < x := by linarith
  have hd : 0 < x ^ 3 + u := by positivity
  have hD : 0 < x ^ 3 + u - x ^ 2 := by
    have : x ^ 2 * (x - 1) > 0 := by have := sub_pos.mpr hx; positivity
    nlinarith
  have hf : 1 - x ^ 2 / (x ^ 3 + u) = (x ^ 3 + u - x ^ 2) / (x ^ 3 + u) := by field_simp
  have hfpos : 0 < 1 - x ^ 2 / (x ^ 3 + u) := by rw [hf]; positivity
  have hsq : (x / √(1 - x ^ 2 / (x ^ 3 + u))) ^ 2 = shadowG u x := by
    rw [div_pow, Real.sq_sqrt hfpos.le, hf]; unfold shadowG; field_simp
  rw [← hsq, Real.sqrt_sq (div_pos hxp (Real.sqrt_pos.mpr hfpos)).le]

/-- **Shadow range.** For `0 < u ≤ 4/27`, with outer photon sphere `x_ph(u)`, the fractional
shadow change `Δ(u) = b/b_Schw - 1` satisfies `Δ(4/27) ≤ Δ(u) < 0`, equality only at `u = 4/27`;
with `photon_endpoint`, `Δ(4/27) ∈ (-0.0537356, -0.0537355)`. -/
theorem shadow_range {u x x₄ : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 4 / 27)
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2)
    (hx₄ : 25 / 24 < x₄ ∧ 2 * (x₄ ^ 3 + 4 / 27) ^ 2 = 3 * x₄ ^ 5 ∧ x₄ ≤ 3 / 2) :
    let Δ := fun (u x : ℝ) => x / √(1 - x ^ 2 / (x ^ 3 + u)) / (3 * √3 / 2) - 1
    Δ (4 / 27) x₄ ≤ Δ u x ∧ Δ u x < 0 := by
  intro Δ
  have hs3 : 0 < 3 * √3 / 2 := by positivity
  have hx1 : 1 < x := by linarith [hx.1]
  have hx41 : 1 < x₄ := by linarith [hx₄.1]
  have hb : ∀ u x, 0 ≤ u → 1 < x → Δ u x = √(shadowG u x) / (3 * √3 / 2) - 1 := by
    intro u x hu hx; simp only [Δ]; rw [shadow_b_eq hu hx]
  rw [hb _ _ (by norm_num) hx41, hb _ _ hu0.le hx1]
  -- Schwarzschild value: G(3/2, 0) = 27/4
  have hG0 : shadowG 0 (3 / 2) = (3 * √3 / 2) ^ 2 := by
    have h27 : (3 * √3 / 2) ^ 2 = 27 / 4 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; norm_num
    rw [h27]; unfold shadowG; norm_num
  have hroot0 : 25 / 24 < (3 / 2 : ℝ) ∧ 2 * ((3 / 2 : ℝ) ^ 3 + 0) ^ 2 = 3 * (3 / 2) ^ 5 := by
    constructor <;> norm_num
  have hlt0 := shadow_anti (le_refl 0) hu0 hroot0 ⟨hx.1, hx.2.1⟩
  have hGpos : 0 ≤ shadowG u x := by
    unfold shadowG
    have hD : 0 < x ^ 3 + u - x ^ 2 := by
      have : x ^ 2 * (x - 1) > 0 := by have := sub_pos.mpr hx1; positivity
      nlinarith
    have : 0 < x := by linarith
    positivity
  constructor
  · have hle : shadowG (4 / 27) x₄ ≤ shadowG u x := by
      rcases eq_or_lt_of_le hu1 with h | h
      · subst h
        obtain ⟨w, -, hw⟩ := photon_outer_root (u := 4 / 27) (by norm_num) le_rfl
        rw [(hw x hx).trans (hw x₄ hx₄).symm]
      · exact (shadow_anti hu0.le h ⟨hx.1, hx.2.1⟩ ⟨hx₄.1, hx₄.2.1⟩).le
    have := Real.sqrt_le_sqrt hle
    have := div_le_div_of_nonneg_right this hs3.le
    linarith
  · have hsq : √(shadowG u x) < 3 * √3 / 2 := by
      rw [← Real.sqrt_sq hs3.le, ← hG0]
      exact Real.sqrt_lt_sqrt hGpos hlt0
    have : √(shadowG u x) / (3 * √3 / 2) < 1 := (div_lt_one hs3).mpr hsq
    linarith

end QEG.PaperIV.ShadowN

namespace QEG.PaperIV.ShadowN

/-- **Real-analyticity of the outer photon-sphere branch.** For every `u₀ ∈ [0, 4/27]` there is a
function `g`, analytic at `u₀`, such that for all `u ∈ [0, 4/27]` near `u₀` the outer photon
sphere is `g(u)`. -/
theorem photon_branch_analytic {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) (4 / 27)) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g u₀ ∧
      ∀ᶠ u in nhdsWithin u₀ (Set.Icc (0 : ℝ) (4 / 27)), ∀ x : ℝ,
        (25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) → x = g u := by
  obtain ⟨x₀, hx₀, -⟩ := photon_outer_root hu₀.1 hu₀.2
  have hc := ph_c_pos
  have hp0 : 0 < x₀ := by linarith [hx₀.1]
  set y₀ := √x₀
  have hy0pos : 0 < y₀ := Real.sqrt_pos.mpr hp0
  have hy0sq : (5 * √(3 / 2 : ℝ) / 6) ^ 2 = 25 / 24 := by
    rw [div_pow, mul_pow, ph_c_sq]; norm_num
  have hs0 : 5 * √(3 / 2 : ℝ) / 6 < y₀ := by
    rw [← Real.sqrt_sq (by positivity : (0:ℝ) ≤ 5 * √(3 / 2) / 6), hy0sq]
    exact Real.sqrt_lt_sqrt (by norm_num) hx₀.1
  have e0 : 2 * ((y₀ ^ 2) ^ 3 + u₀) ^ 2 = 3 * (y₀ ^ 2) ^ 5 := by
    simp only [y₀]; rw [Real.sq_sqrt hp0.le]; exact hx₀.2.1
  have hu0h : u₀ = hph y₀ := (photon_iff hu₀.1 hy0pos).mp e0
  -- the polynomial `h` and its strict derivative
  have han : AnalyticAt ℝ hph y₀ := by unfold hph; fun_prop
  have hderiv : HasDerivAt hph (√(3 / 2) * (5 * y₀ ^ 4) - 6 * y₀ ^ 5) y₀ := by
    unfold hph
    exact ((hasDerivAt_pow 5 y₀).const_mul _).sub (hasDerivAt_pow 6 y₀) |>.congr_deriv (by simp)
  have hd0 : deriv hph y₀ ≠ 0 := by
    rw [hderiv.deriv]
    have : √(3 / 2) * (5 * y₀ ^ 4) - 6 * y₀ ^ 5 = y₀ ^ 4 * (5 * √(3 / 2) - 6 * y₀) := by ring
    rw [this]
    exact (mul_neg_of_pos_of_neg (by positivity) (by linarith)).ne
  set r := han.hasStrictDerivAt.localInverse _ _ _ hd0
  have hran : AnalyticAt ℝ r (hph y₀) := han.analyticAt_localInverse hd0
  have hr0 : r (hph y₀) = y₀ := HasStrictFDerivAt.localInverse_apply_image ..
  refine ⟨fun u => r u ^ 2, ?_, ?_⟩
  · rw [hu0h]; exact hran.pow 2
  · have hright : ∀ᶠ u in nhds (hph y₀), hph (r u) = u :=
      han.hasStrictDerivAt.eventually_right_inverse hd0
    have hcont : ContinuousAt r (hph y₀) := hran.continuousAt
    have hnear : ∀ᶠ u in nhds (hph y₀), 5 * √(3 / 2 : ℝ) / 6 < r u := by
      have h' : 5 * √(3 / 2 : ℝ) / 6 < r (hph y₀) := by rw [hr0]; exact hs0
      exact hcont.eventually (lt_mem_nhds h')
    rw [← hu0h] at hright hnear
    filter_upwards [nhdsWithin_le_nhds hright, nhdsWithin_le_nhds hnear, self_mem_nhdsWithin]
      with u hu1 hu2 hu3 x hx
    have hrpos : 0 < r u := lt_trans (by positivity) hu2
    obtain ⟨w, -, hw⟩ := photon_outer_root hu3.1 hu3.2
    have hroot : 25 / 24 < r u ^ 2 ∧ 2 * ((r u ^ 2) ^ 3 + u) ^ 2 = 3 * (r u ^ 2) ^ 5 ∧
        r u ^ 2 ≤ 3 / 2 := by
      refine ⟨?_, (photon_iff hu3.1 hrpos).mpr hu1.symm, ?_⟩
      · rw [← hy0sq]; exact pow_lt_pow_left₀ hu2 (by positivity) (by norm_num)
      · have hh : 0 ≤ hph (r u) := by rw [hu1]; exact hu3.1
        unfold hph at hh
        have : r u ≤ √(3 / 2) := by
          by_contra hgt; push Not at hgt
          have : √(3 / 2) * r u ^ 5 - r u ^ 6 < 0 := by
            have : √(3 / 2) * r u ^ 5 - r u ^ 6 = r u ^ 5 * (√(3 / 2) - r u) := by ring
            rw [this]; exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
          linarith
        have := pow_le_pow_left₀ hrpos.le this 2
        rwa [ph_c_sq] at this
    exact (hw x hx).trans (hw _ hroot).symm

end QEG.PaperIV.ShadowN

namespace QEG.PaperIV.ShadowN

/-- Extremal shape coordinate: `0.529133 < η_ext = (4/27)^{1/3} < 0.529134`. -/
theorem eta_ext_value : (0.529133 : ℝ) ^ 3 < 4 / 27 ∧ (4 / 27 : ℝ) < 0.529134 ^ 3 := by
  constructor <;> norm_num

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

end Window

end QEG.PaperIV.ShadowN

namespace QEG.PaperIV.ShadowN
open Filter Topology Asymptotics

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

end QEG.PaperIV.ShadowN

namespace QEG.PaperIV.ShadowN

section Window
variable {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036)
include h1 h2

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
end QEG.PaperIV.ShadowN
