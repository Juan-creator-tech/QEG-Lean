module

public import Mathlib

/-!
# Paper IV, Theorem 13.8: photon-sphere root (neutral copy of the photon part of `Numerics`)
-/

@[expose] public section

open Real Finset

namespace QEG.PaperIV.ShadowN

lemma exp_enclosure {y : ℝ} (hy : |y| ≤ 1) (n : ℕ) (hn : 0 < n) :
    (∑ m ∈ range n, y ^ m / m.factorial) - |y| ^ n * (n.succ / (n.factorial * n)) ≤ exp y ∧
    exp y ≤ (∑ m ∈ range n, y ^ m / m.factorial) + |y| ^ n * (n.succ / (n.factorial * n)) := by
  have := Real.exp_bound hy hn
  rw [abs_le] at this
  constructor <;> linarith [this.1, this.2]

/-- `wienG x = 5(1 - e^{-x}) - x`. -/

noncomputable def hph (y : ℝ) : ℝ := √(3 / 2) * y ^ 5 - y ^ 6

lemma ph_c_sq : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
lemma ph_c_pos : 0 < √(3 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)

/-- `h(y) = c y⁵ - y⁶` decreases strictly on `y ≥ 5c/6`. -/
lemma hph_anti : StrictAntiOn hph (Set.Ici (5 * √(3 / 2) / 6)) := by
  have hc := ph_c_pos
  apply strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold hph; fun_prop)
  intro y hy
  rw [interior_Ici, Set.mem_Ioi] at hy
  have hd : HasDerivAt hph (√(3 / 2) * (5 * y ^ 4) - 6 * y ^ 5) y := by
    unfold hph
    exact ((hasDerivAt_pow 5 y).const_mul _).sub (hasDerivAt_pow 6 y) |>.congr_deriv (by simp)
  rw [hd.deriv]
  have hy0 : 0 < y := lt_trans (by positivity) hy
  have : √(3 / 2) * (5 * y ^ 4) - 6 * y ^ 5 = y ^ 4 * (5 * √(3 / 2) - 6 * y) := by ring
  rw [this]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- Photon-sphere equation in the root variable `y = √x`. -/
lemma photon_iff {u y : ℝ} (hu : 0 ≤ u) (hy : 0 < y) :
    2 * ((y ^ 2) ^ 3 + u) ^ 2 = 3 * (y ^ 2) ^ 5 ↔ u = hph y := by
  have hc := ph_c_pos
  have hc2 := ph_c_sq
  unfold hph
  constructor
  · intro h
    have hpos : 0 < (y ^ 2) ^ 3 + u := by positivity
    have : ((y ^ 2) ^ 3 + u) ^ 2 = (√(3 / 2) * y ^ 5) ^ 2 := by rw [mul_pow, hc2]; nlinarith
    have := (pow_left_inj₀ hpos.le (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp this
    nlinarith
  · intro h
    rw [h]
    have : (y ^ 2) ^ 3 + (√(3 / 2) * y ^ 5 - y ^ 6) = √(3 / 2) * y ^ 5 := by ring
    rw [this, mul_pow, hc2]; ring

/-- Unique outer photon sphere: for `0 ≤ u ≤ 4/27` the equation `2(x³+u)² = 3x⁵` has exactly one root
with `x > 25/24`, and it satisfies `x ≤ 3/2`. -/
theorem photon_outer_root {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 4 / 27) :
    ∃! x : ℝ, 25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2 := by
  have hc := ph_c_pos
  have hc2 := ph_c_sq
  set c := √(3 / 2 : ℝ)
  set y0 := 5 * c / 6
  have hy0sq : y0 ^ 2 = 25 / 24 := by simp only [y0]; rw [div_pow, mul_pow, hc2]; norm_num
  have hy0 : 0 < y0 := by positivity
  have hcy : y0 ≤ c := by simp only [y0]; linarith
  have hh0 : hph y0 = 3125 / 13824 := by
    unfold hph
    have e5 : y0 ^ 5 = y0 * (y0 ^ 2) ^ 2 := by ring
    have e6 : y0 ^ 6 = (y0 ^ 2) ^ 3 := by ring
    rw [e5, e6, hy0sq]; simp only [y0]
    have : c * (5 * c / 6) = 5 * c ^ 2 / 6 := by ring
    rw [show c * (5 * c / 6 * (25 / 24) ^ 2) = 5 * c ^ 2 / 6 * (25 / 24) ^ 2 by ring, hc2]
    norm_num
  have hhc : hph c = 0 := by unfold hph; ring
  obtain ⟨y, hy, hyu⟩ := intermediate_value_Icc' hcy (by unfold hph; fun_prop : Continuous hph).continuousOn
    (show u ∈ Set.Icc (hph c) (hph y0) from ⟨by rw [hhc]; exact hu0, by rw [hh0]; linarith⟩)
  have hypos : 0 < y := lt_of_lt_of_le hy0 hy.1
  have hyne : y ≠ y0 := by intro h; rw [h, hh0] at hyu; linarith
  have hylt : y0 < y := lt_of_le_of_ne hy.1 (Ne.symm hyne)
  refine ⟨y ^ 2, ⟨?_, (photon_iff hu0 hypos).mpr hyu.symm, ?_⟩, ?_⟩
  · rw [← hy0sq]; exact pow_lt_pow_left₀ hylt hy0.le (by norm_num)
  · have := pow_le_pow_left₀ hypos.le hy.2 2; rw [hc2] at this; exact this
  · rintro x ⟨hx, hxe, -⟩
    have hx0 : 0 < x := by linarith
    have hsx := Real.sq_sqrt hx0.le
    have hsy : y0 < √x := by
      rw [← Real.sqrt_sq hy0.le, hy0sq]; exact Real.sqrt_lt_sqrt (by norm_num) hx
    rw [← hsx] at hxe
    have h1 := (photon_iff hu0 (Real.sqrt_pos.mpr hx0)).mp hxe
    have : √x = y := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hph_anti (Set.mem_Ici.mpr hsy.le) (Set.mem_Ici.mpr hylt.le) h; linarith
      · have := hph_anti (Set.mem_Ici.mpr hylt.le) (Set.mem_Ici.mpr hsy.le) h; linarith
    rw [← hsx, this]

/-- Extremal endpoint `u = 4/27`: the outer root satisfies `1.32618024901 < x_ph < 1.32618024902`,
the impact parameter `b/r_s = x/√(1 - x²/(x³+u))` lies in `(2.4584671816, 2.4584671818)` (so
`b c²/(G M) = 2 b/r_s ∈ (4.9169343632, 4.9169343636)`), and the fractional shadow change
`Δ = b/b_Schw - 1` lies in `(-0.0537356, -0.0537355)`. -/
theorem photon_endpoint {x : ℝ} (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + 4 / 27) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    let b := x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27))
    (1.32618024901 < x ∧ x < 1.32618024902) ∧ (2.4584671816 < b ∧ b < 2.4584671818) ∧
    (-0.0537356 < b / (3 * √3 / 2) - 1 ∧ b / (3 * √3 / 2) - 1 < -0.0537355) := by
  intro b
  set P : ℝ → ℝ := fun x => 2 * (x ^ 3 + 4 / 27) ^ 2 - 3 * x ^ 5
  have hP1 : P 1.32618024901 < 0 := by norm_num [P]
  have hP2 : 0 < P 1.32618024902 := by norm_num [P]
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (show (1.32618024901 : ℝ) ≤ 1.32618024902 by norm_num)
    (by fun_prop : Continuous P).continuousOn (show (0:ℝ) ∈ Set.Ioo (P 1.32618024901) (P 1.32618024902)
      from ⟨hP1, hP2⟩)
  have hzeq : 2 * (z ^ 3 + 4 / 27) ^ 2 = 3 * z ^ 5 := by simp only [P] at hz0; linarith
  obtain ⟨w, -, hw⟩ := photon_outer_root (u := 4 / 27) (by norm_num) le_rfl
  have hxz : x = z := (hw x hx).trans (hw z ⟨by linarith [hz.1], hzeq, by linarith [hz.2]⟩).symm
  subst hxz
  have hx1 := hz.1
  have hx2 := hz.2
  have hxpos : 0 < x := by linarith
  have hd : 0 < x ^ 3 + 4 / 27 := by positivity
  -- b² = N/D
  have hD1 : x ^ 3 + 4 / 27 - x ^ 2 ≤ (1.32618024902 : ℝ) ^ 3 + 4 / 27 - 1.32618024901 ^ 2 := by
    have := pow_le_pow_left₀ hxpos.le hx2.le 3
    have := pow_le_pow_left₀ (by norm_num) hx1.le 2
    linarith
  have hD2 : (1.32618024901 : ℝ) ^ 3 + 4 / 27 - 1.32618024902 ^ 2 ≤ x ^ 3 + 4 / 27 - x ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hx1.le 3
    have := pow_le_pow_left₀ hxpos.le hx2.le 2
    linarith
  have hDpos : 0 < x ^ 3 + 4 / 27 - x ^ 2 := lt_of_lt_of_le (by norm_num) hD2
  have hN1 : (1.32618024901 : ℝ) ^ 2 * (1.32618024901 ^ 3 + 4 / 27) ≤ x ^ 2 * (x ^ 3 + 4 / 27) := by
    have a := pow_le_pow_left₀ (by norm_num) hx1.le 2
    have c := pow_le_pow_left₀ (by norm_num) hx1.le 3
    exact mul_le_mul a (by linarith) (by positivity) (by positivity)
  have hN2 : x ^ 2 * (x ^ 3 + 4 / 27) ≤ (1.32618024902 : ℝ) ^ 2 * (1.32618024902 ^ 3 + 4 / 27) := by
    have a := pow_le_pow_left₀ hxpos.le hx2.le 2
    have c := pow_le_pow_left₀ hxpos.le hx2.le 3
    exact mul_le_mul a (by linarith) (by positivity) (by positivity)
  have hf : 1 - x ^ 2 / (x ^ 3 + 4 / 27) = (x ^ 3 + 4 / 27 - x ^ 2) / (x ^ 3 + 4 / 27) := by
    field_simp
  have hfpos : 0 < 1 - x ^ 2 / (x ^ 3 + 4 / 27) := by rw [hf]; positivity
  have hb2 : b ^ 2 = x ^ 2 * (x ^ 3 + 4 / 27) / (x ^ 3 + 4 / 27 - x ^ 2) := by
    simp only [b]; rw [div_pow, Real.sq_sqrt hfpos.le, hf]; field_simp
  have hbpos : 0 < b := div_pos hxpos (Real.sqrt_pos.mpr hfpos)
  have hb_lo : 2.4584671816 < b := by
    rw [← abs_of_pos hbpos, ← Real.sqrt_sq_eq_abs, hb2, Real.lt_sqrt (by norm_num),
      lt_div_iff₀ hDpos]
    nlinarith
  have hb_hi : b < 2.4584671818 := by
    rw [← abs_of_pos hbpos, ← Real.sqrt_sq_eq_abs, hb2, Real.sqrt_lt' (by norm_num),
      div_lt_iff₀ hDpos]
    nlinarith
  have hs1 : (1.7320508075 : ℝ) < √3 := by
    rw [show (1.7320508075 : ℝ) = √(1.7320508075 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : √3 < (1.7320508076 : ℝ) := by
    rw [show (1.7320508076 : ℝ) = √(1.7320508076 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨⟨hx1, hx2⟩, ⟨hb_lo, hb_hi⟩, ⟨?_, ?_⟩⟩
  · have : -0.0537356 + 1 < b / (3 * √3 / 2) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have : b / (3 * √3 / 2) < -0.0537355 + 1 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith


end QEG.PaperIV.ShadowN
