module

public import Mathlib
public import QEG.PaperIV.PhotonRootN

/-! Neutral copy of `PhotonSeries` (imports only neutral modules).

# Paper IV: series of the photon sphere and of the shadow

Explicit-constant forms of the `O(u³)` series of the photon-sphere theorem, for `0 < u ≤ 1/100`:

* `photon_series`: `|x_ph - (3/2 - 8u/9 - 32u²/27)| < 5u³`;
* `shadow_series`: `|b/r_s - (3√3/2)(1 - 8u/27 - 224u²/729)| ≤ 10u³`;
* `photon_root_anti`: the outer photon sphere moves inward strictly as `u` grows.

The proofs bracket the root by the sign of the photon polynomial at `p(u) ± 5u³`, with the exact
residual `P(p(u)) = u³ r(u)` and a lower bound for the difference quotient.
-/

@[expose] public section

open Real

namespace QEG.PaperIV.ShadowN

lemma mono_bounds {a b lo hi : ℝ} (hl : 0 ≤ lo) (ha1 : lo ≤ a) (ha2 : a ≤ hi) (hb1 : lo ≤ b)
    (hb2 : b ≤ hi) (i j : ℕ) : lo ^ (i + j) ≤ a ^ i * b ^ j ∧ a ^ i * b ^ j ≤ hi ^ (i + j) := by
  have ha0 : 0 ≤ a := hl.trans ha1
  have hb0 : 0 ≤ b := hl.trans hb1
  rw [pow_add, pow_add]
  constructor
  · exact mul_le_mul (pow_le_pow_left₀ hl ha1 i) (pow_le_pow_left₀ hl hb1 j) (pow_nonneg hl j)
      (pow_nonneg ha0 i)
  · exact mul_le_mul (pow_le_pow_left₀ ha0 ha2 i) (pow_le_pow_left₀ hb0 hb2 j) (pow_nonneg hb0 j)
      (pow_nonneg (ha0.trans ha2) i)

/-- The photon polynomial `P(x) = 2(x³+u)² - 3x⁵`. -/
noncomputable def photonP (u x : ℝ) : ℝ := 2 * (x ^ 3 + u) ^ 2 - 3 * x ^ 5

/-- Its difference quotient. -/
noncomputable def photonS (u a b : ℝ) : ℝ :=
  2 * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) +
    4 * u * (a ^ 2 + a * b + b ^ 2) - 3 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)

lemma photon_shift (u b δ : ℝ) : photonP u (b + δ) = photonP u b + δ * photonS u (b + δ) b := by
  unfold photonP photonS; ring

/-- Difference quotient of the photon polynomial `P(x) = 2(x³+u)² - 3x⁵`. -/
lemma photon_diff (a b u : ℝ) :
    (2 * (a ^ 3 + u) ^ 2 - 3 * a ^ 5) - (2 * (b ^ 3 + u) ^ 2 - 3 * b ^ 5) = (a - b) *
      (2 * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) +
        4 * u * (a ^ 2 + a * b + b ^ 2) -
        3 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4)) := by ring

lemma photon_S_pos {a b u : ℝ} (hu : 0 ≤ u) (ha1 : 1.49 ≤ a) (ha2 : a ≤ 1.51) (hb1 : 1.49 ≤ b)
    (hb2 : b ≤ 1.51) :
    10 ≤ 2 * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) +
        4 * u * (a ^ 2 + a * b + b ^ 2) -
        3 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by
  have m := fun i j => mono_bounds (by norm_num) ha1 ha2 hb1 hb2 i j
  have h50 := m 5 0; have h41 := m 4 1; have h32 := m 3 2; have h23 := m 2 3; have h14 := m 1 4
  have h05 := m 0 5; have h40 := m 4 0; have h31 := m 3 1; have h22 := m 2 2; have h13 := m 1 3
  have h04 := m 0 4
  simp only [pow_zero, mul_one, one_mul, pow_one] at *
  have hq : 0 ≤ 4 * u * (a ^ 2 + a * b + b ^ 2) := by
    have : 0 ≤ a := by linarith
    have : 0 ≤ b := by linarith
    positivity
  norm_num at *
  linarith [h50.1, h41.1, h32.1, h23.1, h14.1, h05.1, h40.2, h31.2, h22.2, h13.2, h04.2]

/-- The photon polynomial at the second-order series is `u³ r(u)`. -/
lemma photon_residual (u : ℝ) :
    let p := 3 / 2 - 8 / 9 * u - 32 / 27 * u ^ 2
    2 * (p ^ 3 + u) ^ 2 - 3 * p ^ 5 = u ^ 3 * (2147483648 * u ^ 9 / 387420489 +
      1073741824 * u ^ 8 / 43046721 + 167772160 * u ^ 7 / 14348907 - 1216348160 * u ^ 6 / 14348907 -
      131072000 * u ^ 5 / 1594323 + 63569920 * u ^ 4 / 531441 + 62603264 * u ^ 3 / 531441 -
      1914880 * u ^ 2 / 19683 - 4480 * u / 81 + 1120 / 27) := by
  intro p; simp only [p]; ring

lemma photon_r_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) :
    0 ≤ 2147483648 * u ^ 9 / 387420489 +
      1073741824 * u ^ 8 / 43046721 + 167772160 * u ^ 7 / 14348907 - 1216348160 * u ^ 6 / 14348907 -
      131072000 * u ^ 5 / 1594323 + 63569920 * u ^ 4 / 531441 + 62603264 * u ^ 3 / 531441 -
      1914880 * u ^ 2 / 19683 - 4480 * u / 81 + 1120 / 27 ∧
    2147483648 * u ^ 9 / 387420489 +
      1073741824 * u ^ 8 / 43046721 + 167772160 * u ^ 7 / 14348907 - 1216348160 * u ^ 6 / 14348907 -
      131072000 * u ^ 5 / 1594323 + 63569920 * u ^ 4 / 531441 + 62603264 * u ^ 3 / 531441 -
      1914880 * u ^ 2 / 19683 - 4480 * u / 81 + 1120 / 27 ≤ 45 := by
  have hle : ∀ k : ℕ, 1 ≤ k → u ^ k ≤ u := fun k hk => by
    calc u ^ k ≤ u ^ 1 := pow_le_pow_of_le_one hu0 (by linarith) hk
      _ = u := pow_one u
  have h9 := hle 9 (by norm_num); have h8 := hle 8 (by norm_num); have h7 := hle 7 (by norm_num)
  have h6 := hle 6 (by norm_num); have h5 := hle 5 (by norm_num); have h4 := hle 4 (by norm_num)
  have h3 := hle 3 (by norm_num); have h2 := hle 2 (by norm_num)
  have p9 := pow_nonneg hu0 9; have p8 := pow_nonneg hu0 8; have p7 := pow_nonneg hu0 7
  have p6 := pow_nonneg hu0 6; have p5 := pow_nonneg hu0 5; have p4 := pow_nonneg hu0 4
  have p3 := pow_nonneg hu0 3; have p2 := pow_nonneg hu0 2
  constructor <;> linarith

/-- **Series of the outer photon sphere.** For `0 < u ≤ 1/100` the outer root satisfies
`|x_ph - (3/2 - 8u/9 - 32u²/27)| < 5 u³`. -/
theorem photon_series {u x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 100)
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    |x - (3 / 2 - 8 / 9 * u - 32 / 27 * u ^ 2)| < 5 * u ^ 3 := by
  set p := 3 / 2 - 8 / 9 * u - 32 / 27 * u ^ 2 with hp
  have hu3 : 0 < u ^ 3 := pow_pos hu0 3
  have hu2 : u ^ 2 ≤ u / 100 := by nlinarith
  have hu3' : u ^ 3 ≤ u / 10000 := by nlinarith
  have hp1 : 1.49 ≤ p - 5 * u ^ 3 := by simp only [hp]; nlinarith
  have hp2 : p + 5 * u ^ 3 < 3 / 2 := by simp only [hp]; nlinarith
  obtain ⟨r0, r45⟩ := photon_r_bounds hu0.le hu1
  have hPp := photon_residual u
  simp only at hPp
  set r := 2147483648 * u ^ 9 / 387420489 +
      1073741824 * u ^ 8 / 43046721 + 167772160 * u ^ 7 / 14348907 - 1216348160 * u ^ 6 / 14348907 -
      131072000 * u ^ 5 / 1594323 + 63569920 * u ^ 4 / 531441 + 62603264 * u ^ 3 / 531441 -
      1914880 * u ^ 2 / 19683 - 4480 * u / 81 + 1120 / 27
  have hPp' : photonP u p = u ^ 3 * r := hPp
  have hup : 0 < photonP u (p + 5 * u ^ 3) := by
    have hS := photon_S_pos hu0.le (a := p + 5 * u ^ 3) (b := p) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hS' : 10 ≤ photonS u (p + 5 * u ^ 3) p := hS
    rw [photon_shift, hPp']
    nlinarith
  have hdown : photonP u (p + -(5 * u ^ 3)) < 0 := by
    have hS := photon_S_pos hu0.le (a := p + -(5 * u ^ 3)) (b := p) (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hS' : 10 ≤ photonS u (p + -(5 * u ^ 3)) p := hS
    rw [photon_shift, hPp']
    nlinarith
  set P : ℝ → ℝ := fun x => photonP u x
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo (show p + -(5 * u ^ 3) ≤ p + 5 * u ^ 3 by linarith)
    (by simp only [P, photonP]; fun_prop : Continuous P).continuousOn
      (show (0:ℝ) ∈ Set.Ioo (P (p + -(5 * u ^ 3))) (P (p + 5 * u ^ 3)) from ⟨hdown, hup⟩)
  obtain ⟨w, -, hw⟩ := photon_outer_root hu0.le (by linarith)
  have hzeq : 2 * (z ^ 3 + u) ^ 2 = 3 * z ^ 5 := by simp only [P, photonP] at hz0; linarith
  have hxz : x = z := (hw x hx).trans (hw z ⟨by linarith [hz.1], hzeq, by linarith [hz.2]⟩).symm
  rw [hxz, abs_lt]; constructor <;> linarith [hz.1, hz.2]

end QEG.PaperIV.ShadowN

namespace QEG.PaperIV.ShadowN

/-- `F(x) = x²(x³+u) - T(u)(x³+u-x²)` with `T = (27/4)(1 - 8u/27 - 224u²/729)²`. -/
noncomputable def shadowT (u : ℝ) : ℝ := 27 / 4 * (1 - 8 / 27 * u - 224 / 729 * u ^ 2) ^ 2
noncomputable def shadowF (u x : ℝ) : ℝ := x ^ 2 * (x ^ 3 + u) - shadowT u * (x ^ 3 + u - x ^ 2)
noncomputable def shadowQ (u a b : ℝ) : ℝ :=
  (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) + u * (a + b) -
    shadowT u * ((a ^ 2 + a * b + b ^ 2) - (a + b))

lemma shadow_shift (u b δ : ℝ) :
    shadowF u (b + δ) = shadowF u b + δ * shadowQ u (b + δ) b := by
  unfold shadowF shadowQ; ring

lemma shadow_residual (u : ℝ) :
    shadowF u (3 / 2 - 8 / 9 * u - 32 / 27 * u ^ 2) = u ^ 3 * (-494927872 * u ^ 7 / 387420489 -
      186646528 * u ^ 6 / 43046721 - 4849664 * u ^ 5 / 4782969 + 110624768 * u ^ 4 / 14348907 +
      8611840 * u ^ 3 / 1594323 + 149248 * u ^ 2 / 59049 - 800 * u / 2187 - 80 / 9) := by
  unfold shadowF shadowT; ring

lemma shadowT_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) :
    6.7 ≤ shadowT u ∧ shadowT u ≤ 27 / 4 ∧ 0.99 ≤ 1 - 8 / 27 * u - 224 / 729 * u ^ 2 := by
  have h2 : u ^ 2 ≤ u / 100 := by nlinarith
  have hc : 0.99 ≤ 1 - 8 / 27 * u - 224 / 729 * u ^ 2 := by nlinarith
  have hc1 : 1 - 8 / 27 * u - 224 / 729 * u ^ 2 ≤ 1 := by nlinarith
  unfold shadowT
  refine ⟨by nlinarith, by nlinarith, hc⟩

lemma shadowQ_abs {u a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) (ha1 : 1.49 ≤ a) (ha2 : a ≤ 1.51)
    (hb1 : 1.49 ≤ b) (hb2 : b ≤ 1.51) : |shadowQ u a b| ≤ 3 := by
  have m := fun i j => mono_bounds (by norm_num) ha1 ha2 hb1 hb2 i j
  have h40 := m 4 0; have h31 := m 3 1; have h22 := m 2 2; have h13 := m 1 3; have h04 := m 0 4
  have h20 := m 2 0; have h11 := m 1 1; have h02 := m 0 2
  simp only [pow_zero, mul_one, one_mul, pow_one] at *
  norm_num at *
  obtain ⟨t1, t2, -⟩ := shadowT_bounds hu0 hu1
  have hq : 2.98 ≤ (a ^ 2 + a * b + b ^ 2) - (a + b) := by linarith
  have hq2 : (a ^ 2 + a * b + b ^ 2) - (a + b) ≤ 3.88 := by linarith
  have hTq1 : 6.7 * 2.98 ≤ shadowT u * ((a ^ 2 + a * b + b ^ 2) - (a + b)) :=
    mul_le_mul t1 hq (by norm_num) (by linarith)
  have hTq2 : shadowT u * ((a ^ 2 + a * b + b ^ 2) - (a + b)) ≤ 27 / 4 * 3.88 :=
    mul_le_mul t2 hq2 (by linarith) (by norm_num)
  unfold shadowQ
  rw [abs_le]
  constructor <;> nlinarith

lemma shadow_r2_abs {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) :
    |(-494927872 * u ^ 7 / 387420489 -
      186646528 * u ^ 6 / 43046721 - 4849664 * u ^ 5 / 4782969 + 110624768 * u ^ 4 / 14348907 +
      8611840 * u ^ 3 / 1594323 + 149248 * u ^ 2 / 59049 - 800 * u / 2187 - 80 / 9 : ℝ)| ≤ 10 := by
  have hle : ∀ k : ℕ, 1 ≤ k → u ^ k ≤ u := fun k hk => by
    calc u ^ k ≤ u ^ 1 := pow_le_pow_of_le_one hu0 (by linarith) hk
      _ = u := pow_one u
  have h7 := hle 7 (by norm_num); have h6 := hle 6 (by norm_num); have h5 := hle 5 (by norm_num)
  have h4 := hle 4 (by norm_num); have h3 := hle 3 (by norm_num); have h2 := hle 2 (by norm_num)
  have p7 := pow_nonneg hu0 7; have p6 := pow_nonneg hu0 6; have p5 := pow_nonneg hu0 5
  have p4 := pow_nonneg hu0 4; have p3 := pow_nonneg hu0 3; have p2 := pow_nonneg hu0 2
  rw [abs_le]; constructor <;> linarith

/-- **Series of the shadow impact parameter.** For `0 < u ≤ 1/100`,
`|b/r_s - (3√3/2)(1 - 8u/27 - 224u²/729)| ≤ 10 u³`. -/
theorem shadow_series {u x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 100)
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    |x / √(1 - x ^ 2 / (x ^ 3 + u)) - 3 * √3 / 2 * (1 - 8 / 27 * u - 224 / 729 * u ^ 2)| ≤
      10 * u ^ 3 := by
  have hs := photon_series hu0 hu1 hx
  set p := 3 / 2 - 8 / 9 * u - 32 / 27 * u ^ 2 with hp
  have hu3 : 0 < u ^ 3 := pow_pos hu0 3
  have hu2 : u ^ 2 ≤ u / 100 := by nlinarith
  have hu3' : u ^ 3 ≤ u / 10000 := by nlinarith
  have hp1 : 1.49 ≤ p - 5 * u ^ 3 := by simp only [hp]; nlinarith
  have hp2 : p ≤ 3 / 2 := by simp only [hp]; nlinarith
  rw [abs_lt] at hs
  have hx1 : 1.49 ≤ x := by linarith [hs.1]
  have hx2 : x ≤ 1.51 := by linarith [hs.2]
  set δ := x - p
  have hxδ : x = p + δ := by simp only [δ]; ring
  -- |F(x)| ≤ 25 u³
  have hF : |shadowF u x| ≤ 25 * u ^ 3 := by
    rw [hxδ, shadow_shift, hp, shadow_residual, ← hp]
    have hQ := shadowQ_abs (a := p + δ) (b := p) hu0.le hu1 (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hr := shadow_r2_abs hu0.le hu1
    have hδ : |δ| ≤ 5 * u ^ 3 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |u ^ 3 * _ + δ * shadowQ u (p + δ) p|
        ≤ |u ^ 3 * _| + |δ * shadowQ u (p + δ) p| := abs_add_le _ _
      _ ≤ u ^ 3 * 10 + 5 * u ^ 3 * 3 := by
          rw [abs_mul, abs_mul, abs_of_pos hu3]
          gcongr
      _ ≤ 25 * u ^ 3 := by linarith
  -- b² = N/D and b² - T = F/D
  have hxpos : 0 < x := by linarith
  have hd : 0 < x ^ 3 + u := by positivity
  have hD : 1 ≤ x ^ 3 + u - x ^ 2 := by
    have : x ^ 2 * (x - 1) ≥ 1.49 ^ 2 * 0.49 := by
      have := pow_le_pow_left₀ (by norm_num) hx1 2
      nlinarith
    nlinarith
  have hf : 1 - x ^ 2 / (x ^ 3 + u) = (x ^ 3 + u - x ^ 2) / (x ^ 3 + u) := by field_simp
  have hfpos : 0 < 1 - x ^ 2 / (x ^ 3 + u) := by rw [hf]; positivity
  set b := x / √(1 - x ^ 2 / (x ^ 3 + u))
  have hb2 : b ^ 2 = x ^ 2 * (x ^ 3 + u) / (x ^ 3 + u - x ^ 2) := by
    simp only [b]; rw [div_pow, Real.sq_sqrt hfpos.le, hf]; field_simp
  have hbpos : 0 < b := div_pos hxpos (Real.sqrt_pos.mpr hfpos)
  obtain ⟨-, -, hc⟩ := shadowT_bounds hu0.le hu1
  set c := 1 - 8 / 27 * u - 224 / 729 * u ^ 2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 1.73 ≤ √3 := by
    rw [show (1.73 : ℝ) = √(1.73 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  set s := 3 * √3 / 2 * c
  have hspos : 2.5 ≤ s := by simp only [s]; nlinarith
  have hsT : s ^ 2 = shadowT u := by simp only [s, shadowT]; rw [mul_pow, div_pow, mul_pow, h3]; ring
  have hdiff : b ^ 2 - s ^ 2 = shadowF u x / (x ^ 3 + u - x ^ 2) := by
    rw [hb2, hsT]; unfold shadowF; field_simp
  have hbs : |b ^ 2 - s ^ 2| ≤ 25 * u ^ 3 := by
    rw [hdiff, abs_div, abs_of_pos (by linarith : (0:ℝ) < x ^ 3 + u - x ^ 2)]
    calc |shadowF u x| / (x ^ 3 + u - x ^ 2) ≤ |shadowF u x| / 1 := by gcongr
      _ ≤ 25 * u ^ 3 := by rw [div_one]; exact hF
  have hfac : b - s = (b ^ 2 - s ^ 2) / (b + s) := by
    field_simp; ring
  rw [hfac, abs_div, abs_of_pos (by linarith : (0:ℝ) < b + s)]
  calc |b ^ 2 - s ^ 2| / (b + s) ≤ 25 * u ^ 3 / 2.5 := by
        apply div_le_div₀ (by positivity) hbs (by norm_num) (by linarith)
    _ = 10 * u ^ 3 := by ring

end QEG.PaperIV.ShadowN

namespace QEG.PaperIV.ShadowN

/-- The outer photon sphere moves inward strictly as `u` grows. -/
theorem photon_root_anti {u₁ u₂ x₁ x₂ : ℝ} (hu1 : 0 ≤ u₁) (h12 : u₁ < u₂)
    (hx₁ : 25 / 24 < x₁ ∧ 2 * (x₁ ^ 3 + u₁) ^ 2 = 3 * x₁ ^ 5)
    (hx₂ : 25 / 24 < x₂ ∧ 2 * (x₂ ^ 3 + u₂) ^ 2 = 3 * x₂ ^ 5) : x₂ < x₁ := by
  have hu2 : 0 ≤ u₂ := by linarith
  have hp1 : 0 < x₁ := by linarith
  have hp2 : 0 < x₂ := by linarith
  have e1 : 2 * ((√x₁ ^ 2) ^ 3 + u₁) ^ 2 = 3 * (√x₁ ^ 2) ^ 5 := by
    rw [Real.sq_sqrt hp1.le]; exact hx₁.2
  have e2 : 2 * ((√x₂ ^ 2) ^ 3 + u₂) ^ 2 = 3 * (√x₂ ^ 2) ^ 5 := by
    rw [Real.sq_sqrt hp2.le]; exact hx₂.2
  have h1 := (photon_iff hu1 (Real.sqrt_pos.mpr hp1)).mp e1
  have h2 := (photon_iff hu2 (Real.sqrt_pos.mpr hp2)).mp e2
  have hy0 : 0 < 5 * √(3 / 2 : ℝ) / 6 := by positivity
  have hy0sq : (5 * √(3 / 2 : ℝ) / 6) ^ 2 = 25 / 24 := by
    rw [div_pow, mul_pow, ph_c_sq]; norm_num
  have hs : ∀ x : ℝ, 25 / 24 < x → 5 * √(3 / 2 : ℝ) / 6 < √x := fun x hx => by
    rw [← Real.sqrt_sq hy0.le, hy0sq]; exact Real.sqrt_lt_sqrt (by norm_num) hx
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with h | h
  · rw [← h] at h2; linarith
  · have := hph_anti (Set.mem_Ici.mpr (hs x₁ hx₁.1).le) (Set.mem_Ici.mpr (hs x₂ hx₂.1).le)
      (Real.sqrt_lt_sqrt hp1.le h)
    linarith

end QEG.PaperIV.ShadowN
