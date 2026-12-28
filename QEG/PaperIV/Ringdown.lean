module

public import Mathlib
public import QEG.PaperIV.PhotonSeriesN

/-!
# Paper IV, §13: test-field ringdown of the regular core

Scale invariance of the radial problem, the eikonal (WKB) peak algebra, the closed form of the
Lyapunov rate on the photon sphere, its small-`u` series and the endpoint values.
The WKB quantization condition itself (Schutz–Will) is cited.
-/

@[expose] public section

open Real

namespace QEG.PaperIV.Ringdown

/-- Metric function in the scaled variable `x = r/r_s`. -/
noncomputable def fx (u x : ℝ) : ℝ := 1 - x ^ 2 / (x ^ 3 + u)
noncomputable def fx1 (u x : ℝ) : ℝ := (x ^ 4 - 2 * x * u) / (x ^ 3 + u) ^ 2
noncomputable def fx2 (u x : ℝ) : ℝ := -2 * (u ^ 2 - 7 * u * x ^ 3 + x ^ 6) / (x ^ 3 + u) ^ 3

/-- **Scale invariance** (part (i)): with `r_c = ηr_s`, `f(r_sx) = fx(η³, x)`, and the
`r`-derivative at `r_sx` is `fx'(x)/r_s`; hence `r_s²V(r_sx) = fx·(ℓ(ℓ+1)/x² + fx'/x)` depends on
`x`, `u`, `ℓ` alone. -/
theorem scale_radial {rs η x : ℝ} (hrs : 0 < rs) (hη : 0 < η) (hx : 0 < x) (l : ℝ) :
    (1 - rs * (rs * x) ^ 2 / ((rs * x) ^ 3 + (η * rs) ^ 3)) = fx (η ^ 3) x ∧
      rs ^ 2 * ((1 - rs * (rs * x) ^ 2 / ((rs * x) ^ 3 + (η * rs) ^ 3)) *
        (l * (l + 1) / (rs * x) ^ 2 + (fx1 (η ^ 3) x / rs) / (rs * x))) =
      fx (η ^ 3) x * (l * (l + 1) / x ^ 2 + fx1 (η ^ 3) x / x) := by
  have h1 : (1 - rs * (rs * x) ^ 2 / ((rs * x) ^ 3 + (η * rs) ^ 3)) = fx (η ^ 3) x := by
    unfold fx; field_simp
  refine ⟨h1, ?_⟩
  rw [h1]; field_simp

/-- The derivatives of `fx`. -/
theorem fx_derivs {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) :
    HasDerivAt (fx u) (fx1 u x) x ∧ HasDerivAt (fx1 u) (fx2 u x) x := by
  have hD : x ^ 3 + u ≠ 0 := by positivity
  have e0 : fx u = fun y => 1 - y ^ 2 / (y ^ 3 + u) := by funext y; rfl
  have e1 : fx1 u = fun y => (y ^ 4 - 2 * y * u) / (y ^ 3 + u) ^ 2 := by funext y; rfl
  constructor
  · rw [e0]
    have := ((hasDerivAt_pow 2 x).div ((hasDerivAt_pow 3 x).add_const u) hD).const_sub 1
    convert this using 1; unfold fx1; field_simp; ring
  · rw [e1]
    have hn : HasDerivAt (fun y : ℝ => y ^ 4 - 2 * y * u) (4 * x ^ 3 - 2 * u) x := by
      have := (hasDerivAt_pow 4 x).sub (((hasDerivAt_id x).const_mul 2).mul_const u)
      convert this using 1
      · funext y; simp
      · simp
    have hd : HasDerivAt (fun y : ℝ => (y ^ 3 + u) ^ 2) (2 * (x ^ 3 + u) * (3 * x ^ 2)) x := by
      have := ((hasDerivAt_pow 3 x).add_const u).pow 2
      convert this using 1
      · simp
    have := hn.div hd (pow_ne_zero 2 hD)
    convert this using 1
    unfold fx2; field_simp; ring

/-- **Eikonal peak** (part (ii)): at a critical point of `f/r²` (`f' = 2f/r`),
`∂²(f/r²) = f''/r² − 2f/r⁴`; and at a critical point of `V` in `r`, `d²V/dr_*² = f²V''`
(since `d/dr_* = f d/dr`). -/
theorem eikonal_peak {r f f1 f2 V1 V2 : ℝ} (hr : r ≠ 0) (hc : f1 = 2 * f / r) (hV : V1 = 0) :
    (f2 * r ^ 2 - 4 * r * f1 + 6 * f) / r ^ 4 = f2 / r ^ 2 - 2 * f / r ^ 4 ∧
      f * (f1 * V1 + f * V2) = f ^ 2 * V2 := by
  constructor
  · rw [hc]; field_simp; ring
  · rw [hV]; ring

/-- **The WKB damping rate**: with `ℓ' = ℓ + 1/2`, `V₀ = ℓ'²f/r²` and
`d²V/dr_*² = ℓ'²f²(f''/r² − 2f/r⁴)`, the imaginary part `(n + 1/2)·c√(−2V'')/(2√V₀)` per unit
`n + 1/2` is `c√(f(2f − r²f'')/(2r²))`, `ℓ'` cancelling. -/
theorem wkb_rate {c r f f2 l : ℝ} (hc : 0 < c) (hr : 0 < r) (hf : 0 < f) (hl : 0 < l)
    (hpos : 0 ≤ 2 * f - r ^ 2 * f2) :
    c * √(-2 * (l ^ 2 * f ^ 2 * (f2 / r ^ 2 - 2 * f / r ^ 4))) / (2 * √(l ^ 2 * f / r ^ 2)) =
      c * √(f * (2 * f - r ^ 2 * f2) / (2 * r ^ 2)) := by
  have e1 : -2 * (l ^ 2 * f ^ 2 * (f2 / r ^ 2 - 2 * f / r ^ 4)) =
      (2 * √(l ^ 2 * f / r ^ 2)) ^ 2 * (f * (2 * f - r ^ 2 * f2) / (2 * r ^ 2)) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
  rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have : 0 < 2 * √(l ^ 2 * f / r ^ 2) := by positivity
  field_simp

/-- **Closed form on the photon sphere**: at a root of `2(x³ + u)² = 3x⁵`,
`fx(2fx − x²fx'')/(2x²) = 2(x³ + u − x²)(x³ − 5u)/(3x⁷)`, the squared rate in units `c/r_s`. -/
theorem lyapunov_closed {u x : ℝ} (hu : 0 ≤ u) (hx : 0 < x) (h : 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5) :
    fx u x * (2 * fx u x - x ^ 2 * fx2 u x) / (2 * x ^ 2) =
      2 * (x ^ 3 + u - x ^ 2) * (x ^ 3 - 5 * u) / (3 * x ^ 7) := by
  have hD : 0 < x ^ 3 + u := by positivity
  have key : fx u x * (2 * fx u x - x ^ 2 * fx2 u x) / (2 * x ^ 2) -
      2 * (x ^ 3 + u - x ^ 2) * (x ^ 3 - 5 * u) / (3 * x ^ 7) =
      -(u + x ^ 3 - x ^ 2) * (-5 * u ^ 3 - 9 * u ^ 2 * x ^ 3 - 3 * u * x ^ 6 - 9 * u * x ^ 5 + x ^ 9) *
        (2 * (x ^ 3 + u) ^ 2 - 3 * x ^ 5) / (3 * x ^ 7 * (x ^ 3 + u) ^ 4) := by
    unfold fx fx2; field_simp; ring
  rw [h, sub_self, mul_zero, zero_div] at key
  linarith

/-- Schwarzschild value: at `u = 0`, `x = 3/2`, the squared rate is `4/27`. -/
theorem lyapunov_schwarzschild :
    2 * ((3 / 2 : ℝ) ^ 3 + 0 - (3 / 2) ^ 2) * ((3 / 2) ^ 3 - 5 * 0) / (3 * (3 / 2) ^ 7) = 4 / 27 := by
  norm_num

/-! ## Small-`u` series of the damping rate -/

noncomputable def dampC (u : ℝ) : ℝ := 1 - 16 / 27 * u - 128 / 81 * u ^ 2
noncomputable def dampT (u : ℝ) : ℝ := 4 / 27 * dampC u ^ 2
noncomputable def dampF (u x : ℝ) : ℝ :=
  2 * x ^ 6 - 2 * x ^ 5 - 3 * dampT u * x ^ 7 - 8 * u * x ^ 3 + 10 * u * x ^ 2 - 10 * u ^ 2

lemma dampF_eq (u x : ℝ) :
    dampF u x = 2 * (x ^ 3 + u - x ^ 2) * (x ^ 3 - 5 * u) - 3 * dampT u * x ^ 7 := by
  unfold dampF; ring

noncomputable def dampQ (u a b : ℝ) : ℝ :=
  2 * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) -
  2 * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) -
  3 * dampT u * (a ^ 6 + a ^ 5 * b + a ^ 4 * b ^ 2 + a ^ 3 * b ^ 3 + a ^ 2 * b ^ 4 + a * b ^ 5 + b ^ 6) -
  8 * u * (a ^ 2 + a * b + b ^ 2) + 10 * u * (a + b)

lemma damp_shift (u b δ : ℝ) : dampF u (b + δ) = dampF u b + δ * dampQ u (b + δ) b := by
  unfold dampF dampQ; ring

set_option maxHeartbeats 4000000 in
lemma damp_residual (u : ℝ) :
    dampF u (3 / 2 - 8 / 9 * u - 32 / 27 * u ^ 2) = u ^ 3 * (-4672 / 81 + 282112 * u / 2187 + 9318400 * u ^ 2 / 59049 - 34758656 * u ^ 3 / 59049 - 345505792 * u ^ 4 / 1594323 + 135318732800 * u ^ 5 / 129140163 + 8099628843008 * u ^ 6 / 31381059609 - 97460022149120 * u ^ 7 / 94143178827 - 80020609433600 * u ^ 8 / 282429536481 + 173130131701760 * u ^ 9 / 282429536481 + 581813449785344 * u ^ 10 / 2541865828329 - 1508942270169088 * u ^ 11 / 7625597484987 - 813638604554240 * u ^ 12 / 7625597484987 + 1442559255642112 * u ^ 13 / 68630377364883 + 4503599627370496 * u ^ 14 / 205891132094649 + 2251799813685248 * u ^ 15 / 617673396283947) := by
  unfold dampF dampT dampC; ring

set_option maxHeartbeats 4000000 in
lemma damp_r_abs {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) :
    |(-4672 / 81 + 282112 * u / 2187 + 9318400 * u ^ 2 / 59049 - 34758656 * u ^ 3 / 59049 - 345505792 * u ^ 4 / 1594323 + 135318732800 * u ^ 5 / 129140163 + 8099628843008 * u ^ 6 / 31381059609 - 97460022149120 * u ^ 7 / 94143178827 - 80020609433600 * u ^ 8 / 282429536481 + 173130131701760 * u ^ 9 / 282429536481 + 581813449785344 * u ^ 10 / 2541865828329 - 1508942270169088 * u ^ 11 / 7625597484987 - 813638604554240 * u ^ 12 / 7625597484987 + 1442559255642112 * u ^ 13 / 68630377364883 + 4503599627370496 * u ^ 14 / 205891132094649 + 2251799813685248 * u ^ 15 / 617673396283947 : ℝ)| ≤ 60 := by
  have h2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  have hle : ∀ k : ℕ, 2 ≤ k → u ^ k ≤ 1 / 10000 := fun k hk => by
    calc u ^ k ≤ u ^ 2 := pow_le_pow_of_le_one hu0 (by linarith) hk
      _ ≤ 1 / 10000 := h2
  have h15 := hle 15 (by norm_num); have h14 := hle 14 (by norm_num); have h13 := hle 13 (by norm_num)
  have h12 := hle 12 (by norm_num); have h11 := hle 11 (by norm_num); have h10 := hle 10 (by norm_num)
  have h9 := hle 9 (by norm_num); have h8 := hle 8 (by norm_num); have h7 := hle 7 (by norm_num)
  have h6 := hle 6 (by norm_num); have h5 := hle 5 (by norm_num); have h4 := hle 4 (by norm_num)
  have h3 := hle 3 (by norm_num)
  have p15 := pow_nonneg hu0 15; have p14 := pow_nonneg hu0 14; have p13 := pow_nonneg hu0 13
  have p12 := pow_nonneg hu0 12; have p11 := pow_nonneg hu0 11; have p10 := pow_nonneg hu0 10
  have p9 := pow_nonneg hu0 9; have p8 := pow_nonneg hu0 8; have p7 := pow_nonneg hu0 7
  have p6 := pow_nonneg hu0 6; have p5 := pow_nonneg hu0 5; have p4 := pow_nonneg hu0 4
  have p3 := pow_nonneg hu0 3; have p2 := pow_nonneg hu0 2
  rw [abs_le]; constructor <;> linarith

lemma dampT_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) :
    0.145 ≤ dampT u ∧ dampT u ≤ 4 / 27 ∧ 0.99 ≤ dampC u ∧ dampC u ≤ 1 := by
  have h2 : u ^ 2 ≤ u / 100 := by nlinarith
  have hc : 0.99 ≤ dampC u := by unfold dampC; nlinarith
  have hc1 : dampC u ≤ 1 := by unfold dampC; nlinarith
  unfold dampT
  refine ⟨by nlinarith, by nlinarith, hc, hc1⟩

set_option maxHeartbeats 4000000 in
lemma dampQ_abs {u a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 100) (ha1 : 1.49 ≤ a) (ha2 : a ≤ 1.51)
    (hb1 : 1.49 ≤ b) (hb2 : b ≤ 1.51) : |dampQ u a b| ≤ 13 := by
  have m := fun i j => QEG.PaperIV.ShadowN.mono_bounds (by norm_num) ha1 ha2 hb1 hb2 i j
  have h50 := m 5 0; have h41 := m 4 1; have h32 := m 3 2; have h23 := m 2 3; have h14 := m 1 4
  have h05 := m 0 5
  have h40 := m 4 0; have h31 := m 3 1; have h22 := m 2 2; have h13 := m 1 3; have h04 := m 0 4
  have h60 := m 6 0; have h51 := m 5 1; have h42 := m 4 2; have h33 := m 3 3; have h24 := m 2 4
  have h15 := m 1 5; have h06 := m 0 6
  have h20 := m 2 0; have h11 := m 1 1; have h02 := m 0 2; have h10 := m 1 0; have h01 := m 0 1
  simp only [pow_zero, mul_one, one_mul, pow_one] at h50 h41 h32 h23 h14 h05 h40 h31 h22 h13 h04 h60 h51 h42 h33 h24 h15 h06 h20 h11 h02 h10 h01
  norm_num at h50 h41 h32 h23 h14 h05 h40 h31 h22 h13 h04 h60 h51 h42 h33 h24 h15 h06 h20 h11 h02 h10 h01
  obtain ⟨t1, t2, -, -⟩ := dampT_bounds hu0 hu1
  set S7 := a ^ 6 + a ^ 5 * b + a ^ 4 * b ^ 2 + a ^ 3 * b ^ 3 + a ^ 2 * b ^ 4 + a * b ^ 5 + b ^ 6
  have hS1 : 7 * 10.9 ≤ S7 := by simp only [S7]; linarith
  have hS2 : S7 ≤ 7 * 11.86 := by simp only [S7]; linarith
  have hT1 : 0.145 * (7 * 10.9) ≤ dampT u * S7 := mul_le_mul t1 hS1 (by norm_num) (by linarith)
  have hT2 : dampT u * S7 ≤ 4 / 27 * (7 * 11.86) := mul_le_mul t2 hS2 (by linarith) (by norm_num)
  set S3 := a ^ 2 + a * b + b ^ 2
  have hS3 : S3 ≤ 7 := by simp only [S3]; linarith
  have hS3' : 0 ≤ S3 := by simp only [S3]; linarith
  have hU3 : u * S3 ≤ 1 / 100 * 7 := mul_le_mul hu1 hS3 hS3' (by norm_num)
  have hU3' : 0 ≤ u * S3 := mul_nonneg hu0 hS3'
  have hS2a : a + b ≤ 3.02 := by linarith
  have hU2 : u * (a + b) ≤ 1 / 100 * 3.02 := mul_le_mul hu1 hS2a (by linarith) (by norm_num)
  have hU2' : 0 ≤ u * (a + b) := mul_nonneg hu0 (by linarith)
  unfold dampQ
  rw [abs_le]
  constructor <;> nlinarith

set_option maxHeartbeats 4000000 in
/-- **Series of the damping rate.** With `L = 2(x³ + u − x²)(x³ − 5u)/(3x⁷)` at the outer
photon sphere (the squared rate in units `c/r_s`) and the Schwarzschild value `2/(3√3)` of `√L`,
for `0 < u ≤ 1/100`, `|√L/(2/(3√3)) − (1 − 16u/27 − 128u²/81)| ≤ 19u³`. -/
theorem damping_series {u x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 100)
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    |√(2 * (x ^ 3 + u - x ^ 2) * (x ^ 3 - 5 * u) / (3 * x ^ 7)) / (2 / (3 * √3)) -
      (1 - 16 / 27 * u - 128 / 81 * u ^ 2)| ≤ 19 * u ^ 3 := by
  have hs := QEG.PaperIV.ShadowN.photon_series hu0 hu1 hx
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
  have hF : |dampF u x| ≤ 125 * u ^ 3 := by
    rw [hxδ, damp_shift, hp, damp_residual, ← hp]
    have hQ := dampQ_abs (a := p + δ) (b := p) hu0.le hu1 (by linarith) (by linarith)
      (by linarith) (by linarith)
    have hr := damp_r_abs hu0.le hu1
    have hδ : |δ| ≤ 5 * u ^ 3 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |u ^ 3 * _ + δ * dampQ u (p + δ) p|
        ≤ |u ^ 3 * _| + |δ * dampQ u (p + δ) p| := abs_add_le _ _
      _ ≤ u ^ 3 * 60 + 5 * u ^ 3 * 13 := by
          rw [abs_mul, abs_mul, abs_of_pos hu3]
          gcongr
      _ = 125 * u ^ 3 := by ring
  have hxpos : 0 < x := by linarith
  have hx7 : 48 ≤ 3 * x ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num) hx1 7; norm_num at this; linarith
  set L := 2 * (x ^ 3 + u - x ^ 2) * (x ^ 3 - 5 * u) / (3 * x ^ 7)
  obtain ⟨t1, -, hc1, hc2⟩ := dampT_bounds hu0.le hu1
  have hLT : L - dampT u = dampF u x / (3 * x ^ 7) := by
    simp only [L]; rw [dampF_eq]; field_simp
  have hLdiff : |L - dampT u| ≤ 125 * u ^ 3 / 48 := by
    rw [hLT, abs_div, abs_of_pos (by linarith : (0:ℝ) < 3 * x ^ 7)]
    calc |dampF u x| / (3 * x ^ 7) ≤ 125 * u ^ 3 / (3 * x ^ 7) := by gcongr
      _ ≤ 125 * u ^ 3 / 48 := by gcongr
  have hLpos : 0 ≤ L := by
    have h1 : 0 ≤ x ^ 3 + u - x ^ 2 := by nlinarith
    have h2 : 0 ≤ x ^ 3 - 5 * u := by nlinarith
    simp only [L]; positivity
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < √3 := by positivity
  set k := 2 / (3 * √3)
  have hk2 : k ^ 2 = 4 / 27 := by simp only [k]; rw [div_pow, mul_pow, h3]; norm_num
  have hkpos : 0 < k := by positivity
  have hk1 : 0.38 ≤ k := by nlinarith
  have hsqT : √(dampT u) = k * dampC u := by
    rw [show dampT u = (k * dampC u) ^ 2 by unfold dampT; rw [mul_pow, hk2]]
    exact Real.sqrt_sq (by nlinarith)
  have hsT : 0.37 ≤ √(dampT u) := by rw [hsqT]; nlinarith
  have hTnn : 0 ≤ dampT u := by linarith
  have hpos : 0 < √L + √(dampT u) := by have := Real.sqrt_nonneg L; linarith
  have hsub : √L - √(dampT u) = (L - dampT u) / (√L + √(dampT u)) := by
    rw [eq_div_iff hpos.ne']
    nlinarith [Real.sq_sqrt hLpos, Real.sq_sqrt hTnn]
  have hdiff : |√L - √(dampT u)| ≤ 125 * u ^ 3 / 48 / 0.37 := by
    rw [hsub, abs_div, abs_of_pos hpos]
    apply div_le_div₀ (by positivity) hLdiff (by norm_num)
    have := Real.sqrt_nonneg L; linarith
  have hfin : √L / k - dampC u = (√L - √(dampT u)) / k := by
    rw [hsqT, sub_div, mul_div_cancel_left₀ _ hkpos.ne']
  unfold dampC at hfin
  rw [hfin, abs_div, abs_of_pos hkpos]
  calc |√L - √(dampT u)| / k ≤ 125 * u ^ 3 / 48 / 0.37 / 0.38 := by
        apply div_le_div₀ (by positivity) hdiff (by norm_num) hk1
    _ = 125 / 48 / 0.37 / 0.38 * u ^ 3 := by ring
    _ ≤ 19 * u ^ 3 := by
        apply mul_le_mul_of_nonneg_right (by norm_num) hu3.le

/-- **Series of the oscillation shift**: from the shadow series, for `0 < u ≤ 1/100`,
`|b_Schw/b − 1 − (8u/27 + 32u²/81)| ≤ 5u³` with `b_Schw/r_s = 3√3/2`. -/
theorem frequency_series {u x : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1 / 100)
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    |(3 * √3 / 2) / (x / √(1 - x ^ 2 / (x ^ 3 + u))) - 1 - (8 / 27 * u + 32 / 81 * u ^ 2)| ≤
      5 * u ^ 3 := by
  have hs := QEG.PaperIV.ShadowN.shadow_series hu0 hu1 hx
  set b := x / √(1 - x ^ 2 / (x ^ 3 + u))
  set B := 3 * √3 / 2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 1.73 ≤ √3 := by
    rw [show (1.73 : ℝ) = √(1.73 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs3' : √3 ≤ 1.74 := by
    rw [show (1.74 : ℝ) = √(1.74 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hB : 2.59 ≤ B := by simp only [B]; linarith
  have hu3 : 0 < u ^ 3 := pow_pos hu0 3
  have hu2 : u ^ 2 ≤ u / 100 := by nlinarith
  have hu3' : u ^ 3 ≤ u / 10000 := by nlinarith
  set cb := 1 - 8 / 27 * u - 224 / 729 * u ^ 2
  set q := 8 / 27 * u + 32 / 81 * u ^ 2
  have hcb : 0.99 ≤ cb := by simp only [cb]; nlinarith
  have hq : 0 ≤ q ∧ q ≤ 0.01 := by simp only [q]; constructor <;> nlinarith
  set e := b / B - cb
  have he : |e| ≤ 10 * u ^ 3 / 2.59 := by
    have : e = (b - B * cb) / B := by simp only [e]; field_simp
    have hBpos : (0:ℝ) < B := by linarith
    rw [this, abs_div, abs_of_pos hBpos]
    exact div_le_div₀ (by positivity) hs (by norm_num) hB
  have hbeta : b / B = cb + e := by simp only [e]; ring
  have hesmall : 10 * u ^ 3 / 2.59 ≤ 0.001 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have heabs := he
  rw [abs_le] at he
  have hβ : 0.98 ≤ b / B := by rw [hbeta]; linarith [he.1]
  have hbpos : 0 < b := by
    have := div_pos_iff.mp (by linarith : (0:ℝ) < b / B)
    rcases this with h | h
    · exact h.1
    · linarith [h.2]
  have hres : 1 - cb * (1 + q) = 1024 * u ^ 3 * (7 * u + 12) / 59049 := by
    simp only [cb, q]; ring
  have hkey : B / b - 1 - q = (1 - (b / B) * (1 + q)) / (b / B) := by
    field_simp; ring
  rw [hkey, hbeta]
  have hnum : 1 - (cb + e) * (1 + q) = 1024 * u ^ 3 * (7 * u + 12) / 59049 - e * (1 + q) := by
    rw [← hres]; ring
  have hden : 0 < cb + e := by linarith [he.1]
  rw [hnum, abs_div, abs_of_pos hden]
  have hA0 : 0 ≤ 1024 * u ^ 3 * (7 * u + 12) / 59049 := by positivity
  have hA1 : 1024 * u ^ 3 * (7 * u + 12) / 59049 ≤ 0.21 * u ^ 3 := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hE : |e * (1 + q)| ≤ 10 * u ^ 3 / 2.59 * 1.01 := by
    rw [abs_mul, abs_of_pos (by linarith [hq.1] : (0:ℝ) < 1 + q)]
    exact mul_le_mul heabs (by linarith [hq.2]) (by linarith [hq.1]) (by positivity)
  have h1 : |1024 * u ^ 3 * (7 * u + 12) / 59049 - e * (1 + q)| ≤ 4.2 * u ^ 3 := by
    calc _ ≤ |1024 * u ^ 3 * (7 * u + 12) / 59049| + |e * (1 + q)| := abs_sub _ _
      _ ≤ 0.21 * u ^ 3 + 10 * u ^ 3 / 2.59 * 1.01 := by
          rw [abs_of_nonneg hA0]; linarith
      _ ≤ 4.2 * u ^ 3 := by
          have : 10 * u ^ 3 / 2.59 * 1.01 = (10 * 1.01 / 2.59) * u ^ 3 := by ring
          rw [this]; nlinarith
  calc |1024 * u ^ 3 * (7 * u + 12) / 59049 - e * (1 + q)| / (cb + e)
      ≤ 4.2 * u ^ 3 / 0.98 := div_le_div₀ (by positivity) h1 (by norm_num) (by linarith)
    _ ≤ 5 * u ^ 3 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- **Endpoint shifts** at `u = 4/27`: the oscillation frequency rises by
`b_Schw/b − 1 ∈ (0.0567870, 0.05678705)` (`+5.67870%`) and the damping rate changes by
`√L/(2/(3√3)) − 1 ∈ (−0.15347480, −0.15347475)` (`−15.34748%`). -/
theorem ringdown_endpoint {x : ℝ}
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + 4 / 27) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    (0.0567870 < (3 * √3 / 2) / (x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27))) - 1 ∧
      (3 * √3 / 2) / (x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27))) - 1 < 0.05678705) ∧
    (-0.15347480 < √(2 * (x ^ 3 + 4 / 27 - x ^ 2) * (x ^ 3 - 5 * (4 / 27)) / (3 * x ^ 7)) /
        (2 / (3 * √3)) - 1 ∧
      √(2 * (x ^ 3 + 4 / 27 - x ^ 2) * (x ^ 3 - 5 * (4 / 27)) / (3 * x ^ 7)) / (2 / (3 * √3)) - 1 <
        -0.15347475) := by
  obtain ⟨⟨hx1, hx2⟩, ⟨hb1, hb2⟩, -⟩ := QEG.PaperIV.ShadowN.photon_endpoint hx
  have hs1 : (1.7320508075 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √3 < (1.7320508076 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · set b := x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27))
    have hbpos : 0 < b := by linarith
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hbpos]; nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hbpos]; nlinarith
  · have hxl : (1.32618024901 : ℝ) ≤ x := hx1.le
    have hxh : x ≤ (1.32618024902 : ℝ) := hx2.le
    have hx0 : (0:ℝ) ≤ x := by linarith
    have mono3 : ∀ a b : ℝ, 1.3 ≤ a → a ≤ b → a ^ 3 - a ^ 2 ≤ b ^ 3 - b ^ 2 := fun a b ha hab => by
      have : b ^ 3 - b ^ 2 - (a ^ 3 - a ^ 2) = (b - a) * (b ^ 2 + b * a + a ^ 2 - b - a) := by ring
      have h2 : 0 ≤ b ^ 2 + b * a + a ^ 2 - b - a := by nlinarith
      nlinarith
    have g1l := mono3 _ x (by norm_num) hxl
    have g1h := mono3 x _ (by linarith) hxh
    have c3l : (1.32618024901 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hxl 3
    have c3h : x ^ 3 ≤ (1.32618024902 : ℝ) ^ 3 := pow_le_pow_left₀ hx0 hxh 3
    have c7l : (1.32618024901 : ℝ) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ (by norm_num) hxl 7
    have c7h : x ^ 7 ≤ (1.32618024902 : ℝ) ^ 7 := pow_le_pow_left₀ hx0 hxh 7
    set L := 2 * (x ^ 3 + 4 / 27 - x ^ 2) * (x ^ 3 - 5 * (4 / 27)) / (3 * x ^ 7)
    have hx7 : 0 < 3 * x ^ 7 := by positivity
    have hN1 : 0 < x ^ 3 + 4 / 27 - x ^ 2 := by nlinarith
    have hN2 : 0 < x ^ 3 - 5 * (4 / 27) := by nlinarith
    have hNlo : 2 * ((1.32618024901 : ℝ) ^ 3 + 4 / 27 - 1.32618024901 ^ 2) *
        ((1.32618024901 : ℝ) ^ 3 - 5 * (4 / 27)) ≤ 2 * (x ^ 3 + 4 / 27 - x ^ 2) * (x ^ 3 - 5 * (4 / 27)) := by
      apply mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hNhi : 2 * (x ^ 3 + 4 / 27 - x ^ 2) * (x ^ 3 - 5 * (4 / 27)) ≤
        2 * ((1.32618024902 : ℝ) ^ 3 + 4 / 27 - 1.32618024902 ^ 2) * ((1.32618024902 : ℝ) ^ 3 - 5 * (4 / 27)) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have hLlo : 2 * ((1.32618024901 : ℝ) ^ 3 + 4 / 27 - 1.32618024901 ^ 2) *
        ((1.32618024901 : ℝ) ^ 3 - 5 * (4 / 27)) / (3 * (1.32618024902 : ℝ) ^ 7) ≤ L :=
      div_le_div₀ (by positivity) hNlo hx7 (by linarith)
    have hLhi : L ≤ 2 * ((1.32618024902 : ℝ) ^ 3 + 4 / 27 - 1.32618024902 ^ 2) *
        ((1.32618024902 : ℝ) ^ 3 - 5 * (4 / 27)) / (3 * (1.32618024901 : ℝ) ^ 7) :=
      div_le_div₀ (by norm_num) hNhi (by norm_num) (by linarith)
    have hlo : (0.84652520 : ℝ) ^ 2 * (4 / 27) < L := lt_of_lt_of_le (by norm_num) hLlo
    have hhi : L < (0.84652525 : ℝ) ^ 2 * (4 / 27) := lt_of_le_of_lt hLhi (by norm_num)
    have hk : 2 / (3 * √3) = √(4 / 27) := by
      rw [show (4 / 27 : ℝ) = (2 / (3 * √3)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num]
      rw [Real.sqrt_sq (by positivity)]
    rw [hk, ← Real.sqrt_div' _ (by norm_num)]
    constructor
    · rw [lt_sub_iff_add_lt, Real.lt_sqrt (by norm_num), lt_div_iff₀ (by norm_num)]
      linarith
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by norm_num)]
      linarith

end QEG.PaperIV.Ringdown
