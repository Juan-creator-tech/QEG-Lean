module

public import Mathlib

/-!
# Paper IV, Section 13: compact objects, horizons and regular black-hole metrics

* Fixed-charge radial cavity: `cavE`, `cavity_derivs`, `cavity_convex`, `cavity_stationary_exists`,
  `cavity_minimum` (unique global minimum, virial relations, `2/3 < E_ext/E_* ≤ 3/4`).
* Yield radius and charge scaling: `yield_radius`, `yield_stationary`, `yield_bounds`,
  `yield_density_scaling`, `yield_unique_root`.
* Two-reservoir compliance law: `compliance_split`, `compliance_ratio`, `compliance_profile`.
* Regular metric: `regular_core`, `regular_curvature_profile`, horizons `horizon_cubic_shift`,
  `horizons_none`, `horizons_extremal`, `horizons_two`; surface gravity and thermodynamics
  `regular_surface_gravity`, `regular_horizon_thermo`; `regular_energy_conditions`; `photon_sphere`.
-/

@[expose] public section

open Real Set Filter Topology

namespace QEG.PaperIV

/-- The fixed-charge radial cavity energy. -/
noncomputable def cavE (Δρ τ κ Q R : ℝ) : ℝ := 4 * π / 3 * Δρ * R ^ 3 + 4 * π * τ * R ^ 2 + Q ^ 2 / (8 * π * κ * R)

theorem cavity_derivs {Δρ τ κ Q R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    HasDerivAt (cavE Δρ τ κ Q) (4 * π * Δρ * R ^ 2 + 8 * π * τ * R - Q ^ 2 / (8 * π * κ * R ^ 2)) R ∧
    HasDerivAt (fun R => 4 * π * Δρ * R ^ 2 + 8 * π * τ * R - Q ^ 2 / (8 * π * κ * R ^ 2))
      (8 * π * Δρ * R + 8 * π * τ + Q ^ 2 / (4 * π * κ * R ^ 3)) R := by
  have hpi := pi_pos
  constructor
  · have h1 := ((hasDerivAt_pow 3 R).const_mul (4 * π / 3 * Δρ))
    have h2 := ((hasDerivAt_pow 2 R).const_mul (4 * π * τ))
    have h3 := (hasDerivAt_inv hR.ne').const_mul (Q ^ 2 / (8 * π * κ))
    have := (h1.add h2).add h3
    convert this using 1
    · funext x; simp only [cavE, Pi.add_apply]; ring
    · field_simp; ring
  · have h1 := ((hasDerivAt_pow 2 R).const_mul (4 * π * Δρ))
    have h2 := ((hasDerivAt_id' R).const_mul (8 * π * τ))
    have h3 := ((hasDerivAt_pow 2 R).inv (by positivity)).const_mul (Q ^ 2 / (8 * π * κ))
    have := (h1.add h2).sub h3
    convert this using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.inv_apply]; ring
    · field_simp; ring

theorem cavity_convex {Δρ τ κ Q R : ℝ} (hΔ : 0 < Δρ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hR : 0 < R) :
    0 < 8 * π * Δρ * R + 8 * π * τ + Q ^ 2 / (4 * π * κ * R ^ 3) := by
  have hpi := pi_pos; positivity

/-- Existence of a stationary radius. -/
theorem cavity_stationary_exists {Δρ τ κ Q : ℝ} (hΔ : 0 < Δρ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hQ : Q ≠ 0) :
    ∃ R, 0 < R ∧ 4 * π * Δρ * R ^ 2 + 8 * π * τ * R - Q ^ 2 / (8 * π * κ * R ^ 2) = 0 := by
  have hpi := pi_pos
  set c := Q ^ 2 / (8 * π * κ)
  have hc : 0 < c := by positivity
  let p := fun R : ℝ => 4 * π * Δρ * R ^ 4 + 8 * π * τ * R ^ 3 - c
  set R₁ := 1 + c / (4 * π * Δρ)
  have hR₁ : 1 ≤ R₁ := by simp only [R₁]; have : 0 ≤ c / (4 * π * Δρ) := by positivity
                          linarith
  have hp0 : p 0 < 0 := by simp [p]; linarith
  have hp1 : 0 < p R₁ := by
    simp only [p]
    have h4 : R₁ ≤ R₁ ^ 4 := by nlinarith [pow_le_pow_right₀ hR₁ (show 1 ≤ 4 by norm_num), pow_one R₁]
    have : c < 4 * π * Δρ * R₁ := by
      simp only [R₁]; rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)]; nlinarith
    have : 0 ≤ 8 * π * τ * R₁ ^ 3 := by positivity
    nlinarith
  have hcont : ContinuousOn p (Icc 0 R₁) := by fun_prop
  obtain ⟨R, hR, hpR⟩ := intermediate_value_Ioo (by linarith) hcont ⟨hp0, hp1⟩
  refine ⟨R, hR.1, ?_⟩
  have hR0 : 0 < R := hR.1
  simp only [p] at hpR
  have : 4 * π * Δρ * R ^ 2 + 8 * π * τ * R - Q ^ 2 / (8 * π * κ * R ^ 2)
      = (4 * π * Δρ * R ^ 4 + 8 * π * τ * R ^ 3 - c) / R ^ 2 := by
    simp only [c]; field_simp
  rw [this, hpR, zero_div]

/-- A stationary radius is the unique global minimum; virial relations at the minimum. -/
theorem cavity_minimum {Δρ τ κ Q R : ℝ} (hΔ : 0 < Δρ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hQ : Q ≠ 0)
    (hR : 0 < R) (hst : 4 * π * Δρ * R ^ 2 + 8 * π * τ * R - Q ^ 2 / (8 * π * κ * R ^ 2) = 0) :
    (∀ S, 0 < S → S ≠ R → cavE Δρ τ κ Q R < cavE Δρ τ κ Q S) ∧
    let b := 4 * π / 3 * Δρ * R ^ 3; let s := 4 * π * τ * R ^ 2; let x := Q ^ 2 / (8 * π * κ * R)
    x = 3 * b + 2 * s ∧ b + s + x = 4 * b + 3 * s ∧
    2 / 3 < x / (b + s + x) ∧ x / (b + s + x) ≤ 3 / 4 := by
  have hpi := pi_pos
  have hc : Q ^ 2 / (8 * π * κ * R ^ 2) = 4 * π * Δρ * R ^ 2 + 8 * π * τ * R := by linarith
  have hq : Q ^ 2 / (8 * π * κ) = (4 * π * Δρ * R ^ 2 + 8 * π * τ * R) * R ^ 2 := by
    rw [← hc]; field_simp
  refine ⟨fun S hS hSR => ?_, ?_⟩
  · simp only [cavE]
    have hk : 0 < Q ^ 2 / (8 * π * κ) := by positivity
    have e : Q ^ 2 / (8 * π * κ * S) - Q ^ 2 / (8 * π * κ * R)
        = Q ^ 2 / (8 * π * κ) * (1 / S - 1 / R) := by field_simp
    have t3 : R ^ 3 + 3 * R ^ 2 * (S - R) ≤ S ^ 3 := by nlinarith [sq_nonneg (S - R)]
    have t2 : R ^ 2 + 2 * R * (S - R) ≤ S ^ 2 := by nlinarith [sq_nonneg (S - R)]
    have t1 : 1 / R - (S - R) / R ^ 2 < 1 / S := by
      have : 0 < (S - R) ^ 2 := by positivity
      have key : 1 / S - (1 / R - (S - R) / R ^ 2) = (S - R) ^ 2 / (S * R ^ 2) := by field_simp; ring
      have := div_pos this (by positivity : (0:ℝ) < S * R ^ 2)
      linarith
    set K := Q ^ 2 / (8 * π * κ)
    have h3 := mul_le_mul_of_nonneg_left t3 (by positivity : (0:ℝ) ≤ 4 * π / 3 * Δρ)
    have h2 := mul_le_mul_of_nonneg_left t2 (by positivity : (0:ℝ) ≤ 4 * π * τ)
    have h1 := mul_lt_mul_of_pos_left t1 hk
    have hKR : K * ((S - R) / R ^ 2) = (4 * π * Δρ * R ^ 2 + 8 * π * τ * R) * (S - R) := by
      rw [hq]; field_simp
    have eS : Q ^ 2 / (8 * π * κ * S) = K * (1 / S) := by simp only [K]; field_simp
    have eR : Q ^ 2 / (8 * π * κ * R) = K * (1 / R) := by simp only [K]; field_simp
    rw [eS, eR]
    rw [mul_sub] at h1
    nlinarith [h1, h2, h3, hKR]
  · intro b s x
    have hx : x = 3 * b + 2 * s := by
      simp only [x, b, s]
      rw [show Q ^ 2 / (8 * π * κ * R) = Q ^ 2 / (8 * π * κ) / R by field_simp, hq]; field_simp; ring
    have hb : 0 < b := by positivity
    have hs : 0 ≤ s := by positivity
    have hsum : b + s + x = 4 * b + 3 * s := by rw [hx]; ring
    refine ⟨hx, hsum, ?_, ?_⟩
    · rw [hsum, hx, lt_div_iff₀ (by positivity)]; nlinarith
    · rw [hsum, hx, div_le_iff₀ (by positivity)]; nlinarith

/-- Yield radius. -/
theorem yield_radius {κ φc Q R : ℝ} (hκ : 0 < κ) (hφ : 0 < φc) (hR : 0 < R) :
    |Q / (4 * π * κ * R)| = φc ↔ R = |Q| / (4 * π * κ * φc) := by
  have hpi := pi_pos
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 4 * π * κ * R)]
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h
    have hQ : |Q| ≠ 0 := by intro h0; rw [h0, zero_div] at h; linarith
    rw [h]; field_simp

/-- On the yield surface the stationarity condition reads `4πΔρR² + 8πτR = 2πκφc²`. -/
theorem yield_stationary {Δρ τ κ φc Q R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hy : Q ^ 2 = (4 * π * κ * φc * R) ^ 2) :
    (4 * π * Δρ * R ^ 2 + 8 * π * τ * R - Q ^ 2 / (8 * π * κ * R ^ 2) = 0) ↔
      4 * π * Δρ * R ^ 2 + 8 * π * τ * R = 2 * π * κ * φc ^ 2 := by
  have hpi := pi_pos
  have : Q ^ 2 / (8 * π * κ * R ^ 2) = 2 * π * κ * φc ^ 2 := by rw [hy]; field_simp; ring
  rw [this, sub_eq_zero]

/-- Bounds of the charge-dependent core data and the `M⁻²` density law. -/
theorem yield_bounds {a κ Q Δρ τ : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hQ : Q ≠ 0) (hΔ : 0 < Δρ) (hτ : 0 ≤ τ)
    (h : 4 * π * a ^ 2 * Q ^ 2 * Δρ + 8 * π * a * |Q| * τ = 1 / (8 * π * κ * a ^ 2)) :
    Δρ ≤ 1 / (32 * π ^ 2 * κ * a ^ 4 * Q ^ 2) ∧ τ ≤ 1 / (64 * π ^ 2 * κ * a ^ 3 * |Q|) := by
  have hpi := pi_pos
  have hQa : 0 < |Q| := abs_pos.mpr hQ
  have hQ2 : Q ^ 2 = |Q| ^ 2 := (sq_abs Q).symm
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : 4 * π * a ^ 2 * Q ^ 2 * Δρ ≤ 1 / (8 * π * κ * a ^ 2) := by
      have : 0 ≤ 8 * π * a * |Q| * τ := by positivity
      linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [this]
  · rw [le_div_iff₀ (by positivity)]
    have : 8 * π * a * |Q| * τ ≤ 1 / (8 * π * κ * a ^ 2) := by
      have : 0 ≤ 4 * π * a ^ 2 * Q ^ 2 * Δρ := by positivity
      linarith
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith [this]

theorem yield_density_scaling {a q M : ℝ} (ha : 0 < a) (hq : q ≠ 0) (hM : 0 < M) :
    3 * M / (4 * π * (a * |q| * M) ^ 3) = (3 / (4 * π * (a * |q|) ^ 3)) * M ^ (-2 : ℤ) := by
  have hpi := pi_pos
  have : 0 < |q| := abs_pos.mpr hq
  rw [zpow_neg, zpow_ofNat]; field_simp; try ring

/-- Two-reservoir compliance law. -/
theorem compliance_split {VR Vc Q QR : ℝ} (hR : 0 < VR) (hc : 0 < Vc) :
    QR ^ 2 / VR + (Q - QR) ^ 2 / Vc
      = (VR + Vc) / (VR * Vc) * (QR - Q * VR / (VR + Vc)) ^ 2 + Q ^ 2 / (VR + Vc) := by
  field_simp; ring

theorem compliance_ratio {R rc Q : ℝ} (hR : 0 < R) (hrc : 0 < rc) :
    let VR := 4 * π * R ^ 3 / 3; let Vc := 4 * π * rc ^ 3 / 3
    let QR := Q * VR / (VR + Vc); let Qc := Q - QR
    QR * rc ^ 3 = Qc * R ^ 3 ∧ QR = Q * (R ^ 3 / (R ^ 3 + rc ^ 3)) := by
  intro VR Vc QR Qc
  have hpi := pi_pos
  constructor
  · simp only [Qc, QR, VR, Vc]; field_simp; try ring
  · simp only [QR, VR, Vc]; field_simp

/-- Compliance mass profile, its density, normalization and core values. -/
theorem compliance_profile {M rc : ℝ} (hM : 0 < M) (hrc : 0 < rc) :
    let m := fun R : ℝ => M * R ^ 3 / (R ^ 3 + rc ^ 3)
    let ρ := fun R : ℝ => 3 * M * rc ^ 3 / (4 * π * (R ^ 3 + rc ^ 3) ^ 2)
    (∀ R, 0 ≤ R → HasDerivAt m (4 * π * R ^ 2 * ρ R) R) ∧ (∀ R, 0 ≤ R → 0 < ρ R) ∧
    Tendsto m atTop (𝓝 M) ∧ m rc = M / 2 ∧ ρ rc = ρ 0 / 4 := by
  intro m ρ
  have hpi := pi_pos
  refine ⟨fun R hR => ?_, fun R hR => by simp only [ρ]; positivity, ?_, ?_, ?_⟩
  · have hd : (R ^ 3 + rc ^ 3) ≠ 0 := by positivity
    have := ((hasDerivAt_pow 3 R).const_mul M).div ((hasDerivAt_pow 3 R).add_const (rc ^ 3)) hd
    convert this using 1
    simp only [ρ]; field_simp; ring
  · have h : ∀ᶠ R : ℝ in atTop, m R = M / (1 + rc ^ 3 * (R⁻¹) ^ 3) := by
      filter_upwards [eventually_gt_atTop 0] with R hR
      simp only [m]; field_simp
    rw [tendsto_congr' h]
    have : Tendsto (fun R : ℝ => 1 + rc ^ 3 * (R⁻¹) ^ 3) atTop (𝓝 1) := by
      simpa using ((tendsto_inv_atTop_zero.pow 3).const_mul (rc ^ 3)).const_add 1
    have h2 := (tendsto_const_nhds (x := M)).div this one_ne_zero
    rw [div_one] at h2; exact h2
  · simp only [m]; field_simp; ring
  · simp only [ρ]; field_simp; ring

/-- Horizon cubic: `g(x) - (u - 4/27) = (x - 2/3)² (x + 1/3)`. -/
lemma horizon_cubic_shift (u x : ℝ) : x ^ 3 - x ^ 2 + u - (u - 4 / 27) = (x - 2 / 3) ^ 2 * (x + 1 / 3) := by
  ring

theorem horizons_none {u : ℝ} (hu : 4 / 27 < u) : ∀ x : ℝ, 0 < x → x ^ 3 - x ^ 2 + u ≠ 0 := by
  intro x hx h
  have := horizon_cubic_shift u x
  nlinarith [sq_nonneg (x - 2 / 3)]

theorem horizons_extremal : ∀ x : ℝ, 0 < x → (x ^ 3 - x ^ 2 + 4 / 27 = 0 ↔ x = 2 / 3) := by
  intro x hx
  have := horizon_cubic_shift (4 / 27) x
  constructor
  · intro h
    have h2 : (x - 2 / 3) ^ 2 * (x + 1 / 3) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3; linarith
    · linarith
  · rintro rfl; norm_num

theorem horizons_two {u : ℝ} (hu : 0 < u) (hu' : u < 4 / 27) :
    ∃ xm xp, 0 < xm ∧ xm < 2 / 3 ∧ 2 / 3 < xp ∧ xp < 1 ∧
      xm ^ 3 - xm ^ 2 + u = 0 ∧ xp ^ 3 - xp ^ 2 + u = 0 ∧
      ∀ x, 0 < x → x ^ 3 - x ^ 2 + u = 0 → x = xm ∨ x = xp := by
  let g := fun x : ℝ => x ^ 3 - x ^ 2 + u
  have hc : Continuous g := by fun_prop
  have g0 : 0 < g 0 := by simp [g, hu]
  have g23 : g (2 / 3) < 0 := by simp only [g]; norm_num; linarith
  have g1 : 0 < g 1 := by simp [g, hu]
  obtain ⟨xm, hxm, hgm⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 2 / 3) hc.continuousOn ⟨g23, g0⟩
  obtain ⟨xp, hxp, hgp⟩ := intermediate_value_Ioo (by norm_num : (2 / 3 : ℝ) ≤ 1) hc.continuousOn ⟨g23, g1⟩
  refine ⟨xm, xp, hxm.1, hxm.2, hxp.1, hxp.2, hgm, hgp, fun x hx hgx => ?_⟩
  -- strict monotonicity on each branch, by factoring differences
  have hdiff : ∀ a b : ℝ, g a - g b = (a - b) * (a ^ 2 + a * b + b ^ 2 - a - b) := by
    intro a b; simp only [g]; ring
  simp only [g] at hgm hgp
  by_cases h1 : x < 2 / 3
  · left
    by_contra hne
    have hQ : x ^ 2 + x * xm + xm ^ 2 - x - xm < 0 := by
      nlinarith [mul_pos hx (sub_pos.2 h1), mul_pos hxm.1 (sub_pos.2 hxm.2),
        mul_pos hxm.1 (sub_pos.2 h1), mul_pos hx (sub_pos.2 hxm.2)]
    have hprod : (x - xm) * (x ^ 2 + x * xm + xm ^ 2 - x - xm) = 0 := by
      have := hdiff x xm; simp only [g] at this; rw [← this, hgx, hgm]; ring
    rcases mul_eq_zero.mp hprod with h | h
    · exact hne (by linarith)
    · linarith
  · right
    have hx23 : 2 / 3 ≤ x := not_lt.mp h1
    by_contra hne
    have hQ : 0 < x ^ 2 + x * xp + xp ^ 2 - x - xp := by
      nlinarith [mul_nonneg hx.le (sub_nonneg.2 hx23), mul_pos (by linarith [hxp.1] : (0:ℝ) < xp) (sub_pos.2 hxp.1),
        mul_pos hx (sub_pos.2 hxp.1), mul_nonneg (by linarith [hxp.1] : (0:ℝ) ≤ xp) (sub_nonneg.2 hx23)]
    have hprod : (x - xp) * (x ^ 2 + x * xp + xp ^ 2 - x - xp) = 0 := by
      have := hdiff x xp; simp only [g] at this; rw [← this, hgx, hgp]; ring
    rcases mul_eq_zero.mp hprod with h | h
    · exact hne (by linarith)
    · linarith

/-- Surface gravity at a horizon of the regular metric. -/
theorem regular_surface_gravity {rs rc r : ℝ} (hrs : 0 < rs) (hr : 0 < r) (hrc : 0 < rc)
    (hh : r ^ 3 + rc ^ 3 = rs * r ^ 2) :
    HasDerivAt (fun ρ : ℝ => 1 - rs * ρ ^ 2 / (ρ ^ 3 + rc ^ 3)) ((3 * r - 2 * rs) / (rs * r)) r := by
  have hd : r ^ 3 + rc ^ 3 ≠ 0 := by positivity
  have := (((hasDerivAt_pow 2 r).const_mul rs).div ((hasDerivAt_pow 3 r).add_const (rc ^ 3)) hd).const_sub 1
  convert this using 1
  rw [hh]; field_simp; ring

/-- Temperature, entropy and the core work of the outer horizon; first-law residue. -/
theorem regular_horizon_thermo {G M c ħ k x : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hħ : 0 < ħ)
    (hk : 0 < k) (hx : 2 / 3 < x) (hx1 : x < 1) :
    let rs := 2 * G * M / c ^ 2
    let a := c ^ 2 * ((3 * x - 2) / (x * rs)) / 2
    let T := ħ * a / (2 * π * c) / k
    let S := fun M : ℝ => k * c ^ 3 * (4 * π * (x * (2 * G * M / c ^ 2)) ^ 2) / (4 * ħ * G)
    k * T = ħ * c ^ 3 / (8 * π * G * M) * ((3 * x - 2) / x) ∧
    S M = 4 * π * k * G * M ^ 2 * x ^ 2 / (ħ * c) ∧
    M * c ^ 2 - 2 * T * S M = M * c ^ 2 * (1 - x) * (3 * x + 1) ∧
    0 < M * c ^ 2 * (1 - x) * (3 * x + 1) ∧
    HasDerivAt S (2 * S M / M) M ∧
    c ^ 2 - T * (2 * S M / M) = c ^ 2 * (1 - x) * (3 * x + 1) := by
  intro rs a T S
  have hpi := pi_pos
  have hx0 : 0 < x := by linarith
  have hTS : M * c ^ 2 - 2 * T * S M = M * c ^ 2 * (1 - x) * (3 * x + 1) := by
    simp only [T, S, a, rs]; field_simp; ring
  refine ⟨?_, ?_, hTS, ?_, ?_, ?_⟩
  · simp only [T, a, rs]; field_simp; ring
  · simp only [S]; field_simp; ring
  · have : 0 < 1 - x := by linarith
    positivity
  · have := ((hasDerivAt_pow 2 M).const_mul (k * c ^ 3 * (4 * π * (x * (2 * G / c ^ 2)) ^ 2) / (4 * ħ * G)))
    convert this using 1
    · funext m; simp only [S]; field_simp
    · simp only [S]; field_simp; ring
  · have : c ^ 2 - T * (2 * S M / M) = (M * c ^ 2 - 2 * T * S M) / M := by field_simp
    rw [this, hTS]; field_simp

/-- Energy conditions of the regular source. -/
theorem regular_energy_conditions {rc r ρc2 : ℝ} (hrc : 0 < rc) (hr : 0 ≤ r) (hρ : 0 < ρc2) :
    let pt := ρc2 * (2 * r ^ 3 - rc ^ 3) / (r ^ 3 + rc ^ 3)
    let pr := -ρc2
    (0 ≤ ρc2 + pr ∧ 0 ≤ ρc2 + pt) ∧
    ((|pr| ≤ ρc2 ∧ |pt| ≤ ρc2) ↔ r ^ 3 ≤ 2 * rc ^ 3) ∧
    (0 ≤ ρc2 + pr + 2 * pt ↔ rc ^ 3 ≤ 2 * r ^ 3) := by
  intro pt pr
  have hd : 0 < r ^ 3 + rc ^ 3 := by positivity
  have hpt : ρc2 + pt = ρc2 * (3 * r ^ 3) / (r ^ 3 + rc ^ 3) := by simp only [pt]; field_simp; ring
  refine ⟨⟨by simp [pr], by rw [hpt]; positivity⟩, ?_, ?_⟩
  · simp only [pr, pt, abs_neg, abs_of_pos hρ, le_refl, true_and]
    rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos hd, div_le_iff₀ hd]
    rw [mul_le_mul_iff_right₀ hρ, abs_le]
    constructor
    · rintro ⟨_, h2⟩; linarith
    · intro h; exact ⟨by nlinarith [pow_nonneg hr 3], by linarith⟩
  · simp only [pr, pt]
    rw [show ρc2 + -ρc2 + 2 * (ρc2 * (2 * r ^ 3 - rc ^ 3) / (r ^ 3 + rc ^ 3))
        = 2 * ρc2 * (2 * r ^ 3 - rc ^ 3) / (r ^ 3 + rc ^ 3) by ring]
    rw [div_nonneg_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · nlinarith
      · linarith
    · intro h; left; exact ⟨by nlinarith, hd.le⟩

/-- Photon sphere: stationarity of `f/r²` is `2(x³+u)² = 3x⁵`. -/
theorem photon_sphere {u x : ℝ} (hx : 0 < x) (hu : 0 ≤ u) :
    HasDerivAt (fun y : ℝ => 1 / y ^ 2 - 1 / (y ^ 3 + u)) (-2 / x ^ 3 + 3 * x ^ 2 / (x ^ 3 + u) ^ 2) x ∧
    (-2 / x ^ 3 + 3 * x ^ 2 / (x ^ 3 + u) ^ 2 = 0 ↔ 2 * (x ^ 3 + u) ^ 2 = 3 * x ^ 5) := by
  have hd : 0 < x ^ 3 + u := by positivity
  constructor
  · have h1 := ((hasDerivAt_pow 2 x).inv (by positivity))
    have h2 := ((hasDerivAt_pow 3 x).add_const u).inv hd.ne'
    convert h1.sub h2 using 1
    · funext y; simp [one_div]
    · field_simp; ring
  · rw [show -2 / x ^ 3 + 3 * x ^ 2 / (x ^ 3 + u) ^ 2 = (3 * x ^ 5 - 2 * (x ^ 3 + u) ^ 2) / (x ^ 3 * (x ^ 3 + u) ^ 2) by
      field_simp; ring, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exfalso; have : 0 < x ^ 3 * (x ^ 3 + u) ^ 2 := by positivity
        linarith
    · intro h; left; linarith

/-- De Sitter-like core: exact remainder of the lapse function. -/
theorem regular_core {rs rc r : ℝ} (hrc : 0 < rc) (hr : 0 ≤ r) :
    1 - rs * r ^ 2 / (r ^ 3 + rc ^ 3) = 1 - rs / rc ^ 3 * r ^ 2 + rs * r ^ 5 / (rc ^ 3 * (r ^ 3 + rc ^ 3)) := by
  have : 0 < r ^ 3 + rc ^ 3 := by positivity
  field_simp; ring

/-- Scalar curvature profile `(r²(1−f))''/r²`. -/
theorem regular_curvature_profile {rs rc r : ℝ} (hrc : 0 < rc) (hr : 0 < r) :
    let F := fun ρ : ℝ => rs * ρ ^ 4 / (ρ ^ 3 + rc ^ 3)
    let F' := fun ρ : ℝ => rs * (ρ ^ 6 + 4 * ρ ^ 3 * rc ^ 3) / ((ρ ^ 3 + rc ^ 3) * (ρ ^ 3 + rc ^ 3))
    (∀ ρ, 0 ≤ ρ → HasDerivAt F (F' ρ) ρ) ∧
    HasDerivAt F' (6 * rs * rc ^ 3 * (2 * rc ^ 3 - r ^ 3) / (r ^ 3 + rc ^ 3) ^ 3 * r ^ 2) r := by
  intro F F'
  constructor
  · intro ρ hρ
    have hd : ρ ^ 3 + rc ^ 3 ≠ 0 := by positivity
    convert ((hasDerivAt_pow 4 ρ).const_mul rs).div ((hasDerivAt_pow 3 ρ).add_const (rc ^ 3)) hd using 1
    simp only [F']; field_simp; ring
  · have hd : r ^ 3 + rc ^ 3 ≠ 0 := by positivity
    have hn : HasDerivAt (fun ρ : ℝ => rs * (ρ ^ 6 + 4 * ρ ^ 3 * rc ^ 3)) (rs * (6 * r ^ 5 + 12 * r ^ 2 * rc ^ 3)) r := by
      have := ((hasDerivAt_pow 6 r).add ((hasDerivAt_pow 3 r).mul_const (4 * rc ^ 3))).const_mul rs
      convert this using 1
      · funext ρ; simp only [Pi.add_apply]; ring
      · push_cast; ring
    have h3 : HasDerivAt (fun ρ : ℝ => ρ ^ 3 + rc ^ 3) (3 * r ^ 2) r := by
      simpa using (hasDerivAt_pow 3 r).add_const (rc ^ 3)
    have hden := h3.mul h3
    show HasDerivAt (fun ρ : ℝ => rs * (ρ ^ 6 + 4 * ρ ^ 3 * rc ^ 3) / ((ρ ^ 3 + rc ^ 3) * (ρ ^ 3 + rc ^ 3))) _ r
    refine (hn.div hden (mul_ne_zero hd hd)).congr_deriv ?_
    simp only [Pi.mul_apply]; field_simp; ring

/-- The static yield radius: unique positive root of `4πΔρR² + 8πτR = 2πκφc²`. -/
theorem yield_unique_root {Δρ τ κ φc : ℝ} (hΔ : 0 < Δρ) (hτ : 0 ≤ τ) (hκ : 0 < κ) (hφ : 0 < φc) :
    ∃! R : ℝ, 0 < R ∧ 4 * π * Δρ * R ^ 2 + 8 * π * τ * R = 2 * π * κ * φc ^ 2 := by
  have hpi := pi_pos
  set A := 4 * π * Δρ; set B := 8 * π * τ; set C := 2 * π * κ * φc ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 < C := by positivity
  have hD : 0 ≤ B ^ 2 + 4 * A * C := by positivity
  set s := √(B ^ 2 + 4 * A * C) with hs_def
  set R := (-B + s) / (2 * A)
  have hsq : s ^ 2 = B ^ 2 + 4 * A * C := Real.sq_sqrt hD
  have hReq : A * R ^ 2 + B * R = C := by
    have e : A * R ^ 2 + B * R = (s ^ 2 - B ^ 2) / (4 * A) := by simp only [R]; field_simp; ring
    rw [e, hsq]; field_simp; ring
  have hgt : B < s := by
    rw [hs_def, Real.lt_sqrt hB]; nlinarith
  refine ⟨R, ⟨div_pos (by linarith) (by positivity), ?_⟩, ?_⟩
  · exact hReq
  · rintro S ⟨hS, hSeq⟩
    have hRpos : 0 < R := div_pos (by linarith) (by positivity)
    have : (S - R) * (A * (S + R) + B) = 0 := by linear_combination hSeq - hReq
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · nlinarith

end QEG.PaperIV
