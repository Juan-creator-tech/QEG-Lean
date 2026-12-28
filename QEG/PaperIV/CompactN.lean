module

public import Mathlib
public import QEG.PaperIV.Compact
public import QEG.PaperIV.ShadowRangeN

/-!
# Paper IV, §13: complements to `Compact` (yield substitution, total mass of the profile)
-/

@[expose] public section

open Real Filter Topology MeasureTheory

namespace QEG.PaperIV.CompactN

/-- **Yield substitution** (Prop. 13.2 (ii)): with `a = (4πκφ_c)⁻¹`,
`2πκφ_c² = 1/(8πκa²)`, and the yield condition at `R_y = a|Q|` is the displayed equation. -/
theorem yield_substitution {κ φc Q Δρ τ : ℝ} (hκ : 0 < κ) (hφ : 0 < φc) :
    let a := 1 / (4 * π * κ * φc)
    2 * π * κ * φc ^ 2 = 1 / (8 * π * κ * a ^ 2) ∧
      (4 * π * Δρ * (a * |Q|) ^ 2 + 8 * π * τ * (a * |Q|) = 2 * π * κ * φc ^ 2 ↔
        4 * π * a ^ 2 * Q ^ 2 * Δρ + 8 * π * a * |Q| * τ = 1 / (8 * π * κ * a ^ 2)) := by
  intro a
  have hpi := pi_pos
  have h1 : 2 * π * κ * φc ^ 2 = 1 / (8 * π * κ * a ^ 2) := by
    simp only [a]; field_simp; ring
  refine ⟨h1, ?_⟩
  rw [← h1, mul_pow, sq_abs]
  constructor <;> intro h <;> linarith

/-- **Total mass of the compliance profile**: `∫₀^∞ 4πR²ρ_cmp(R) dR = M`. -/
theorem profile_total_mass {M rc : ℝ} (hM : 0 < M) (hrc : 0 < rc) :
    ∫ R in Set.Ioi (0 : ℝ), 4 * π * R ^ 2 * (3 * M * rc ^ 3 / (4 * π * (R ^ 3 + rc ^ 3) ^ 2)) = M := by
  have hP := QEG.PaperIV.compliance_profile hM hrc
  simp only at hP
  obtain ⟨hd, hpos, hlim, -, -⟩ := hP
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun R : ℝ => M * R ^ 3 / (R ^ 3 + rc ^ 3))
    (fun x (hx : x ∈ Set.Ici (0 : ℝ)) => hd x hx)
    (fun x (hx : x ∈ Set.Ioi (0 : ℝ)) => by
      have := hpos x (le_of_lt hx); have hx2 : 0 ≤ x ^ 2 := sq_nonneg x; positivity) hlim
  rw [hint]; simp

/-- **Central curvature and asymptotics** (Thm 13.4 (i)): `𝓡(0) = 6r_sr_c³·2r_c³/r_c⁹ = 12r_s/r_c³`,
`Λ_eff = 3r_s/r_c³` gives `𝓡(0) = 4Λ_eff`, and `f − (1 − r_s/r) = r_sr_c³/(r(r³ + r_c³))`,
bounded by `r_sr_c³/r⁴`: `f = 1 − r_s/r + O(r⁻⁴)`. -/
theorem regular_centre_asymptotics {rs rc r : ℝ} (hrs : 0 < rs) (hrc : 0 < rc) (hr : 0 < r) :
    6 * rs * rc ^ 3 * (2 * rc ^ 3 - 0 ^ 3) / (0 ^ 3 + rc ^ 3) ^ 3 = 12 * rs / rc ^ 3 ∧
      12 * rs / rc ^ 3 = 4 * (3 * rs / rc ^ 3) ∧
      (1 - rs * r ^ 2 / (r ^ 3 + rc ^ 3)) - (1 - rs / r) = rs * rc ^ 3 / (r * (r ^ 3 + rc ^ 3)) ∧
      rs * rc ^ 3 / (r * (r ^ 3 + rc ^ 3)) ≤ rs * rc ^ 3 / r ^ 4 := by
  refine ⟨by field_simp; ring, by ring, by field_simp; ring, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith [pow_pos hrc 3, pow_pos hr 4]

/-- **Approach to the extremal horizon** (Thm 13.4 (iv)): a root `x > 0` of `x³ − x² + u = 0`
has `(x − 2/3)² ≤ 3(4/27 − u)`, so `x_+ → 2/3` as `u ↑ 4/27`, and then `(3x_+ − 2)/x_+ → 0`:
the surface gravity and temperature vanish. -/
theorem extremal_approach {u x : ℝ} (hx : 0 < x) (h : x ^ 3 - x ^ 2 + u = 0) :
    (x - 2 / 3) ^ 2 ≤ 3 * (4 / 27 - u) ∧ |(3 * x - 2) / x| ≤ 3 * |x - 2 / 3| / x := by
  constructor
  · have hs := QEG.PaperIV.horizon_cubic_shift u x
    have : (x - 2 / 3) ^ 2 * (x + 1 / 3) = 4 / 27 - u := by linarith
    have h3 : (x - 2 / 3) ^ 2 * (1 / 3) ≤ (x - 2 / 3) ^ 2 * (x + 1 / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    linarith
  · rw [abs_div, abs_of_pos hx]
    apply div_le_div_of_nonneg_right _ hx.le
    rw [show 3 * x - 2 = 3 * (x - 2 / 3) by ring, abs_mul]; norm_num

/-- **Extremal shape value to ten digits**: `0.5291336839 < (4/27)^{1/3} < 0.5291336840`. -/
theorem eta_ext_fine : (0.5291336839 : ℝ) ^ 3 < 4 / 27 ∧ (4 / 27 : ℝ) < 0.5291336840 ^ 3 := by
  constructor <;> norm_num

/-- **Extremal shadow change to eight digits**: from the endpoint enclosure of `b/r_s`,
`−0.05373555 < Δ(4/27) < −0.05373554`, i.e. `Δ(4/27) = −5.373554…%`. -/
theorem shadow_endpoint_fine {x : ℝ}
    (hx : 25 / 24 < x ∧ 2 * (x ^ 3 + 4 / 27) ^ 2 = 3 * x ^ 5 ∧ x ≤ 3 / 2) :
    -0.05373555 < x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27)) / (3 * √3 / 2) - 1 ∧
      x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27)) / (3 * √3 / 2) - 1 < -0.05373554 := by
  obtain ⟨-, ⟨hb1, hb2⟩, -⟩ := QEG.PaperIV.ShadowN.photon_endpoint hx
  set b := x / √(1 - x ^ 2 / (x ^ 3 + 4 / 27))
  have hs1 : (1.7320508075 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs2 : √3 < (1.7320508076 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hd : 0 < 3 * √3 / 2 := by positivity
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; nlinarith

/-- **No photon root beyond `3/2`**: for `u ≥ 0` and `x > 3/2`, `2(x³ + u)² > 3x⁵`, so the root
of `photon_outer_root` is the largest root. -/
theorem photon_no_root_above {u x : ℝ} (hu : 0 ≤ u) (hx : 3 / 2 < x) :
    3 * x ^ 5 < 2 * (x ^ 3 + u) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : 3 * x ^ 5 < 2 * x ^ 6 := by
    have : 3 * x ^ 5 < 2 * x * x ^ 5 := by
      apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
    nlinarith
  have h2 : x ^ 6 ≤ (x ^ 3 + u) ^ 2 := by nlinarith [pow_pos hx0 3]
  nlinarith

/-- **Dimensionless horizon observables** (Cor. 13.9): with `a_+ = c²(3x_+ − 2)/(2r_sx_+)`,
`k_BT_+ = ħa_+/(2πc)` and `S_+ = k_Bc³·4πr_s²x_+²/(4ħG)`, the ratios
`r_sa_+/c²`, `r_sk_BT_+/(ħc)` and `ħGS_+/(k_Bc³r_s²)` are `(3x_+ − 2)/(2x_+)`,
`(3x_+ − 2)/(4πx_+)` and `πx_+²`. -/
theorem horizon_ratios {G c ħ k rs x : ℝ} (hG : 0 < G) (hc : 0 < c) (hħ : 0 < ħ) (hk : 0 < k)
    (hrs : 0 < rs) (hx : 0 < x) :
    let a := c ^ 2 * ((3 * x - 2) / (x * rs)) / 2
    let kT := ħ * a / (2 * π * c)
    let S := k * c ^ 3 * (4 * π * (x * rs) ^ 2) / (4 * ħ * G)
    rs * a / c ^ 2 = (3 * x - 2) / (2 * x) ∧ rs * kT / (ħ * c) = (3 * x - 2) / (4 * π * x) ∧
      ħ * G * S / (k * c ^ 3 * rs ^ 2) = π * x ^ 2 := by
  intro a kT S
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_⟩ <;> simp only [a, kT, S] <;> field_simp <;> ring

end QEG.PaperIV.CompactN
