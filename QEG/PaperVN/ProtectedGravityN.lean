module

public import Mathlib
public import QEG.PaperIII.GravityExchange

/-!
# Paper V, Corollary 12.5: gravitational coupling of the protected quanta

* `canonical_coupling`: the canonical TT quantum `h = δG/κ_g` of the retained geometry has
  `κ_g² = 2/ζ` (Paper III row 8364, Cor 10.8, `canonical_chart`);
* `newtonian_exchange`: the nonrelativistic limit of graviton exchange between two quanta of rest
  energy `E_*` is `−𝒢⋆m²/r` (Paper III row 8096, Thm 10.4, `newton_potential`);
* `rutherford_value`: with the Rutherford momentum-transfer cross section
  `σ_T = 4π(𝒢⋆m/v²)² ln Λ_C` (CITED), `m = 22.16 m_N` (Thm 12.4) and `v = 300 km/s`,
  `ln Λ_C = 150`, `1.3·10⁻⁸⁶ < σ_T < 1.5·10⁻⁸⁶ cm²` and `3.6·10⁻⁶⁴ < σ_T/m < 4.0·10⁻⁶⁴ cm²/g`;
* `contact_value`: the quartic contact cross section `(γ₄/4)² ℓ_ap²` with `γ₄/4 = 1.3·10⁻⁹⁶` and
  `ℓ_ap = ħ_bulk c/E_*` lies in `(1.9, 2.4)·10⁻²²²` cm².
-/

@[expose] public section

namespace QEG.PaperVN.ProtectedGravity

open Real

theorem canonical_coupling (ζ : ℝ) (hζ : 0 < ζ) : ∃ κg : ℝ, 0 < κg ∧ κg ^ 2 = 2 / ζ ∧
    κg ^ 2 * (ζ / 2) = 1 := by
  refine ⟨Real.sqrt (2 / ζ), by positivity, Real.sq_sqrt (by positivity), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  exact (QEG.PaperIII.canonical_chart ζ hζ.ne' 0).1

theorem newtonian_exchange (G c m r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    -(4 * π * G / c ^ 4) * ((m * c ^ 2) * (m * c ^ 2)) * (1 / (4 * π * r)) = -(G * m * m / r) :=
  QEG.PaperIII.newton_potential G c m m r hc hr

/-- Two-sided bounds for `π`, enough for the evaluations below. -/
private lemma pi_bounds : 3.1415 < π ∧ π < 3.1416 := ⟨pi_gt_d4, pi_lt_d4⟩

/-- **Rutherford value** (cgs): `G ∈ [6.6742, 6.6744]·10⁻⁸`, `m_N ∈ [1.6726, 1.6750]·10⁻²⁴ g`,
`m = 22.16 m_N`, `v = 3·10⁷ cm/s`, `ln Λ_C = 150`. -/
theorem rutherford_value (G mN : ℝ) (hG1 : 6.6742e-8 ≤ G) (hG2 : G ≤ 6.6744e-8)
    (hm1 : 1.6726e-24 ≤ mN) (hm2 : mN ≤ 1.6750e-24) :
    let m := 22.16 * mN
    let σ := 4 * π * (G * m / (3e7) ^ 2) ^ 2 * 150
    1.3e-86 < σ ∧ σ < 1.5e-86 ∧ 3.6e-64 < σ / m ∧ σ / m < 4.0e-64 := by
  intro m σ
  obtain ⟨hp1, hp2⟩ := pi_bounds
  have hx1 : 6.6742e-8 * (22.16 * 1.6726e-24) / (3e7 : ℝ) ^ 2 ≤ G * m / (3e7) ^ 2 := by
    simp only [m]; gcongr
  have hx2 : G * m / (3e7) ^ 2 ≤ 6.6744e-8 * (22.16 * 1.6750e-24) / (3e7 : ℝ) ^ 2 := by
    simp only [m]; gcongr
  have hx0 : (0 : ℝ) ≤ 6.6742e-8 * (22.16 * 1.6726e-24) / (3e7 : ℝ) ^ 2 := by norm_num
  have hs1 : (6.6742e-8 * (22.16 * 1.6726e-24) / (3e7 : ℝ) ^ 2) ^ 2 ≤ (G * m / (3e7) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hx0 hx1 2
  have hs2 : (G * m / (3e7) ^ 2) ^ 2 ≤ (6.6744e-8 * (22.16 * 1.6750e-24) / (3e7 : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (hx0.trans hx1) hx2 2
  have hm : 0 < m := by simp only [m]; positivity
  have hσ1 : 1.3e-86 < σ := by
    simp only [σ]; norm_num at hs1 ⊢; nlinarith [mul_le_mul_of_nonneg_left hs1 (by positivity : (0:ℝ) ≤ 4 * π * 150)]
  have hσ2 : σ < 1.5e-86 := by
    simp only [σ]; norm_num at hs2 ⊢; nlinarith [mul_le_mul_of_nonneg_left hs2 (by positivity : (0:ℝ) ≤ 4 * π * 150)]
  refine ⟨hσ1, hσ2, ?_, ?_⟩
  · -- σ/m = 4π·150·G²m/v⁴
    have e : σ / m = 4 * π * 150 * G ^ 2 * m / (3e7 : ℝ) ^ 4 := by
      simp only [σ]; field_simp
    rw [e]; simp only [m]
    have : 6.6742e-8 ^ 2 * (22.16 * 1.6726e-24) ≤ G ^ 2 * (22.16 * mN) := by
      gcongr
    norm_num at this ⊢; nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 4 * π * 150)]
  · have e : σ / m = 4 * π * 150 * G ^ 2 * m / (3e7 : ℝ) ^ 4 := by
      simp only [σ]; field_simp
    rw [e]; simp only [m]
    have : G ^ 2 * (22.16 * mN) ≤ 6.6744e-8 ^ 2 * (22.16 * 1.6750e-24) := by
      gcongr
    norm_num at this ⊢; nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 4 * π * 150)]

/-- **Quartic contact** (cgs): the Compton length of the quanta is `ℓ_ap = ħ_bulk c/E_*` with
`ħ_bulk = S_pack(1 − 7α²) ħ_ch` (Paper V Section 1, `localized_actions`), `S_pack(1 − 7α²) ∈ [1.1739, 1.1744]`,
`ħ_ch c = 1.97327·10⁻¹⁴ GeV·cm`, `E_* = 22.16 m_N c²` with `m_Nc² ∈ [0.93827, 0.93957]` GeV and
`γ₄/4 = 1.3·10⁻⁹⁶`: the contact cross section `(γ₄/4)² ℓ_ap²` lies in `(1.9, 2.4)·10⁻²²²` cm². -/
theorem contact_value (S E : ℝ) (hS1 : 1.1739 ≤ S) (hS2 : S ≤ 1.1744)
    (hE1 : 22.16 * 0.93827 ≤ E) (hE2 : E ≤ 22.16 * 0.93957) :
    1.9e-222 < (1.3e-96 : ℝ) ^ 2 * (S * 1.97327e-14 / E) ^ 2 ∧
      (1.3e-96 : ℝ) ^ 2 * (S * 1.97327e-14 / E) ^ 2 < 2.4e-222 := by
  have hE : 0 < E := by linarith
  have h1 : 1.1739 * 1.97327e-14 / (22.16 * 0.93957) ≤ S * 1.97327e-14 / E := by
    gcongr
  have h2 : S * 1.97327e-14 / E ≤ 1.1744 * 1.97327e-14 / (22.16 * 0.93827) := by
    gcongr
  have h0 : (0:ℝ) ≤ 1.1739 * 1.97327e-14 / (22.16 * 0.93957) := by norm_num
  have s1 := pow_le_pow_left₀ h0 h1 2
  have s2 := pow_le_pow_left₀ (h0.trans h1) h2 2
  constructor <;> norm_num at s1 s2 ⊢ <;> nlinarith

end QEG.PaperVN.ProtectedGravity
