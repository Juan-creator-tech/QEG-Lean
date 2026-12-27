module

public import Mathlib

/-!
# Paper IV, Prop 4.19 and Lemma 4.20: radial and vector masses, critical coupling (charts)

* `potential_quadratic`: `c₄((v + h)² − v²)² = 4c₄v²h² + h³(4c₄v + c₄h)`;
* `covariant_split`: for `Y = (v + h)e^{Iχ}`, `|∂Y − IaY|² = h'² + (v + h)²(χ' − a)²` (one component);
* `mass_charts`: with `c_V = Kq_*²/ħ²` and `K = ħ/(4πα)`, `κv²/K = κq_*²v²/(ħ²c_V) = 4πακv²/ħ` and
  `8c₄K/κ² = 8c₄c_Vħ²/(κ²q_*²)`.
-/

@[expose] public section

namespace QEG.PaperIV.AHMasses

/-- The potential at quadratic order around the vacuum circle. -/
theorem potential_quadratic (c₄ v h : ℝ) :
    c₄ * ((v + h) ^ 2 - v ^ 2) ^ 2 = 4 * c₄ * v ^ 2 * h ^ 2 + h ^ 3 * (4 * c₄ * v + c₄ * h) := by
  ring

/-- **The covariant kinetic term in polar form**: along one direction, for `Y = (v + h)e^{Iχ}`,
`∂Y − IaY = (h' + I(v + h)(χ' − a))e^{Iχ}` and `|∂Y − IaY|² = h'² + (v + h)²(χ' − a)²`. -/
theorem covariant_split (v h h' χ χ' a : ℝ) :
    Complex.normSq (((h' : ℂ) + Complex.I * ((v + h) * (χ' - a) : ℝ)) *
        Complex.exp (Complex.I * χ)) = h' ^ 2 + (v + h) ^ 2 * (χ' - a) ^ 2 := by
  rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _)]
  rw [show Complex.I * (χ : ℂ) = (χ : ℂ) * Complex.I by ring, Complex.norm_exp_ofReal_mul_I]
  simp [Complex.normSq_apply]; ring

/-- **The two charts** (Lemma 4.20): `c_V = Kq_*²/ħ²`, `K = ħ/(4πα)`. -/
theorem mass_charts (κ v c₄ K q ħ α : ℝ) (hK : K ≠ 0) (hq : q ≠ 0) (hħ : ħ ≠ 0) (hκ : κ ≠ 0)
    (hα : α ≠ 0) :
    let cV := K * q ^ 2 / ħ ^ 2
    κ * v ^ 2 / K = κ * q ^ 2 * v ^ 2 / (ħ ^ 2 * cV) ∧
    8 * c₄ * K / κ ^ 2 = 8 * c₄ * cV * ħ ^ 2 / (κ ^ 2 * q ^ 2) ∧
    (K = ħ / (4 * Real.pi * α) → κ * v ^ 2 / K = 4 * Real.pi * α * κ * v ^ 2 / ħ) := by
  intro cV
  refine ⟨by simp only [cV]; field_simp, by simp only [cV]; field_simp, fun h => ?_⟩
  rw [h]; field_simp

end QEG.PaperIV.AHMasses
