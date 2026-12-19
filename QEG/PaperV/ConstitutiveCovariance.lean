module

public import Mathlib

/-!
# Paper V: covariant propagation of the constitutive coordinates

Thm. `thm:qegconstitutivemetrologicalclosure`, Cor. `cor:qegsuppSIcubiccheck`: `cOf`, `epsOf`, `KeOf`,
`maxwell_syzygies` (`c²με = 1`, `Z = μc`, `4πK_e = μc²`), `character_diagonal` (the metrological
character acts diagonally), `gravity_from_Ke` (`G_* = D_G(3/5)K_e⁻¹` inherits the stiffness).
-/

@[expose] public section
namespace QEG.PaperV.ConstitutiveCovariance

/-- The Maxwell pullbacks of the two electromagnetic masters `(μ, Z)`: `c = Z/μ`, `ε = μ/Z²`,
`4πK_e = Z²/μ`. -/
noncomputable def cOf (μ Z : ℝ) : ℝ := Z / μ
noncomputable def epsOf (μ Z : ℝ) : ℝ := μ / Z ^ 2
noncomputable def KeOf (μ Z : ℝ) : ℝ := Z ^ 2 / μ / (4 * Real.pi)

/-- **The Maxwell syzygies** (Thm. `thm:qegconstitutivemetrologicalclosure`): in every chart,
`c²με = 1`, `Z = μc` and `4πK_e = μc²`; the six electromagnetic rows are one `α`-determined image
of `(μ, Z)`. -/
theorem maxwell_syzygies {μ Z : ℝ} (hμ : μ ≠ 0) (hZ : Z ≠ 0) :
    cOf μ Z ^ 2 * μ * epsOf μ Z = 1 ∧ Z = μ * cOf μ Z ∧
      4 * Real.pi * KeOf μ Z = μ * cOf μ Z ^ 2 := by
  have := Real.pi_pos.ne'
  unfold cOf epsOf KeOf
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Diagonal action of the metrological character**: if the masters are rescaled by the
character, `μ ↦ uμ`, `Z ↦ vZ` (`u = λᵃ`, `v = λᵇ`), every pullback is rescaled by its own monomial —
`c` by `v/u`, `ε` by `u/v²`, `K_e` by `v²/u` — so the whole network sits in one chart and no
componentwise rescaling is generated. -/
theorem character_diagonal {μ Z u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hμ : μ ≠ 0) (hZ : Z ≠ 0) :
    cOf (u * μ) (v * Z) = v / u * cOf μ Z ∧ epsOf (u * μ) (v * Z) = u / v ^ 2 * epsOf μ Z ∧
      KeOf (u * μ) (v * Z) = v ^ 2 / u * KeOf μ Z := by
  have := Real.pi_pos.ne'
  unfold cOf epsOf KeOf
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **The local gravitational coefficient** `G_* = D_G(3/5)K_e⁻¹` inherits the inverse of the
electrostatic stiffness: a relative change `K_e ↦ (1 + δ)K_e` gives `G_* ↦ G_*/(1 + δ)`. -/
theorem gravity_from_Ke {DG Ke δ : ℝ} (hK : Ke ≠ 0) (hδ : 1 + δ ≠ 0) :
    DG * (3 / 5) * ((1 + δ) * Ke)⁻¹ = DG * (3 / 5) * Ke⁻¹ / (1 + δ) := by
  field_simp

end QEG.PaperV.ConstitutiveCovariance
