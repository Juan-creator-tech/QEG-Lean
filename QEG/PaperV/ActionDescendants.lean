module

public import Mathlib
public import QEG.PaperIV.ElectronSector
public import QEG.PaperIV.NucleonCavity
public import QEG.PaperIV.OneEnergy

/-!
# Paper V, Supplement: the intrinsic action element and the correlated mass descendants

Supp. Thm. `thm:qegsuppactionmassdependency` and Supp. Prop. `prop:qeguvscalarport`, on the
Paper IV ground closures:

* `chart_invariance`: phase ratios and normalized frequencies are invariant under the bulk–localized
  chart map;
* `electron_relation`: the charged closure gives `m_ec² = (18/5)D_e(4πα μ³c³ħ_ch)^{1/2}`
  (from `QEG.PaperIV.ElectronSector.action_relation`);
* `cavity_relation`: the cavity scale is `E_*/(2π²S(1 - 7α²))` (from
  `QEG.PaperIV.NucleonCavity.cavity_scale`);
* `descendant_ratio`: the dimensionless descendants cancel the common coordinate;
* `port_norm`, `localized_coupling`, `quartic_coupling`: `DD* = S_ret²`,
  `λ_loc = λ_vac/S_ret² = ħ_ch ρ_vac/(2S_ret)` and `λ = 4c₄/ρ_vac = 2/(DD*ρ_vac)`.
-/

@[expose] public section
namespace QEG.PaperV.ActionDescendants
open Real

/-- **One intrinsic action element** (Supp. Thm. `thm:qegsuppactionmassdependency`): the action and
every localized energy acquire the same factor `D` under the bulk–localized chart map, so phase
ratios `S/ħ` and normalized frequencies `E/(ħω)` are invariant. -/
theorem chart_invariance {D S ħ E ω : ℝ} (hD : D ≠ 0) :
    (D * S) / (D * ħ) = S / ħ ∧ (D * E) / (D * ħ * ω) = E / (ħ * ω) := by
  constructor
  · rcases eq_or_ne ħ 0 with h | h
    · simp [h]
    · field_simp
  · rcases eq_or_ne (ħ * ω) 0 with h | h
    · have : D * ħ * ω = 0 := by rw [mul_assoc, h, mul_zero]
      rw [this, h]; simp
    · have : D * ħ * ω ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero hD h
      field_simp

/-- **Item 1, the charged closure**: with `q_*² = 4παħ_ch εc` and the vacuum chart `εμc² = 1`, the
order-zero energy `(18/5)μq_*/ε` with its boundary moments `D_e` is the weight-zero relation
`m_ec² = (18/5)D_e(4πα μ³c³ħ_ch)^{1/2}` (Paper IV, `QEG.PaperIV.ElectronSector.action_relation`). -/
theorem electron_relation {μ c ε ħch α q De : ℝ} (hμ : 0 < μ) (hc : 0 < c) (hħ : 0 < ħch)
    (hα : 0 < α) (hε : ε * μ * c ^ 2 = 1) (hq : 0 < q) (hq2 : q ^ 2 = 4 * π * α * ħch * c * ε) :
    18 / 5 * (μ * q / ε) * De = 18 / 5 * De * Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3 * ħch) := by
  rw [QEG.PaperIV.ElectronSector.action_relation hμ hc hħ hα hε hq hq2]; ring

/-- **Item 2, the cavity**: in the localized coordinate `ħ_ch = ħ_bulk/(S(1 - 7α²))` with the cell
energy `E_* = ħ_bulk c/ℓ`, the order-zero scale `ħ_ch c/(2π²ℓ)` of Paper IV
(`QEG.PaperIV.NucleonCavity.cavity_scale`) is `E_*/(2π²S(1 - 7α²))`, a weight-zero multiple of
`E_*`. -/
theorem cavity_relation {ħb c ℓ S α : ℝ} (hℓ : ℓ ≠ 0) (hS : S ≠ 0) (h7 : 1 - 7 * α ^ 2 ≠ 0) :
    2 * (1 / (2 * π)) ^ 2 * ((ħb / (S * (1 - 7 * α ^ 2))) * (c / ℓ)) =
      (ħb * c / ℓ) / (2 * π ^ 2 * S * (1 - 7 * α ^ 2)) := by
  rw [QEG.PaperIV.NucleonCavity.cavity_scale hℓ]
  have := pi_pos.ne'; field_simp

/-- **Items 3–4, the dimensionless descendants**: every mass ratio cancels the common dimensional
coordinate, so a pullback `λ > 0` of the action chart leaves it unchanged. -/
theorem descendant_ratio {m₁ m₂ lam : ℝ} (hlam : lam ≠ 0) : (lam * m₁) / (lam * m₂) = m₁ / m₂ := by
  first
  | exact QEG.PaperIV.OneEnergy.ratio_rescale
  | apply QEG.PaperIV.OneEnergy.ratio_rescale <;> assumption

/-! ### Scalar port of the saturating channel (Supp. Prop. `prop:qeguvscalarport`) -/

/-- With readout `D u = c₁∫u dϑ` and storage `‖u‖² = c₂∫|u|² dϑ` on a depth interval of Haar
length `S`, `D*s = (c₁/c₂)s` and `DD* = c₁²S/c₂`; the cell storage `c₂S = 1` and the returned readout
`c₁ = 1 - 7α²` give `DD* = S_ret²` with `S_ret = S(1 - 7α²)`. -/
theorem port_norm {c₁ c₂ S α : ℝ} (hc₂ : c₂ ≠ 0) (hstore : c₂ * S = 1) (hread : c₁ = 1 - 7 * α ^ 2) :
    c₁ ^ 2 * S / c₂ = (S * (1 - 7 * α ^ 2)) ^ 2 := by
  have : S = 1 / c₂ := by field_simp; linarith
  subst hread; rw [this]; field_simp

/-- The localized coupling `λ_loc = λ_vac/S_ret²` with `λ_vac = ½ħ_bulk ρ_vac` and
`ħ_ch = ħ_bulk/S_ret` is `ħ_ch ρ_vac/(2S_ret)`; with `c₄ = (2DD*)⁻¹` (Paper IV
`QEG.PaperIV.StoragePort.stored_energy`), `λ = 4c₄/ρ_vac = 2/(DD* ρ_vac)`. -/
theorem localized_coupling {ħb ρ Sr : ℝ} (hS : Sr ≠ 0) :
    (1 / 2 * ħb * ρ) / Sr ^ 2 = (ħb / Sr) * ρ / (2 * Sr) := by
  field_simp

theorem quartic_coupling {DD ρ : ℝ} (hD : DD ≠ 0) (hρ : ρ ≠ 0) :
    4 * (2 * DD)⁻¹ / ρ = 2 / (DD * ρ) := by
  field_simp; ring

end QEG.PaperV.ActionDescendants
