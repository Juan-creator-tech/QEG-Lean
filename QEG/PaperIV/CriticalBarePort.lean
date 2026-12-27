module

public import QEG.PaperI.Locality
public import QEG.PaperIV.CriticalVortex

/-!
# Paper IV, Proposition 4.21: the critical charged defect from a bare port of Paper I

`critical_from_bare_port`: the magnetic block is a bare reading port of the record
(Paper I `BarePort`, Def. 3.3), with the record prepared on the magnetic block as its Riesz
representative `rieszMag` and read at its storage port `portRead`. Paper I's static reflexive
identity `DΦ = I_L` (`BarePort.static_return`) forces `portRead ∘ rieszMag = id`, i.e.
`λ_AH = 8c₄K/κ² = 1`; with `c₄ = (2DD*)⁻¹/4 = 1/(8DD*)` it reads `DD*κ² = K`.
-/

@[expose] public section

namespace QEG.PaperIV.CriticalBarePort

open QEG.PaperIV.Vortex QEG.PaperIV.Vortex.CriticalData

/-- **Critical charged defect** (Prop 4.21). -/
theorem critical_from_bare_port {C : QEG.PaperI.Carrier} {𝓗 : Type*}
    (P : QEG.PaperI.BarePort C ℝ 𝓗) {K κ c₄ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c₄)
    (hDΦ : ∀ r, P.D (P.Φ r) = portRead c₄ κ (rieszMag K κ r)) :
    8 * c₄ * K / κ ^ 2 = 1 ∧ (∀ D : ℝ, 0 < D → c₄ = 1 / (8 * D) → D * κ ^ 2 = K) := by
  have h1 : portRead c₄ κ (rieszMag K κ 1) = 1 := by
    rw [← hDΦ]; exact congrFun P.static_return 1
  simp only [portRead, rieszMag, mul_one] at h1
  have hcrit : 8 * c₄ * K = κ ^ 2 := by field_simp at h1; linarith
  refine ⟨by rw [hcrit]; field_simp, fun D hD hcD => ?_⟩
  rw [hcD] at hcrit; field_simp at hcrit; linarith

/-- Carrier of the witness: distinctions `Option ℝ`, trivial actions. -/
abbrev witnessCarrier : QEG.PaperI.Carrier where
  G := ℤˣ
  Pres := Unit
  actP := { smul := fun _ d => d, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  Dist := Option ℝ
  actD := { smul := fun _ d => d, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  chg := fun _ => none

/-- **Nonvacuity of the declared exclusion `bareMagnetic`**: at the critical coupling
`8c₄K = κ²` the Riesz preparation on the magnetic block and the reading at the storage port form a
bare port of Paper I. -/
noncomputable def criticalWitness {K κ c₄ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c₄)
    (hcrit : 8 * c₄ * K = κ ^ 2) : QEG.PaperI.BarePort witnessCarrier ℝ ℝ where
  dat x := {some (portRead c₄ κ x)}
  before := ∅
  ρ := some
  ρ_inj := Option.some_injective _
  fresh _ := by simp
  Φ := rieszMag K κ
  D := portRead c₄ κ
  prep v := by
    have : portRead c₄ κ (rieszMag K κ v) = v := by
      simp only [portRead, rieszMag]
      have h4 : (4 : ℝ) * c₄ ≠ 0 := by positivity
      have h2 : (2 : ℝ) * K ≠ 0 := by positivity
      field_simp
      linear_combination (-v) * hcrit
    simp [this]
  read _ := by simp

theorem criticalWitness_port {K κ c₄ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hc : 0 < c₄)
    (hcrit : 8 * c₄ * K = κ ^ 2) (r : ℝ) :
    (criticalWitness hK hκ hc hcrit).D ((criticalWitness hK hκ hc hcrit).Φ r) =
      portRead c₄ κ (rieszMag K κ r) := rfl

end QEG.PaperIV.CriticalBarePort
