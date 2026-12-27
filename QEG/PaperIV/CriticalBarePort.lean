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

end QEG.PaperIV.CriticalBarePort
