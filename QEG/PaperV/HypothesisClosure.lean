module

public import Mathlib
public import QEG.Gravity.LambdaChain
public import QEG.PaperIV.ReturnedDepth

/-!
# Paper V: the local quartic coupling from the carrier-ruler chart

`lambda_from_chart`: the localized action `(1-7α²)ħ_ch = ħ_loc` and the packing relation
`2π c⁵ ħ_loc ρ_vac S_pack = 1`, hypotheses of `lambda_identity`, follow from the chart
(`ħ_bulk = L²/c⁴`, `ρ_vac = 1/(2π c L²)`, `ħ_loc = ħ_bulk/S_pack`, `ħ_ch = ħ_bulk/S_ret`) and the
returned depth `S_ret = (1-7α²) S_pack` (`returned_depth_value`).
-/

@[expose] public section

open Real

namespace QEG.PaperV.Hypotheses

/-- **The local quartic coupling from the carrier-ruler chart** (Prop. `prop:v54onecoordinate`): in
the chart `ħ_bulk = L²/c⁴`, `ρ_vac = 1/(2π c L²)`, with `ħ_loc = ħ_bulk/S_pack`, the returned
depth `S_ret` of the localized support (`returned_depth_value`: `S_ret = (1 - 7α²) S_pack`),
`ħ_ch = ħ_bulk/S_ret` and `λ = ħ_ch ρ_vac/(2 S_ret)`, the localized action `(1-7α²) ħ_ch = ħ_loc`
and the packing relation `2π c⁵ ħ_loc ρ_vac S_pack = 1` are derived, and
`λ = 1/(4π c⁵ S_pack² (1-7α²)²)` (`lambda_identity` with its inputs discharged). -/
theorem lambda_from_chart (c L S α : ℝ) (hc : 0 < c) (hL : 0 < L) (hS : 0 < S)
    (hα : 0 < 1 - 7 * α ^ 2) :
    let ħ := L ^ 2 / c ^ 4
    let ρ := 1 / (2 * π * c * L ^ 2)
    let Sret := QEG.PaperIV.ReturnedDepth.depthReading α S 1
    let ħloc := ħ / S
    let ħch := ħ / Sret
    (1 - 7 * α ^ 2) * ħch = ħloc ∧ 2 * π * c ^ 5 * ħloc * ρ * S = 1 ∧
      ħch * ρ / (2 * Sret) = 1 / (4 * π * c ^ 5 * S ^ 2 * (1 - 7 * α ^ 2) ^ 2) := by
  intro ħ ρ Sret ħloc ħch
  have hSret : Sret = (1 - 7 * α ^ 2) * S := QEG.PaperIV.ReturnedDepth.returned_depth_value α S
  have hπ : 0 < π := pi_pos
  have hch : (1 - 7 * α ^ 2) * ħch = ħloc := by
    simp only [ħch, ħloc, hSret]; field_simp
  have hpack : 2 * π * c ^ 5 * ħloc * ρ * S = 1 := by
    simp only [ħloc, ħ, ρ]; field_simp
  refine ⟨hch, hpack, ?_⟩
  have hρ : 0 < ρ := by positivity
  have := QEG.Gravity.LambdaChain.lambda_identity c S α ħloc ħch ρ (ħch * ρ / (2 * Sret)) hc hS hα
    hρ hch hpack (by rw [hSret, mul_comm (1 - 7 * α ^ 2) S])
  exact this

end QEG.PaperV.Hypotheses
