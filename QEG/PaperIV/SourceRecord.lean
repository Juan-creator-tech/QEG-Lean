module

public import QEG.PaperIV.EnergyReduction
public import QEG.PaperIV.LiteralPotential
public import QEG.PaperI.OrbitAction
public import QEG.PaperI.Winding

/-!
# Paper IV, Thm. `thm:qegIVfullsourceDoesNotSelectCharged`: record, occupancy and TT amplitude

* `record_radius`: `Q_src = I₁² + tr S²` is the squared radius of `z = (I₁, S)`; the pure-trace and
  the charged strain of radius `r` have equal record `r²`, equal storage `c₄r⁴` and equal integrated
  record `r²μ(Ω)`, while their charged components are `0` and `rT`;
* `tt_amplitude_orbit`: on the return orbit the action `κ|a|²` (Paper I row 4102,
  `orbit_action_scaling`) scales by `a²` and the winding is unchanged (`winding_scale_invariant`).
-/

@[expose] public section

namespace QEG.PaperIV.SourceRecord

open Matrix

/-- **Record, storage and integrated record** (part (i)). -/
theorem record_radius (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.trace = 0) (hT2 : (T * T).trace = 1)
    (r c₄ μΩ : ℝ) :
    LogStrain.Qsrc ((r / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = r ^ 2 ∧
    LogStrain.Qsrc (r • T) = r ^ 2 ∧
    c₄ * LogStrain.Qsrc ((r / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ^ 2 = c₄ * r ^ 4 ∧
    c₄ * LogStrain.Qsrc (r • T) ^ 2 = c₄ * r ^ 4 ∧
    LogStrain.Qsrc ((r / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * μΩ = r ^ 2 * μΩ ∧
    LogStrain.Qsrc (r • T) * μΩ = r ^ 2 * μΩ ∧
    tracefree ((r / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 ∧ tracefree (r • T) = r • T := by
  have h1 : LogStrain.Qsrc ((r / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = r ^ 2 := by
    rw [LiteralPotential.Qsrc_eq_inv]
    simp [inv1, inv2, tracefree, trace_smul, Matrix.trace_one]
  have htr : (r • T).trace = 0 := by rw [trace_smul, hT, smul_zero]
  have htf : tracefree (r • T) = r • T := by simp [tracefree, htr]
  have h2 : LogStrain.Qsrc (r • T) = r ^ 2 := by
    rw [LiteralPotential.Qsrc_eq_inv]
    simp only [inv1, inv2, htf, htr, smul_mul_smul_comm, trace_smul, hT2, smul_eq_mul]; ring
  refine ⟨h1, h2, by rw [h1]; ring, by rw [h2]; ring, by rw [h1], by rw [h2], ?_, htf⟩
  simp [tracefree, trace_smul, Matrix.trace_one]

/-- **TT amplitude on the return orbit** (part (iii)): `Θ ↦ aΘ` keeps a solution of the linear TT
block, keeps the normalized angular map for `a > 0`, multiplies the orbit action `κ|·|²` by `a²`
(Paper I row 4102) and leaves the winding of the return orbit unchanged. -/
theorem tt_amplitude_orbit (K : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) (κ : ℝ) {Θ : Fin 2 → ℝ}
    (hΘ : K Θ = 0) {a : ℝ} (ha : 0 < a) (z : ℂ) (hz : z ≠ 0) (σ : ℝ) {ψ ψ' : ℝ → ℝ}
    (hψ : QEG.PaperI.Winding.IsLift (QEG.PaperI.Winding.orbit z σ) ψ)
    (hψ' : QEG.PaperI.Winding.IsLift (QEG.PaperI.Winding.orbit ((a : ℂ) * z) σ) ψ') :
    K (a • Θ) = 0 ∧ ‖a • Θ‖⁻¹ • (a • Θ) = ‖Θ‖⁻¹ • Θ ∧
      κ * QEG.PaperI.Orbit.sq2 (a • Θ) = a ^ 2 * (κ * QEG.PaperI.Orbit.sq2 Θ) ∧
      QEG.PaperI.Winding.winding ψ' = QEG.PaperI.Winding.winding ψ := by
  have hJ : ∀ (b : ℝ) (v : Fin 2 → ℝ), κ * QEG.PaperI.Orbit.sq2 (b • v) =
      b ^ 2 * (κ * QEG.PaperI.Orbit.sq2 v) := fun b v => by
    simp only [QEG.PaperI.Orbit.sq2, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨h1, h2, h3⟩ := EnergyReduction.tt_amplitude K (fun v => κ * QEG.PaperI.Orbit.sq2 v) hJ hΘ ha
  exact ⟨h1, h2, h3, QEG.PaperI.Winding.winding_scale_invariant z hz σ a ha hψ hψ'⟩

end QEG.PaperIV.SourceRecord
