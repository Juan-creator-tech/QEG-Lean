module

public import QEG.Unification.Chain.PhaseHistory
public import QEG.PaperIII.CubeCochain
public import QEG.PaperIII.GravityExchange
public import QEG.PaperIII.TorsionalChain
public import QEG.Unification.Chain.Calibration

@[expose] public section

/-!
# Paper III, §8: the azimuthal torsional normalization on the chain

`Kmu_chain` (Theorem 8.7): the quarter-turn response of a normalized transverse direction is
`π/2` from the postulate (`quarter_response`, G&E phase loop); the torsional readout is the ordinary
trace over the rank-two transverse fibre `P_T = I − k kᵀ` (both transverse directions are physical
channels, Gauss reduction, long Paper II Thm 6.24 = AFLB row 1184), so `K_μ = tr(Υ P_T) = π`.
-/

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI Matrix

/-- **`K_μ = π`** (Theorem 8.7), from the postulate. -/
theorem Kmu_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {g : ℝ} (L : PhaseLoop 𝒲 g) (k : Fin 3 → ℝ)
    (hk : k ⬝ᵥ k = 1) :
    (L.quarter.response • (1 - vecMulVec k k : Matrix (Fin 3) (Fin 3) ℝ)).trace = Real.pi := by
  rw [quarter_response h𝒲 L, trace_smul, (transverse_projector k hk).2.1, smul_eq_mul]; ring

/-- **The torsional stiffness is the permeability** (Proposition 8.9): the torsional potential `A_T` is
defined by `∇ × A_T = H = μ⁻¹ B`; the torsional energy `½ κ_T |H|²` and the Maxwell magnetic energy
`½ μ⁻¹ |B|²` are one quadratic form on the one static transverse block (one block, one Hessian, one
modulus: Paper I Lemma 5.24, G&E row 90 `calibration`). Then `κ_T = μ`. -/
theorem torsional_maxwell (μ κT : ℝ) (hμ : 0 < μ)
    (hone : ∀ H : Fin 3 → ℝ, 1 / 2 * κT * (H ⬝ᵥ H) = 1 / 2 * μ⁻¹ * ((μ • H) ⬝ᵥ (μ • H))) :
    κT = μ := by
  have h := (torsional_dual_charts μ hμ)
  apply h 0 |>.2.2.2
  intro H
  rw [hone H, (torsional_dual_charts μ hμ H).1]

/-- **The torsional stiffness is the permeability, on the chain** (Proposition 8.9). The torsional
energy of the static transverse datum is `½ κ |H|²` with `κ` the carrier modulus of the torsional
port (`TorsionalPort.K_eq`); its Maxwell magnetic energy is `½ μ⁻¹ |B|²` with `B = μ H` (definition of
the torsional potential, `∇ × A_T = H = μ⁻¹ B`). The two are two determinations of the energy of one
static datum, read as one quantity (`factorWorld`, the `oneScalar` pattern), and the postulate makes
them equal. Declared exclusion: the reciprocal chart `B = μ⁻¹ H` (coefficient `μ⁻¹` for `A_T`) would
make `μ` a compliance, contrary to the prescribed-flux reading of the Coulomb coefficient (G&E row
290). Then `μ = κ`. -/
theorem torsional_maxwell_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (μ : ℝ)
    (hμ : 0 < μ)
    (hread : ∀ H : Fin 3 → ℝ, (factorWorld 𝒲.B fun b : Bool =>
      if b then 1 / 2 * T.κ * (H ⬝ᵥ H) else 1 / 2 * μ⁻¹ * ((μ • H) ⬝ᵥ (μ • H))).Part 𝒲) :
    T.κ = μ := by
  apply torsional_maxwell μ T.κ hμ
  intro H
  have := one_factor ((hread H).single h𝒲) true false
  simpa using this

end QEG.PaperIII
