module

public import QEG.Unification.Chain.PhaseHistory
public import QEG.PaperIII.ClosureAssembly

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
  rw [quarter_response h𝒲 L]
  exact (torsional_normalization k hk 1).1

end QEG.PaperIII
