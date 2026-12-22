module

public import QEG.PaperI.CensusSpaces
public import QEG.Unification.JointRadiative

/-!
# Supplement S17: the pole block of the census is the physical TT quotient

At a null momentum the kernel of the Fierz–Pauli operator modulo the relabellings is the transverse
traceless plane (`ttEquiv₂`); hence the pole block `H_TT` of the census has dimension two, and its
complement in `Sym²(ℝ^{1,3})` has dimension eight.
-/

@[expose] public section

namespace QEG.PaperI.Census

open Module

/-- **Corollary «Three-dimensional carrier census», with the pole block identified.** The physical
radiative quotient `ker 𝕂_FP / im 𝒟_k` at a null momentum (`κ ≠ 0`) has dimension `2`, equal to
`dim Sym²₀` of the transverse plane, and its complement in `Sym²(ℝ^{1,3})` has dimension `8`. -/
theorem census_pole_block {κ : ℝ} (hκ : κ ≠ 0) :
    finrank ℝ (QEG.Unification.Joint.KerFP (n := 2) κ ⧸ QEG.Unification.Joint.GaugeFP (n := 2) κ) = 2 ∧
      finrank ℝ (symM0 2) = 2 ∧
      finrank ℝ (symM 4) - finrank ℝ (QEG.Unification.Joint.KerFP (n := 2) κ ⧸
        QEG.Unification.Joint.GaugeFP (n := 2) κ) = 8 := by
  have h1 : finrank ℝ (QEG.Unification.Joint.KerFP (n := 2) κ ⧸
      QEG.Unification.Joint.GaugeFP (n := 2) κ) = 2 := by
    rw [(QEG.Unification.Joint.ttEquiv₂ hκ).finrank_eq]
    exact QEG.Unification.finrank_sym0
  obtain ⟨h2, h3⟩ := census_TT
  refine ⟨h1, h2, ?_⟩
  rw [h1, ← h2]; exact h3

end QEG.PaperI.Census
