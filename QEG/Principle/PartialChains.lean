module

public import QEG.Principle.CouplingChains
public import QEG.Principle.LaterChains
public import QEG.PaperIV.Partials1
public import QEG.PaperIV.HypothesisClosure

/-!
# Partial chains: completed statements of Papers IV and V anchored at the one substrate

Chain theorems for the statements completed in `QEG.PaperIV.Partials1` and the later batches whose
link to the principle goes through a forced identification at the stages of `qegSubstrate`.
-/

@[expose] public section

open QEG.Readings Matrix

namespace QEG.Principle

section PartialChains

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
  {k : ℝ} {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E}
  {Γ : Type} {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
  [CompleteSpace Hp]

/-- **Hypercharges from the one substrate** (Paper IV, Thm. `thm:hypercharges`): the closure of the
charged-lepton descendant is a nonzero physical idempotent at the rotation stage of the one
substrate, hence the isotropic `1` (`qeg_invariant_projector`); `Y_ν` is the weight of the phase
action on that closure datum, which every axial rotation fixes, so `Y_ν = 0`
(`weight_zero_of_trivial`) and the hypercharges take their Standard Model values. -/
theorem qeg_neutral_hypercharge (n : ℕ) (T : Tens3)
    (hT : Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n)) T)
    (hP : T.A * T.A = T.A) (hne : T.A ≠ 0) (YQ Yu Yd YL Ye Yν : ℝ)
    (hu : Yu = YQ + 1 / 2) (hd : Yd = YQ - 1 / 2) (he : Ye = YL - 1 / 2) (hν : Yν = YL + 1 / 2)
    (hC : 3 * YQ + YL = 0)
    (hweight : ∀ θ : ℝ, (QEG.PaperIV.rotZ θ).map ((↑) : ℝ → ℂ) * T.A.map ((↑) : ℝ → ℂ) *
      ((QEG.PaperIV.rotZ θ).map ((↑) : ℝ → ℂ)).transpose =
        Complex.exp (Complex.I * Yν * θ) • T.A.map ((↑) : ℝ → ℂ)) :
    T.A = 1 ∧ Yν = 0 ∧ YQ = 1 / 6 ∧ Yu = 2 / 3 ∧ Yd = -1 / 3 ∧ YL = -1 / 2 ∧ Ye = -1 := by
  have h1 : T.A = 1 := (qeg_invariant_projector n T hT hP).resolve_left hne
  have hm : T.A.map ((↑) : ℝ → ℂ) = 1 := by
    rw [h1]; exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  rw [hm] at hweight
  exact ⟨h1, QEG.PaperIV.Hypotheses.neutral_descendant_hypercharge_derived YQ Yu Yd YL Ye Yν hu hd
    he hν hC hweight⟩

end PartialChains

end QEG.Principle
