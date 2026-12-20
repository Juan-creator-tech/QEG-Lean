module

public import QEG.Principle.CouplingChains
public import QEG.Principle.LaterChains
public import QEG.PaperIV.Partials1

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
substrate, hence the isotropic `1` (`qeg_invariant_projector`); it is fixed by every axial
rotation, so its axial character is trivial, `Y_ν = 0`, and the hypercharges take their Standard
Model values. -/
theorem qeg_neutral_hypercharge (n : ℕ) (T : Tens3)
    (hT : Physical (stageMap (sRet ι W k ρ ψ rev Hp 3).proj
      ((qegSubstrate ι W k ρ ψ rev Hp).stage n)) T)
    (hP : T.A * T.A = T.A) (hne : T.A ≠ 0) (YQ Yu Yd YL Ye Yν c w : ℝ)
    (hu : Yu = YQ + 1 / 2) (hd : Yd = YQ - 1 / 2) (he : Ye = YL - 1 / 2) (hν : Yν = YL + 1 / 2)
    (hC : 3 * YQ + YL = 0)
    (hw : (∀ φ : ℝ, QEG.PaperIV.rotZ φ * T.A * (QEG.PaperIV.rotZ φ)ᵀ = T.A) → w = 0)
    (hYw : Yν = c * w) :
    T.A = 1 ∧ Yν = 0 ∧ YQ = 1 / 6 ∧ Yu = 2 / 3 ∧ Yd = -1 / 3 ∧ YL = -1 / 2 ∧ Ye = -1 := by
  have h1 : T.A = 1 := (qeg_invariant_projector n T hT hP).resolve_left hne
  rw [h1] at hw
  exact ⟨h1, QEG.PaperIV.Partials.neutral_descendant_hypercharge YQ Yu Yd YL Ye Yν c w hu hd he hν
    hC hw hYw⟩

end PartialChains

end QEG.Principle
