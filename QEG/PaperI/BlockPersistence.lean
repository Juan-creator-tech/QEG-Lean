module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.Persistence

/-!
# Paper I, Thm. «Persistence is recurrence of the return», on the blocks of the realization

* `HistoryRealization.block_persistent`: at every nonzero transverse covector `ξ` of the
  realization, the block equation `a ü − c(ξ) u = 0` (`a = G⁻¹(ds, ds)`, `c(ξ) = G⁻¹(ξ, ξ)`, the
  history equation of the mode block, `ModeData.history`) has `ω₀² = −c(ξ)/a > 0` (master theorem 5,
  `lorentzian`), so its stiffness `ω₀²·1` is positive and diagonal, and every history of the block
  is bounded and returns arbitrarily close to its initial state at arbitrarily late (and early)
  times (`persistent_bounded`, `persistent_recurrent`).
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral
open Block Density Hist

variable {n : ℕ}

namespace HistoryRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : HistoryRealization hODE M n)

/-- **Persistence on the blocks of the realization.** -/
theorem block_persistent (hSF : Cited.SchurFrobenius) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (ξ : Idx n → ℝ)
    (hξ : R.toPrimitiveRealization.Gb R.ds ξ = 0) (hξ0 : ξ ≠ 0) :
    let a := R.toPrimitiveRealization.Gb R.ds R.ds
    let c := R.toPrimitiveRealization.Gb ξ ξ
    0 < -c / a ∧ ∀ u u' : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, HasDerivAt u' ((c / a) • u t) t) →
      (∃ b, ∀ t, ‖u t‖ ≤ b) ∧
        ∀ V ∈ nhds (u 0, u' 0), ∀ T : ℝ, (∃ t ≥ T, (u t, u' t) ∈ V) ∧
          ∃ t ≤ -T, (u t, u' t) ∈ V := by
  intro a c
  obtain ⟨hneg, -, -⟩ := R.lorentzian hSF hFFT hU
  have h1 := hneg ξ hξ hξ0
  have hpos : 0 < -c / a := by rw [neg_div]; linarith
  refine ⟨hpos, fun u u' hu hu' => ?_⟩
  set W : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun _ => -c / a
  have hW : W = (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ * diagonal (fun _ => -c / a) * 1 := by simp [W]
  have hd : ∀ i : Fin 2, 0 < (fun _ => -c / a) i := fun _ => hpos
  have hP : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by simp
  have hu'' : ∀ t, HasDerivAt u' (-(W *ᵥ u t)) t := fun t => by
    have e : -(W *ᵥ u t) = (c / a) • u t := by
      funext i; simp [W, mulVec_diagonal, neg_div]
    rw [e]; exact hu' t
  exact ⟨persistent_bounded hP hd hW hu hu'', fun V hV T => persistent_recurrent hP hd hW hu hu'' hV T⟩

end HistoryRealization

end QEG.PaperI
