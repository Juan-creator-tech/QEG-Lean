module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.NewtonHooke

@[expose] public section

/-!
# Paper I, Theorem «Carrier Newton–Hooke normal form and action-orientation quotient», on the
realization

On a mode block `ξ ⊥ ds` of the history realization, the normal form has `M = m 1`, `K = k 1` with
`m = q_G(ds)`, `k = −q_G(ξ)` and `k/m = ω² > 0` (`newton_hooke_mode`). The history-reversal sign
exchanges `(M, K, J) ↦ (−M, −K, −J)` and leaves the equations, the compliance and the action ratio
unchanged (`action_sign_involution`). In the orientation `s = sign m` both `sM` and `sK` are
positive, so the compliance `(sK)⁻¹` is symmetric and positive (`compliance_positive`).
-/

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

namespace HistoryRealization

variable (R : HistoryRealization hODE M n)

/-- **The oriented Newton–Hooke block of a mode, with positive compliance.** -/
theorem newton_hooke_oriented (hSF : Cited.SchurFrobenius) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (ξ : Idx n → ℝ)
    (hξ : R.toPrimitiveRealization.Gb R.ds ξ = 0) (hc : R.toPrimitiveRealization.Gb ξ ξ ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      0 < s * R.toPrimitiveRealization.Gb R.ds R.ds ∧
      0 < s * -R.toPrimitiveRealization.Gb ξ ξ ∧
      ∀ J₁ J₂ : Fin 2 → ℝ,
        J₁ ⬝ᵥ (((s * -R.toPrimitiveRealization.Gb ξ ξ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ J₂) =
          J₂ ⬝ᵥ (((s * -R.toPrimitiveRealization.Gb ξ ξ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ J₁) ∧
        0 ≤ J₁ ⬝ᵥ (((s * -R.toPrimitiveRealization.Gb ξ ξ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ *ᵥ J₁) := by
  obtain ⟨-, hkm⟩ := R.newton_hooke_mode hSF hFFT hU ξ hξ hc
  set m := R.toPrimitiveRealization.Gb R.ds R.ds
  set k := -R.toPrimitiveRealization.Gb ξ ξ
  have hm : m ≠ 0 := R.ds_nc
  obtain ⟨s, hs, hsm⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * m := by
    rcases lt_or_gt_of_ne hm with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hsk : 0 < s * k := by
    have : s * k = (k / m) * (s * m) := by field_simp
    rw [this]; exact mul_pos hkm hsm
  refine ⟨s, hs, hsm, hsk, fun J₁ J₂ => ?_⟩
  have hpd : ((s * k) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := Matrix.PosDef.one.smul hsk
  exact compliance_positive _ hpd J₁ J₂

end HistoryRealization

end QEG.PaperI
