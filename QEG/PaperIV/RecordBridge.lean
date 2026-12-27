module

public import QEG.PaperIV.LogStrain
public import QEG.Unification.Chain.QGStorage

/-!
# Paper IV, Section 3: the finite-strain record is the record of the chain

`Qsrc_eq_recordQ`: on symmetric strains the record `Q_src = I₁² + I₂` of Paper IV is the generated
trace–shear record `recordQ 1` of the chain (Paper III Thm 7.5, `recordQ_eq`); with
`E = τb_Θ + S` it is `3τ² + |S|²` (`cell_record`).
-/

@[expose] public section

namespace QEG.PaperIV

open Matrix QEG.Unification QEG.Unification.Chain

theorem Qsrc_eq_recordQ (E : Matrix (Fin 3) (Fin 3) ℝ) (hE : Eᵀ = E) :
    LogStrain.Qsrc E = recordQ 1 E := by
  rw [recordQ_eq]
  unfold LogStrain.Qsrc
  have ht : (traceFree E)ᵀ = traceFree E := by
    simp [QEG.Unification.traceFree, transpose_sub, transpose_smul, transpose_one, hE]
  rw [ht]
  rfl

/-- With `E = τb_Θ + S`, `tr S = 0`: `Q_src(E) = 3τ² + |S|²`. -/
theorem Qsrc_trace_shear (τ : ℝ) (Sh : Matrix (Fin 3) (Fin 3) ℝ) (hS : trace Sh = 0)
    (hSt : Shᵀ = Sh) :
    LogStrain.Qsrc (τ • traceB + Sh) = 3 * τ ^ 2 + trace (Sh * Shᵀ) := by
  rw [Qsrc_eq_recordQ _ (by rw [transpose_add, transpose_smul, hSt]; simp [traceB]), cell_record τ Sh hS]

end QEG.PaperIV
