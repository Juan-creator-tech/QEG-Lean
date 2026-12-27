module

public import QEG.PaperIV.LogStrain
public import QEG.Unification.Chain.PhaseFast

/-!
# Paper IV, Section 3: the finite-strain record is the record of the chain

`Qsrc_eq_recordQ`: on symmetric strains the record `Q_src = I₁² + I₂` of Paper IV is the generated
trace–shear record `recordQ 1` of the chain (Paper III Thm 7.5, `recordQ_eq`); with
`E = τb_Θ + S` it is `3τ² + |S|²` (the computation of `cell_record`, repeated here so that only `PhaseFast` is imported).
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
  rw [Qsrc_eq_recordQ _ (by rw [transpose_add, transpose_smul, hSt]; simp [traceB])]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  have htr : trace (τ • traceB + Sh) = √3 * τ := by
    rw [trace_add, trace_smul, hS, traceB, trace_smul, trace_one, Fintype.card_fin]
    simp only [smul_eq_mul]; field_simp; push_cast; rw [h3]; ring
  have htf : traceFree (τ • traceB + Sh) = Sh := by
    unfold traceFree; rw [htr, traceB, smul_smul]
    have : τ * (1 / √3) = √3 * τ / 3 := by field_simp; rw [h3]
    rw [this]; abel
  rw [recordQ_eq, htr, htf, mul_pow, h3]

end QEG.PaperIV
