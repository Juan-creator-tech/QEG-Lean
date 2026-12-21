import QEG.PaperI.PrimitiveBlock
open Matrix QEG.PaperI Polynomial QEG.PaperI.Symbol QEG.PaperI.Hann QEG.PaperI.Density QEG.FPGeneral
local notation "W" n => EuclideanSpace ℝ (QEG.TT.Idx n)

/-- Lemma «Unique invariant two-derivative form», as a standalone composition. -/
theorem density_FP {n : ℕ} (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (cd : QEG.TT.Idx n → QEG.TT.Idx n → Fin (Fintype.card (QEG.TT.Idx n × QEG.TT.Idx n)) →
      Fin (Fintype.card (QEG.TT.Idx n × QEG.TT.Idx n)) → ℝ)
    (hsym : ∀ k, (Kd cd k)ᵀ = Kd cd k)
    (hann : ∀ h ∈ Test (W n) (Fintype.card (QEG.TT.Idx n × QEG.TT.Idx n)),
      ∀ ζ ∈ Test (W n) (Fintype.card (QEG.TT.Idx n)), densityForm cd h (relabOp ζ) = 0)
    (hinv : ∀ B : Matrix (QEG.TT.Idx n) (QEG.TT.Idx n) ℝ, Bᵀ * Gm n * B = Gm n →
      ∀ h ∈ Test (W n) (Fintype.card (QEG.TT.Idx n × QEG.TT.Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (QEG.TT.Idx n × QEG.TT.Idx n)),
      densityForm cd (pull (Pt B) B h) (pull (Pt B) B g) = densityForm cd h g) :
    ∃ u : ℝ, ∀ k (H : Matrix (QEG.TT.Idx n) (QEG.TT.Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := Gm n) ![-1, 2, -2, 1] k H := by
  have hK : HasSymbol (densityForm cd) (Kc (Kd cd)) := by rw [Kc_Kd]; exact density_hasSymbol cd
  have hKc : Continuous (Kc (Kd cd)) := by rw [Kc_Kd]; exact densitySym_continuous cd
  have hKb : PolyBounded (Kc (Kd cd)) := by rw [Kc_Kd]; exact densitySym_polyBounded cd
  exact tensor_pole_natural hFFT hU FlatRealization.Gm_det_ne (c6 cd) (Kd cd) (symbolQ_c6 cd) hsym
    (densityForm cd) hK hKc hKb hann hinv
