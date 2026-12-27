module

public import QEG.Unification.Chain.StaticConstants
public import QEG.Principle.AlphaChains

/-!
# Bridge: the returned value of the phase line equals the number of the old layer

`returned_eq` compares `PhaseCarrier.returned` with `QEG.Principle.alphaQEG` (Papers III–V of the old
layer). It is a comparison, kept apart so that `StaticConstants` does not import the old layer; no row
of the audits rests on it.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI QEG.PaperII

/-- the return of the phase line is the number `QEG.Principle.alphaQEG` of Papers III–V -/
theorem returned_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) : P.returned = QEG.Principle.alphaQEG := by
  have h1 := P.phase_return h𝒲
  have hz : P.z = QEG.Principle.alphaPrim := (P.z_eq h𝒲).trans QEG.Principle.alphaPrim_eq.symm
  have h2 : 1 / P.returned = QEG.PaperIV.alphaInvRet := by
    rw [h1, hz]
    unfold QEG.PaperIV.alphaInvRet
    simp only [QEG.Principle.cayley_moment_eq, QEG.Gravity.Alpha.history_load]
    rfl
  rw [QEG.Principle.alphaQEG, ← h2, one_div_one_div]

end QEG.Unification.Chain
