module

public import QEG.Unification.Chain.PhaseOrigin
public import QEG.PaperI.OnePostulate

@[expose] public section

/-!
# Paper III, §7: homogeneity of the primitive extension from the postulate

`homogeneous_chain` (Theorem 7.16): a coefficient of the primitive extension read at the positions
of space is read in a world whose presentations are positions differing by a translation (no origin
of position is recorded at the primitive grade, `originWorld`); the postulate makes it one number.
-/

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI

/-- **Homogeneity of the primitive coefficient** (Theorem 7.16). -/
theorem homogeneous_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {V : Type} [AddCommGroup V]
    (c : V → ℝ) (hread : (originWorld 𝒲.B V fun (_ : Unit) (x : V) => c x).Part 𝒲) (x : V) :
    c x = c 0 :=
  origin_unread (hread.single h𝒲) () x 0

end QEG.PaperIII
