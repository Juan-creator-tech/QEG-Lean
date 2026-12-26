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

/-- **Exact two-endpoint form** (Theorem 7.12): an endpoint form symmetric under the exchange of the
two endpoints and vanishing on constants is `K_∂ = κ (I − T)`. -/
theorem endpoint_form_neutral (K : Matrix Bool Bool ℝ) (hex : ∀ x y, K (!x) (!y) = K x y)
    (hconst : ∀ x, K x true + K x false = 0) (f : Bool → ℝ) (x : Bool) :
    K.mulVec f x = K true true * (f x - f (!x)) := by
  have hff : K false false = K true true := by simpa using hex true true
  have htf : K true false = -K true true := by linarith [hconst true]
  have hft : K false true = -K true true := by linarith [hconst false, hff]
  cases x <;> simp [Matrix.mulVec, dotProduct, hff, htf, hft] <;> ring

end QEG.PaperIII
