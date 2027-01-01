module

public import Mathlib

/-!
# Structural entanglement is compatible with exact no-signalling (Paper V, Supplement, Prop. S2.1)

A local operation in `X` whose Heisenberg map `Φ*_X` acts trivially on `𝔄(Y)` leaves every state's expectation of
every observable in `Y` unchanged, whatever correlations the state carries (`no_signalling`).  The statement uses
only the support property, so it holds for every state, entangled or not; unitality and complete positivity
of `Φ*_X` are not needed for it.  Neutral restatement of `PaperV.PrincipalHamiltonian.no_signalling`, whose
module reaches the old layer through `PaperIV.LiteralCarrier`.
-/

@[expose] public section

namespace QEG.PaperVN.NoSignalling

/-- **No-signalling**: `(ω ∘ Φ*_X)(B) = ω(B)` for every `B ∈ 𝔄(Y)`. -/
theorem no_signalling {𝔄 : Type*} (ω : 𝔄 → ℂ) (Φ : 𝔄 → 𝔄) (inY : 𝔄 → Prop)
    (hloc : ∀ B, inY B → Φ B = B) (B : 𝔄) (hB : inY B) : (ω ∘ Φ) B = ω B := by
  simp [Function.comp, hloc B hB]

end QEG.PaperVN.NoSignalling
