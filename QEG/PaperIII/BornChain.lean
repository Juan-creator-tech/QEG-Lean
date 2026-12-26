module

public import QEG.PaperIII.BornIsotropy
public import QEG.PaperII.SameDatum

@[expose] public section

/-!
# Paper III, Theorem 5.5 from the postulate of the chain

`PreparedRecord`: a scalar weight on the resolved projectors of a prepared ray `ψ` (positive,
finitely additive, normalized, certain on the ray: the definition of an outcome weight of a
preparation, Lemma 5.4), and the reading that the presentations related by a unitary fixing the
prepared ray carry one description of the record: `U` acts as a relabelling of the record frame
that fixes the prepared datum (Proposition 5.2, transitive stabilizer: `Ad_U` preserves every resolved
datum, and no record distinguishes `P` from `UPU*` on the prepared ray; selector clause). The postulate of the chain
(`World.SingleSubstrate`, through `pair_eq`) gives the stabilizer naturality, and
`born_from_isotropy` the Born rule (`born_chain`).
-/

namespace QEG.PaperIII

open QEG.PaperII.SameDatum QEG.PaperI ContinuousLinearMap InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- a prepared record on the world `𝒲` -/
structure PreparedRecord (𝒲 : World) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] where
  p : (E →L[ℂ] E) → ℝ
  ψ : E
  hψ : ‖ψ‖ = 1
  nonneg : ∀ P, IsStarProjection P → 0 ≤ p P
  add : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q
  norm : p 1 = 1
  certain : p (rankOne ℂ ψ ψ) = 1
  unmarked : ∀ U : E ≃ₗᵢ[ℂ] E, U ψ = ψ → ∀ P,
    (pairWorld 𝒲.B fun b => if b then p P else p (conjU U P)).Part 𝒲

/-- **Stabilizer naturality from the postulate.** -/
theorem PreparedRecord.stabilizer_natural {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate)
    (R : PreparedRecord 𝒲 E) (U : E ≃ₗᵢ[ℂ] E) (hU : U R.ψ = R.ψ) (P : E →L[ℂ] E) :
    R.p (conjU U P) = R.p P := by
  have h := pair_eq ((R.unmarked U hU P).single h𝒲)
  simpa using h.symm

/-- **The Born rule from the postulate of the chain** (Theorem 5.5). -/
theorem born_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (R : PreparedRecord 𝒲 E)
    (hdim : 3 ≤ Module.finrank ℂ E) (P : E →L[ℂ] E) (hP : IsStarProjection P) :
    R.p P = (inner ℂ R.ψ (P R.ψ)).re :=
  born_from_isotropy R.p R.ψ R.hψ hdim R.nonneg R.add R.norm R.certain
    (fun U hU Q => R.stabilizer_natural h𝒲 U hU Q) P hP

end QEG.PaperIII
