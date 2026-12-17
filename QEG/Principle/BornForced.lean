module

public import QEG.Principle.SingleSubstrate
public import QEG.PaperIII.BornIsotropy

/-!
# Paper III, Thm. 5.5 as a forced identification

The preparation stage of a resolved sector records the prepared ray `ψ` and nothing else (clause
(a)), so its automorphisms are the unitaries fixing `ψ`, and an outcome weight is physical at that
stage when every such unitary leaves it unchanged (clause (b)). Among the weights on the
projectors that are nonnegative, additive on orthogonal projectors, normalized, and certain on the
prepared ray, exactly one is physical: the Born weight `P ↦ ⟨ψ, Pψ⟩`.

* `conjAction`, `projAction`: unitaries act on operators and on projectors by conjugation.
* `born_physical`, `born_compat`: the Born weight is physical and compatible.
* `born_forced`: it is the only physical compatible weight (`Forced`), so it is generated from
  the prepared ray by a label-free rule (`born_generated`).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings QEG.PaperIII ContinuousLinearMap InnerProductSpace Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Unitaries act on vectors. -/
instance unitaryAction : MulAction (E ≃ₗᵢ[ℂ] E) E where
  smul U x := U x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Unitaries act on operators by conjugation. -/
noncomputable instance conjAction : MulAction (E ≃ₗᵢ[ℂ] E) (E →L[ℂ] E) where
  smul U A := conjU U A
  one_smul A := by ext x; rfl
  mul_smul U V A := by ext x; rfl

theorem conj_isStarProjection (U : E ≃ₗᵢ[ℂ] E) {P : E →L[ℂ] E} (hP : IsStarProjection P) :
    IsStarProjection (conjU U P) := by
  refine ⟨?_, ?_⟩
  · change conjU U P * conjU U P = conjU U P
    rw [← (conj_hom U P P).2.1, hP.isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff_isSymmetric]
    exact conj_selfAdjoint U P (isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint)

/-- The orthogonal projectors of `E`. -/
abbrev Proj (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :=
  {P : E →L[ℂ] E // IsStarProjection P}

/-- Unitaries act on projectors by conjugation. -/
noncomputable instance projAction : MulAction (E ≃ₗᵢ[ℂ] E) (Proj E) where
  smul U P := ⟨conjU U P.val, conj_isStarProjection U P.property⟩
  one_smul P := Subtype.ext (one_smul (E ≃ₗᵢ[ℂ] E) (P.val : E →L[ℂ] E))
  mul_smul U V P := Subtype.ext (mul_smul U V (P.val : E →L[ℂ] E))

/-- Outcome weights on the projectors, acted on by precomposition. -/
noncomputable instance weightAction : MulAction (E ≃ₗᵢ[ℂ] E) (Proj E → ℝ) := arrowAction

/-- The compatibility conditions on an outcome weight: nonnegative, additive on orthogonal
projectors, normalized, certain on the prepared ray. -/
def BornCompat (ψ : E) (hψ : ‖ψ‖ = 1) (p : Proj E → ℝ) : Prop :=
  (∀ P, 0 ≤ p P) ∧
    (∀ (P Q : Proj E) (h : P.val * Q.val = 0),
      p ⟨P.val + Q.val, P.property.add Q.property h⟩ = p P + p Q) ∧
    p ⟨1, IsStarProjection.one _⟩ = 1 ∧
    p ⟨rankOne ℂ ψ ψ, isStarProjection_rankOne_self hψ⟩ = 1

/-- The Born weight of the prepared ray. -/
noncomputable def bornWeight (ψ : E) : Proj E → ℝ := fun P => (inner ℂ ψ (P.val ψ)).re

theorem weight_smul_apply (U : E ≃ₗᵢ[ℂ] E) (p : Proj E → ℝ) (P : Proj E) :
    (U • p) P = p (U⁻¹ • P) := rfl

theorem born_physical (ψ : E) (hψ : ‖ψ‖ = 1) :
    Physical (stageOf (E ≃ₗᵢ[ℂ] E) ψ) (bornWeight ψ) := by
  intro U hU
  have hU' : U ψ = ψ := hU
  have hinv : U⁻¹ ψ = ψ := by
    calc U⁻¹ ψ = U⁻¹ (U ψ) := by rw [hU']
      _ = ψ := by change (U⁻¹ * U) ψ = ψ; rw [inv_mul_cancel]; rfl
  funext P
  rw [weight_smul_apply]
  exact (born_existence ψ hψ).2.2.2.2 U⁻¹ hinv P.val

theorem born_compat (ψ : E) (hψ : ‖ψ‖ = 1) : BornCompat ψ hψ (bornWeight ψ) := by
  obtain ⟨hnn, hadd, h1, hψ1, -⟩ := born_existence ψ hψ
  exact ⟨fun P => hnn P.val P.property, fun P Q _ => hadd P.val Q.val, h1, hψ1⟩

/-- **Thm. 5.5 as a forced identification.** On a resolved sector of dimension at least three,
the Born weight is the only outcome weight that is physical at the preparation stage and
compatible: nonnegative, orthogonally additive, normalized and certain on the prepared ray. -/
theorem born_forced (ψ : E) (hψ : ‖ψ‖ = 1) (hdim : 3 ≤ finrank ℂ E) :
    Forced (stageOf (E ≃ₗᵢ[ℂ] E) ψ) (BornCompat ψ hψ) (bornWeight ψ) := by
  classical
  refine ⟨born_physical ψ hψ, born_compat ψ hψ, fun p hp hc => ?_⟩
  obtain ⟨hnn, hadd, h1, hψ1⟩ := hc
  -- extend the weight by zero off the projectors
  let q : (E →L[ℂ] E) → ℝ := fun A => if h : IsStarProjection A then p ⟨A, h⟩ else 0
  have hq : ∀ P : Proj E, q P.val = p P := fun P => by simp [q, P.property]
  have key := born_from_isotropy q ψ hψ hdim
    (fun P hP => by simp only [q, hP, ↓reduceDIte]; exact hnn _)
    (fun P Q hP hQ hPQ => by
      simp only [q, hP, hQ, hP.add hQ hPQ, ↓reduceDIte]
      exact hadd ⟨P, hP⟩ ⟨Q, hQ⟩ hPQ)
    (by simp only [q, IsStarProjection.one, ↓reduceDIte]; exact h1)
    (by simp only [q, isStarProjection_rankOne_self hψ, ↓reduceDIte]; exact hψ1)
    (fun U hU A => by
      by_cases hA : IsStarProjection A
      · have hUA := conj_isStarProjection U hA
        simp only [q, hA, hUA, ↓reduceDIte]
        have hUinv : U⁻¹ ∈ (stageOf (E ≃ₗᵢ[ℂ] E) ψ).Aut := by
          change U⁻¹ • ψ = ψ
          rw [inv_smul_eq_iff]; exact hU.symm
        have := congrFun (hp U⁻¹ hUinv) ⟨A, hA⟩
        rw [weight_smul_apply, inv_inv] at this
        exact this
      · have hUA : ¬ IsStarProjection (conjU U A) := by
          intro h
          apply hA
          have := conj_isStarProjection U⁻¹ h
          have e : conjU U⁻¹ (conjU U A) = A := by
            change (U⁻¹ * U) • A = A
            rw [inv_mul_cancel, one_smul]
          rwa [e] at this
        simp only [q, hA, hUA, ↓reduceDIte])
  funext P
  rw [← hq P, key P.val P.property]
  rfl

/-- The Born weight is generated from the prepared ray by a label-free rule. -/
theorem born_generated (ψ : E) (hψ : ‖ψ‖ = 1)
    (hdim : 3 ≤ finrank ℂ E) : Generated (E ≃ₗᵢ[ℂ] E) ψ (bornWeight ψ) :=
  (born_forced ψ hψ hdim).generated

end QEG.Principle
