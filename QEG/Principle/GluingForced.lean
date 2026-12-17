module

public import QEG.Principle.SingleSubstrate
public import QEG.PaperIII.PartialCompletions

/-!
# Paper III, Lemma 6.4 as a forced identification

The phase cell `W = ℂ²` records its complex structure `J` and nothing else; every unitary fixes
`J` (`stage_phase_top`), so every unitary is an automorphism of the recorded data. A gluing rule
reads an operator off an operator; it is physical when no unitary relabelling changes its output
(clause (b)), and it is compatible when it is real-linear and returns unchanged the operators
already fixed by every unitary. Exactly one gluing rule is physical and compatible: the map
`Γ(A) = (tr A/4) I - (tr JA/4) J` of `GluingMap`, which is therefore the Haar conditional
expectation.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings QEG.PaperIII.Phase
open Matrix (unitaryGroup)

/-- The unitary group of the phase cell. -/
abbrev U2 := ↥(unitaryGroup (Fin 2) ℂ)

/-- Unitaries act on real-linear operators of the cell by conjugation. -/
noncomputable instance cellSMul : SMul U2 (W →ₗ[ℝ] W) := ⟨fun U A => conjU U.val A⟩

theorem cellConj_apply (U : U2) (A : W →ₗ[ℝ] W) : U • A = conjU U.val A := rfl

noncomputable instance cellConj : MulAction U2 (W →ₗ[ℝ] W) where
  one_smul A := by
    refine LinearMap.ext fun v => ?_
    rw [cellConj_apply]
    simp [conjU]
  mul_smul U V A := by
    refine LinearMap.ext fun v => ?_
    rw [cellConj_apply, cellConj_apply, cellConj_apply]
    simp [conjU, star_mul]

/-- A gluing rule reads an operator of the cell off an operator of the cell. -/
@[ext]
structure GluingRule where
  /-- The rule. -/
  toFun : (W →ₗ[ℝ] W) → (W →ₗ[ℝ] W)

/-- Gluing rules are acted on by precomposition. -/
noncomputable instance gluingRuleAction : MulAction U2 GluingRule where
  smul U Φ := ⟨fun A => Φ.toFun (U⁻¹ • A)⟩
  one_smul Φ := GluingRule.ext (funext fun A => by
    change Φ.toFun ((1 : U2)⁻¹ • A) = Φ.toFun A
    rw [inv_one, one_smul])
  mul_smul U V Φ := GluingRule.ext (funext fun A => by
    change Φ.toFun ((U * V)⁻¹ • A) = Φ.toFun (V⁻¹ • U⁻¹ • A)
    rw [mul_inv_rev, mul_smul])

theorem gluingRule_smul_apply (U : U2) (Φ : GluingRule) (A : W →ₗ[ℝ] W) :
    (U • Φ).toFun A = Φ.toFun (U⁻¹ • A) := rfl

/-- Every unitary fixes the recorded complex structure: the stage of the phase cell has every
unitary as automorphism. -/
theorem stage_phase_top : (stageOf U2 QEG.PaperIII.Phase.J).Aut = ⊤ := by
  ext U
  simp only [Subgroup.mem_top, iff_true]
  exact conjU_J U.val U.property

/-- Compatibility of a gluing rule: real-linear, and the identity on the unitary commutant. -/
def GluingCompat (Φ : GluingRule) : Prop :=
  IsLinearMap ℝ Φ.toFun ∧ ∀ X, (∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) → Φ.toFun X = X

/-- **Lemma 6.4 as a forced identification.** The gluing map `Γ` is the only gluing rule that is
physical at the stage of the phase cell and compatible. -/
theorem gluing_forced : Forced (stageOf U2 QEG.PaperIII.Phase.J) GluingCompat ⟨⇑gluingMap⟩ := by
  refine ⟨fun U _ => ?_, ⟨⟨gluingMap.map_add, gluingMap.map_smul⟩, gluingMap_fix⟩,
    fun Φ hΦ hc => ?_⟩
  · refine GluingRule.ext (funext fun A => ?_)
    change gluingMap (U⁻¹ • A) = gluingMap A
    rw [cellConj_apply]
    exact gluingMap_invariant _ (U⁻¹).property A
  · obtain ⟨hlin, hfix⟩ := hc
    have hinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, ∀ A, Φ.toFun (conjU U A) = Φ.toFun A := by
      intro U hU A
      have hmem : (⟨U, hU⟩ : U2)⁻¹ ∈ (stageOf U2 QEG.PaperIII.Phase.J).Aut := by
        rw [stage_phase_top]; trivial
      have := congrArg (fun Ψ : GluingRule => Ψ.toFun A) (hΦ _ hmem)
      simp only [gluingRule_smul_apply, inv_inv, cellConj_apply] at this
      exact this
    have h := gluing_unique (IsLinearMap.mk' Φ.toFun hlin) hinv hfix
    refine GluingRule.ext (funext fun A => ?_)
    exact congrArg (fun L : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W) => L A) h

end QEG.Principle
