module

public import QEG.Unification.CommonModulus
public import QEG.Generation

/-!
# The bare return reads the same datum (Paper I, static clause), and one modulus

The hypothesis `hret` of `common_modulus_from_return` (`𝕂 = κ 𝕂̂`) is derived from the selector
clause of the principle. A bare preparation followed by a bare reading generates no mark: no
physical observable of the stage distinguishes the returned reading `DΦ v` from the recorded datum
`v`. A recorded datum is physical, so the indicator of `v` is a physical observable, and the two
readings are equal: `DΦ = I`. For the bare source `J = -κ g v` answered by `Φ v = -h⁻¹ J` this is
`h⁻¹(κ g v) = v`, i.e. `h = κ g`.
-/

@[expose] public section

namespace QEG.Unification

open QEG

variable {G : Type*} [Group G]

/-- **Two readings that no physical observable distinguishes are equal** when one of them is a
recorded (physical) datum. -/
theorem same_reading {X : Type*} [MulAction G X] (S : Stage G) {v w : X} (hv : Physical S v)
    (hobs : ∀ o : X → Prop, InvariantFun S o → (o w ↔ o v)) : w = v := by
  have hinv : InvariantFun S (fun x => x = v) := by
    intro g hg a
    apply propext
    constructor
    · intro h
      have := congrArg (fun x => g⁻¹ • x) h
      simp only [inv_smul_smul] at this
      rw [this, hv g⁻¹ (S.Aut.inv_mem hg)]
    · intro h; rw [h, hv g hg]
  exact (hobs _ hinv).2 rfl

/-- **The bare return reads the same datum** (Paper I, static clause): `DΦ = I` on the recorded
data. -/
theorem bare_return_identity {X : Type*} [MulAction G X] (S : Stage G) (DΦ : X → X)
    (hrec : ∀ v : X, Physical S v)
    (hbare : ∀ v, ∀ o : X → Prop, InvariantFun S o → (o (DΦ v) ↔ o v)) : ∀ v, DΦ v = v :=
  fun v => same_reading S (hrec v) (hbare v)

/-- **One modulus for the tensor and phase blocks from the principle** (Theorem 5.1): the bare
return of the response `Φ v = h⁻¹(κ g v)` to the bare source reads the same datum, so `h = κ g`,
and the restrictions of the carrier form to the tensor and phase blocks carry the same `κ`. -/
theorem common_modulus_bare {V : Type*} [AddCommGroup V] [Module ℝ V] [MulAction G V]
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module ℝ W₁] [AddCommGroup W₂] [Module ℝ W₂]
    (S : Stage G) (h g : V ≃ₗ[ℝ] V) (κ : ℝ) (hrec : ∀ v : V, Physical S v)
    (hbare : ∀ v, ∀ o : V → Prop, InvariantFun S o → (o (h.symm (κ • g v)) ↔ o v))
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ιT : W₁ →ₗ[ℝ] V) (ιP : W₂ →ₗ[ℝ] V) :
    (P.comp h.toLinearMap).compl₁₂ ιT ιT = κ • (P.comp g.toLinearMap).compl₁₂ ιT ιT ∧
    (P.comp h.toLinearMap).compl₁₂ ιP ιP = κ • (P.comp g.toLinearMap).compl₁₂ ιP ιP ∧
    (∀ (κ' : ℝ) (Kb : LinearMap.BilinForm ℝ W₁), (P.comp g.toLinearMap).compl₁₂ ιT ιT = Kb →
      Kb ≠ 0 → (P.comp h.toLinearMap).compl₁₂ ιT ιT = κ' • Kb → κ' = κ) ∧
    (∀ (κ' : ℝ) (Kb : LinearMap.BilinForm ℝ W₂), (P.comp g.toLinearMap).compl₁₂ ιP ιP = Kb →
      Kb ≠ 0 → (P.comp h.toLinearMap).compl₁₂ ιP ιP = κ' • Kb → κ' = κ) :=
  common_modulus_from_return h g κ
    (bare_return_identity S (fun v => h.symm (κ • g v)) hrec hbare) P ιT ιP

end QEG.Unification
