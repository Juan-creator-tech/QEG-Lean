module

public import Mathlib

/-!
# Kernel composition and no overcounting (Paper V, Supplement, Prop. S1.60)

The Abel-regularized evolution `𝕌_ε(T) = exp[−(ε + iT)H/ħ]` is a function of one self-adjoint operator.

* `abel_compose`: `𝕌_{ε₂}(T₂)𝕌_{ε₁}(T₁) = 𝕌_{ε₁+ε₂}(T₁+T₂)` (multiplicativity of the functional calculus);
* `gluing`: inserting a finite resolution of the identity `Σ_Σ P_Σ = 1` over the boundary sectors,
  `𝕌_{ε₁+ε₂}(T₁+T₂) = Σ_Σ 𝕌_{ε₂}(T₂) P_Σ 𝕌_{ε₁}(T₁)`, the operator form of eq. `qeguvkernelgluing`;
* `no_transition`, `single_sector`: when the generator commutes with the sector projectors (`J = 0`) the
  evolution does too, and only the sector of the initial point contributes.

The proofs are stated in a unital C*-algebra (bounded generator). For the unbounded `Ĥ_UV` the same identities
hold by the Borel functional calculus of a self-adjoint operator (a `*`-homomorphism), the integral-kernel form
of a product on `⊕_Σ L²(𝒬_phys(Σ), dν_Σ)` is Fubini, and the boundary value `ε ↓ 0` in the weak sense is the
strong continuity of the calculus under bounded pointwise convergence `e^{−εx} → 1` (CITED: Reed–Simon I,
Thm. VIII.5; row S 3750).
-/

@[expose] public section

namespace QEG.PaperVN.KernelComposition

variable {A : Type*} [CStarAlgebra A]

/-- The Abel-regularized evolution as a function of the generator (units `ħ = 1`). -/
noncomputable def abel (H : A) (ε T : ℝ) : A := cfc (fun x : ℂ => Complex.exp (-((ε : ℂ) + Complex.I * T) * x)) H

/-- **Composition**: `𝕌_{ε₂}(T₂)𝕌_{ε₁}(T₁) = 𝕌_{ε₁+ε₂}(T₁+T₂)`. -/
theorem abel_compose (H : A) (ε₁ ε₂ T₁ T₂ : ℝ) :
    abel H ε₂ T₂ * abel H ε₁ T₁ = abel H (ε₁ + ε₂) (T₁ + T₂) := by
  unfold abel
  rw [← cfc_mul (fun x : ℂ => Complex.exp (-((ε₂ : ℂ) + Complex.I * T₂) * x))
    (fun x : ℂ => Complex.exp (-((ε₁ : ℂ) + Complex.I * T₁) * x)) H]
  congr 1; funext x
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **Kernel gluing** (operator form of eq. `qeguvkernelgluing`): with a finite resolution of the identity over
the boundary sectors reached by `J`, the composed evolution is the sum over the intermediate sector. -/
theorem gluing {ι : Type*} (s : Finset ι) (P : ι → A) (hP : ∑ i ∈ s, P i = 1) (H : A) (ε₁ ε₂ T₁ T₂ : ℝ) :
    abel H (ε₁ + ε₂) (T₁ + T₂) = ∑ i ∈ s, abel H ε₂ T₂ * P i * abel H ε₁ T₁ := by
  rw [← abel_compose, ← Finset.sum_mul, ← Finset.mul_sum, hP, mul_one]

/-- **No transition** (`J = 0`): a self-adjoint generator commuting with a sector projector gives an evolution
commuting with it. -/
theorem no_transition {H Q : A} (hH : IsSelfAdjoint H) (hQ : Commute H Q) (ε T : ℝ) :
    Commute (abel H ε T) Q :=
  hH.commute_cfc hQ _

/-- **Only the sector of the initial point contributes** (`J = 0`): for orthogonal sector projectors commuting
with the generator, `P_i 𝕌 P_j = 0` for `i ≠ j`. -/
theorem single_sector {H Pi Pj : A} (hH : IsSelfAdjoint H) (hj : Commute H Pj) (hij : Pi * Pj = 0) (ε T : ℝ) :
    Pi * abel H ε T * Pj = 0 := by
  rw [mul_assoc, (no_transition hH hj ε T).eq, ← mul_assoc, hij, zero_mul]

end QEG.PaperVN.KernelComposition
