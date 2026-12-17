module

public import Mathlib

@[expose] public section

/-!
# Advertised statements: Paper III of Quantum-Elastic Geometry

Paper III derives the constitutive closure of the carrier: the electromagnetic master responses
of the primitive cube, their second-depth completion, the Born rule and the record algebra, the
static gravitational interaction, and the dissipative evolution. The statements below are a
selection of its headline results whose formulation needs only Mathlib and a few explicit
definitions; the full correspondence with the paper is in `CORRESPONDENCE.md`.

1. `bicommutant_eq_univ`, `commutant_eq_scalars` (Prop. 5.1): an irreducible `*`-closed set of
   operators has commutant `ℂ·I` and bicommutant `B(H)`; every projector is an event of the
   Weyl algebra;
2. `born_from_isotropy` (Thm. 5.5): a nonnegative, finitely additive, normalized weight on the
   projectors of a sector of dimension at least three, certain on the prepared ray and natural
   under its stabilizer, is the Born weight `⟨ψ, Pψ⟩`. Gleason's theorem is not used;
3. `prepared_mixture` (Cor. 5.6): a prepared mixture is represented by its density operator;
4. `completed_masters` (Thm. 8.28): `F_μ(1 - (15/16)α²) = 1 + 4α + (49/16)α² + O(α³)` and the
   completed impedance master with the second-depth constant `d_Z = π(15+√6)/15`;
5. `quarter_defect`, `second_depth_bookkeeping` (Thm. 8.28 and its supplement): the quarter
   contraction has aggregate defect Gram `15/16`, and a first correction to a shell eigenvalue
   enters the Schur response at second order;
6. `intertwiner_invariance` (Thm. 8.23), `iterated_least` (Thm. 10.7): invariance of the
   spectral responses under isometric intertwiners, and stage-stability of Schur elimination;
7. `von_laue_decay` (Lemma 10.5): `∫ T^{ij} d³x = 0` for a stationary stress decaying faster
   than `|x|⁻³`;
8. `strict_decay` (Prop. 11.4): every mode outside the kernel of a negative semidefinite
   generator decays strictly.

Each statement is proved in `SolutionPaperIII.lean` from the full development, with no axioms
beyond `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace QEG.Green

abbrev E3 := EuclideanSpace ℝ (Fin 3)

end QEG.Green

/-! ## Completeness of the Weyl event algebra -/

namespace QEG.PaperIII.Weyl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Irreducible (S : Set (H →L[ℂ] H)) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ a ∈ S, ∀ x ∈ K, a x ∈ K) → K = ⊥ ∨ K = ⊤

theorem commutant_eq_scalars (S : Set (H →L[ℂ] H)) (hstar : ∀ a ∈ S, star a ∈ S)
    (hirr : Irreducible S) :
    Set.centralizer S = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  sorry

theorem bicommutant_eq_univ (S : Set (H →L[ℂ] H)) (hstar : ∀ a ∈ S, star a ∈ S)
    (hirr : Irreducible S) :
    Set.centralizer (Set.centralizer S) = Set.univ ∧
      {P | IsStarProjection P ∧ P ∈ Set.centralizer (Set.centralizer S)} =
        {P : H →L[ℂ] H | IsStarProjection P} := by
  sorry

end QEG.PaperIII.Weyl

/-! ## The Born rule and prepared mixtures -/

open ContinuousLinearMap InnerProductSpace Module

namespace QEG.PaperIII

section Stabilizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def conjU (U : E ≃ₗᵢ[ℂ] E) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  (U : E →L[ℂ] E) ∘L A ∘L (U.symm : E →L[ℂ] E)

end Stabilizer

section Born

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem born_from_isotropy (p : (E →L[ℂ] E) → ℝ) (ψ : E) (hψ : ‖ψ‖ = 1)
    (hdim : 3 ≤ finrank ℂ E)
    (hnn : ∀ P, IsStarProjection P → 0 ≤ p P)
    (hadd : ∀ P Q, IsStarProjection P → IsStarProjection Q → P * Q = 0 → p (P + Q) = p P + p Q)
    (h1 : p 1 = 1) (hψ1 : p (rankOne ℂ ψ ψ) = 1)
    (hinv : ∀ U : E ≃ₗᵢ[ℂ] E, U ψ = ψ → ∀ P, p (conjU U P) = p P) :
    ∀ P, IsStarProjection P → p P = (inner ℂ ψ (P ψ)).re := by
  sorry

theorem prepared_mixture {ι : Type*} [Fintype ι] (w : ι → ℝ) (ψ : ι → E)
    (hψ : ∀ i, ‖ψ i‖ = 1) (hw : ∑ i, w i = 1) (P : E →L[ℂ] E) :
    let ρ : E →L[ℂ] E := ∑ i, (w i : ℂ) • rankOne ℂ (ψ i) (ψ i)
    LinearMap.trace ℂ E ((P * ρ : E →L[ℂ] E) : E →ₗ[ℂ] E) =
        ∑ i, (w i : ℂ) * inner ℂ (ψ i) (P (ψ i)) ∧
      LinearMap.trace ℂ E ((ρ : E →L[ℂ] E) : E →ₗ[ℂ] E) = 1 ∧
      ∀ σ : E →L[ℂ] E, (∀ φ : E, inner ℂ (σ φ) φ = inner ℂ (ρ φ) φ) → σ = ρ := by
  sorry

end Born

/-! ## The completed electromagnetic masters -/

noncomputable def Fmu (a : ℝ) : ℝ := (1 + 3 * a) / (1 - a)

noncomputable def FE (a : ℝ) : ℝ := (5 + 37 * a + 60 * a ^ 2) / (5 * (1 + 5 * a + 6 * a ^ 2))

noncomputable def FB (a : ℝ) : ℝ := (1 + 4 * a) / (1 + 2 * a)

noncomputable def dZ : ℝ := Real.pi * (15 + Real.sqrt 6) / 15

noncomputable def muHat (x : ℝ) : ℝ := 1 + 4 * x + 49 / 16 * x ^ 2

noncomputable def ZHat (x : ℝ) : ℝ := 1 + x / 5 + (-(71 / 50) - dZ) * x ^ 2

theorem completed_masters (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
    Fmu a * (1 - 15 / 16 * a ^ 2) - muHat a = a ^ 3 * (1 / (4 * (1 - a))) ∧
    FE a / FB a * (1 - dZ * a ^ 2) ^ 2 - ZHat a ^ 2 =
      a ^ 3 * ((85200 * a ^ 3 * dZ + 60492 * a ^ 3 - 1000 * a ^ 2 * dZ ^ 2 + 37700 * a ^ 2 * dZ +
        18247 * a ^ 2 + 100 * a * dZ - 88899 * a + 1000 * dZ - 38420) /
        (-(2500 * (3 * a + 1) * (4 * a + 1)))) := by
  sorry

end QEG.PaperIII

namespace QEG.PaperIII.Cube

theorem quarter_defect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    ‖(1 / 4 : ℝ) • x‖ ^ 2 + ‖(Real.sqrt 15 / 4) • x‖ ^ 2 = ‖x‖ ^ 2 ∧
      ∀ D : E → E, (∀ y : E, ‖(1 / 4 : ℝ) • y‖ ^ 2 + ‖D y‖ ^ 2 = ‖y‖ ^ 2) →
        ‖D x‖ ^ 2 = 15 / 16 * ‖x‖ ^ 2 := by
  sorry

theorem second_depth_bookkeeping (a b c x : ℝ) (hx : 1 + x * (a + x * b + x ^ 2 * c) ≠ 0) :
    1 + x * ((a + x * b + x ^ 2 * c) / (1 + x * (a + x * b + x ^ 2 * c))) =
      1 + x * a + x ^ 2 * (b - a ^ 2) +
        x ^ 3 * ((c - a * b - x * a * c - (a + x * b + x ^ 2 * c) * (b - a ^ 2)) /
          (1 + x * (a + x * b + x ^ 2 * c))) := by
  sorry

end QEG.PaperIII.Cube

/-! ## Universality, stage-stability, von Laue and dissipation -/

namespace QEG.PaperIII

open Matrix

theorem intertwiner_invariance {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (L : Matrix m m ℝ) (L' : Matrix n n ℝ) (T : Matrix n m ℝ)
    (hT : Tᵀ * T = 1) (hint : L' * T = T * L) (s : m → ℝ) :
    (∀ k : ℕ, (T *ᵥ s) ⬝ᵥ (L' ^ k) *ᵥ (T *ᵥ s) = s ⬝ᵥ (L ^ k) *ᵥ s) ∧
      (∀ z : ℝ, IsUnit (L + z • 1).det → IsUnit (L' + z • 1).det →
        (T *ᵥ s) ⬝ᵥ (L' + z • 1)⁻¹ *ᵥ (T *ᵥ s) = s ⬝ᵥ (L + z • 1)⁻¹ *ᵥ s) := by
  sorry

theorem iterated_least {X Y₁ Y₂ : Type*} (g : X → Y₁ → Y₂ → ℝ) (m₁ : X → Y₂ → ℝ) (m : X → ℝ)
    (h₁ : ∀ x y₂, IsLeast (Set.range fun y₁ => g x y₁ y₂) (m₁ x y₂))
    (h₂ : ∀ x, IsLeast (Set.range (m₁ x)) (m x)) :
    ∀ x, IsLeast (Set.range fun p : Y₁ × Y₂ => g x p.1 p.2) (m x) := by
  sorry

section VonLaue

open MeasureTheory QEG.Green

theorem von_laue_decay (T : Fin 3 → Fin 3 → E3 → ℝ) (hT : ∀ ℓ j, ContDiff ℝ 1 (T ℓ j))
    (hstat : ∀ j x, ∑ ℓ, fderiv ℝ (T ℓ j) x (EuclideanSpace.single ℓ 1) = 0) (i j : Fin 3)
    (hint : Integrable (T i j))
    (hdecay : ∀ ε > 0, ∃ R₀ > 0, ∀ ℓ x, R₀ ≤ ‖x‖ → |T ℓ j x| ≤ ε / ‖x‖ ^ 3) :
    ∫ x, T i j x = 0 := by
  sorry

end VonLaue

section Decay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem strict_decay (K : E →L[ℝ] E) (hs : ∀ v w, inner ℝ (K v) w = inner ℝ v (K w))
    (hK : ∀ v, inner ℝ v (K v) ≤ 0) (x : E) (hx0 : x ≠ 0)
    (hperp : ∀ k, K k = 0 → inner ℝ x k = 0) (t : ℝ) (ht : 0 < t) :
    ‖NormedSpace.exp (t • K) x‖ < ‖x‖ := by
  sorry

end Decay

end QEG.PaperIII
