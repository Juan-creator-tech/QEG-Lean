module

public import QEG.Commutant
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Paper I, Proposition «The analytic one-pole tangent is quadratic», Schur reduction

* `block_scalar`: at each covector `k`, a block symbol on the TT block of `n ≥ 3` transverse
  directions that commutes with the stabilizer `SO(n)` is a real scalar, `𝕂_E(k) = φ(k) I_E`
  (Schur reduction, from the commutant of `SO(n)`).
* `invariant_scalar_of_norm`: a scalar of one covector invariant under the isometries of a
  definite comparison is a function of `q(k) = ‖k‖²`, `φ(k) = Φ(q(k))` (transitivity of the
  isometries on spheres, by reflections).
-/

@[expose] public section

open Matrix

namespace QEG.PaperI.SchurPole

/-- **Schur reduction on the TT block.** -/
theorem block_scalar {ι W : Type*} [Fintype ι] [DecidableEq ι] (h3 : 3 ≤ Fintype.card ι)
    (KE : W → Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ)
    (hpres : ∀ k (h : Matrix ι ι ℝ), hᵀ = h → h.trace = 0 → (KE k h)ᵀ = KE k h ∧ (KE k h).trace = 0)
    (hcomm : ∀ k, ∀ Q ∈ Matrix.specialOrthogonalGroup ι ℝ, ∀ h : Matrix ι ι ℝ, hᵀ = h →
      h.trace = 0 → KE k (Q * h * Qᵀ) = Q * KE k h * Qᵀ) :
    ∃ φ : W → ℝ, ∀ k (h : Matrix ι ι ℝ), hᵀ = h → h.trace = 0 → KE k h = φ k • h := by
  choose φ hφ using fun k => QEG.Commutant.commutant (T := KE k) h3 (hpres k) (hcomm k)
  exact ⟨φ, hφ⟩

/-- **An isometry-invariant scalar of one covector is a function of `q(k)`.** -/
theorem invariant_scalar_of_norm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (φ : F → ℝ) (hφ : ∀ U : F ≃ₗᵢ[ℝ] F, ∀ k, φ (U k) = φ k) (e : F) (he : ‖e‖ = 1) :
    ∀ k, φ k = φ (Real.sqrt (‖k‖ ^ 2) • e) := by
  intro k
  have hn : ‖k‖ = ‖Real.sqrt (‖k‖ ^ 2) • e‖ := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, Real.sqrt_sq (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)]
  rw [← Submodule.reflection_sub hn, hφ]

end QEG.PaperI.SchurPole
