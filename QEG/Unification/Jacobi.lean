module

public import Mathlib

@[expose] public section

/-!
# Jacobi's formula for the derivative of the determinant

Matrices are written as arrays `Fin n → Fin n → ℝ`, which carry the product norm.

* `differentiable_detA`: the determinant is differentiable;
* `fderiv_detA`: at an invertible `M`, its derivative in the direction `A` is
  `det M · tr (M⁻¹ A)`.
-/

namespace QEG.Unification

open Matrix Polynomial

variable {n : ℕ}

/-- The determinant of an array. -/
noncomputable def detA (M : Fin n → Fin n → ℝ) : ℝ := (Matrix.of M).det

theorem detA_eq (M : Fin n → Fin n → ℝ) :
    detA M = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i := by
  unfold detA
  rw [Matrix.det_apply]
  simp [Units.smul_def, Matrix.of_apply]

theorem contDiff_detA : ContDiff ℝ ⊤ (detA (n := n)) := by
  have : (detA (n := n)) = fun M => ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) * ∏ i, M (σ i) i := funext detA_eq
  rw [this]
  refine ContDiff.sum fun σ _ => contDiff_const.mul ?_
  refine contDiff_prod fun i _ => ?_
  fun_prop

theorem differentiable_detA : Differentiable ℝ (detA (n := n)) :=
  contDiff_detA.differentiable (by simp)

/-- **Jacobi's formula.** -/
theorem fderiv_detA (M A : Fin n → Fin n → ℝ) (hM : IsUnit (Matrix.of M).det) :
    fderiv ℝ detA M A = detA M * ((Matrix.of M)⁻¹ * Matrix.of A).trace := by
  set N : Matrix (Fin n) (Fin n) ℝ := (Matrix.of M)⁻¹ * Matrix.of A
  -- the derivative along the line `r ↦ M + r A`
  have hline : HasDerivAt (fun r : ℝ => detA (M + r • A)) (fderiv ℝ detA M A) 0 := by
    have hL : HasDerivAt (fun r : ℝ => M + r • A) A 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add M
    have := (differentiable_detA (M + (0 : ℝ) • A)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
    simp only [zero_smul, add_zero] at this
    exact this
  -- the same function in closed form
  have hform : ∀ r : ℝ, detA (M + r • A) = detA M * (1 + N.trace * r +
      (det (1 + (X : ℝ[X]) • N.map C)).divX.divX.eval r * r ^ 2) := by
    intro r
    have hinv : Matrix.of M * (Matrix.of M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hM
    have : Matrix.of (M + r • A) = Matrix.of M * (1 + r • N) := by
      simp only [N, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hinv,
        Matrix.one_mul]
      ext i j; simp [Matrix.of_apply]
    unfold detA
    rw [this, Matrix.det_mul, Matrix.det_one_add_smul]
  have hpoly : HasDerivAt (fun r : ℝ => detA M * (1 + N.trace * r +
      (det (1 + (X : ℝ[X]) • N.map C)).divX.divX.eval r * r ^ 2)) (detA M * N.trace) 0 := by
    set p := (det (1 + (X : ℝ[X]) • N.map C)).divX.divX
    have h1 : HasDerivAt (fun r : ℝ => N.trace * r) N.trace 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul N.trace
    have h2 : HasDerivAt (fun r : ℝ => p.eval r * r ^ 2) 0 0 := by
      have := (p.hasDerivAt 0).fun_mul (hasDerivAt_pow 2 (0 : ℝ))
      simpa using this
    have := ((h1.const_add 1).add h2).const_mul (detA M)
    simpa using this
  have heq : (fun r : ℝ => detA (M + r • A)) = fun r => detA M * (1 + N.trace * r +
      (det (1 + (X : ℝ[X]) • N.map C)).divX.divX.eval r * r ^ 2) := funext hform
  rw [heq] at hline
  exact hline.unique hpoly

end QEG.Unification
