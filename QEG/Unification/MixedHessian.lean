module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: the mixed metric–phase Hessian vanishes at the phase vacuum

* `mixed_hessian_zero`, `mixed_hessian_zero'`: if the action is homogeneous of degree two in
  the phase field `f` for every metric `G`, the mixed second derivative along any metric
  direction `u` and phase direction `v` vanishes at `f = 0`, in either order and without any
  differentiability assumption (Theorem 5.1).
* `quadratic_homogeneous_two`: a phase density `vᵀ C(G) v`, with coefficients depending on the
  metric in any way, is homogeneous of degree two in the phase field.
-/

namespace QEG.Unification

open Matrix

theorem deriv_sq_mul_zero (c : ℝ) : deriv (fun t : ℝ => t ^ 2 * c) 0 = 0 := by
  have : HasDerivAt (fun t : ℝ => t ^ 2 * c) (((2 : ℕ) : ℝ) * 0 ^ (2 - 1) * c) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  rw [this.deriv]; simp

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Phase derivative first, then metric derivative. -/
theorem mixed_hessian_zero (S : E → F → ℝ) (hS : ∀ G v (t : ℝ), S G (t • v) = t ^ 2 * S G v)
    (G u : E) (v : F) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => S (G + s • u) (t • v)) 0) 0 = 0 := by
  have : (fun s : ℝ => deriv (fun t : ℝ => S (G + s • u) (t • v)) 0) = fun _ => 0 := by
    funext s
    simp_rw [hS]
    exact deriv_sq_mul_zero _
  rw [this]; simp

/-- Metric derivative first, then phase derivative. -/
theorem mixed_hessian_zero' (S : E → F → ℝ) (hS : ∀ G v (t : ℝ), S G (t • v) = t ^ 2 * S G v)
    (G u : E) (v : F) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => S (G + s • u) (t • v)) 0) 0 = 0 := by
  simp_rw [hS, deriv_const_mul_field']
  exact deriv_sq_mul_zero _

omit [AddCommGroup E] [Module ℝ E] in
/-- A quadratic phase density with metric-dependent coefficients is homogeneous of degree
two in the phase field. -/
theorem quadratic_homogeneous_two {n : Type*} [Fintype n] (C : E → Matrix n n ℝ)
    (G : E) (v : n → ℝ) (t : ℝ) :
    (t • v) ⬝ᵥ (C G *ᵥ (t • v)) = t ^ 2 * (v ⬝ᵥ (C G *ᵥ v)) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

end QEG.Unification
