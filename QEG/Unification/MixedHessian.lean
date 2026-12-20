module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: the mixed metric–phase Hessian vanishes at the phase vacuum

* `mixed_hessian_zero`, `mixed_hessian_zero'`: for the total action `S₀(G) + S₂(G, a)`, with
  `S₂` homogeneous of degree two in the phase field for every metric `G`, the mixed second
  derivative along any metric direction `u` and phase direction `v` vanishes at the phase
  vacuum, in either order (Theorem 5.1).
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

/-- **The mixed Hessian vanishes at the phase vacuum** (Theorem 5.1), phase derivative first,
then metric derivative. The action is `S(G, a) = S₀(G) + S₂(G, a)`: a metric part `S₀` (the
Einstein–Hilbert density) and a phase part `S₂` homogeneous of degree two in the phase field
(the Maxwell density, quadratic in `f`), with any dependence on the metric. No
differentiability is needed. -/
theorem mixed_hessian_zero (S₀ : E → ℝ) (S₂ : E → F → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G u : E) (v : F) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => S₀ (G + s • u) + S₂ (G + s • u) (t • v)) 0) 0 = 0 := by
  have : (fun s : ℝ => deriv (fun t : ℝ => S₀ (G + s • u) + S₂ (G + s • u) (t • v)) 0) =
      fun _ => 0 := by
    funext s
    simp_rw [hS]
    rw [deriv_const_add]
    exact deriv_sq_mul_zero _
  rw [this]; simp

/-- **The mixed Hessian vanishes at the phase vacuum** (Theorem 5.1), metric derivative first,
then phase derivative, for `S(G, a) = S₀(G) + S₂(G, a)` with `S₂` quadratic in the phase field,
both parts differentiable along the metric direction. -/
theorem mixed_hessian_zero' (S₀ : E → ℝ) (S₂ : E → F → ℝ)
    (hS : ∀ G v (t : ℝ), S₂ G (t • v) = t ^ 2 * S₂ G v) (G u : E) (v : F)
    (h₀ : DifferentiableAt ℝ (fun s : ℝ => S₀ (G + s • u)) 0)
    (h₂ : DifferentiableAt ℝ (fun s : ℝ => S₂ (G + s • u) v) 0) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => S₀ (G + s • u) + S₂ (G + s • u) (t • v)) 0) 0 = 0 := by
  have : (fun t : ℝ => deriv (fun s : ℝ => S₀ (G + s • u) + S₂ (G + s • u) (t • v)) 0) =
      fun t => deriv (fun s : ℝ => S₀ (G + s • u)) 0 +
        t ^ 2 * deriv (fun s : ℝ => S₂ (G + s • u) v) 0 := by
    funext t
    simp_rw [hS]
    exact (deriv_add h₀ (h₂.const_mul _)).trans (by rw [deriv_const_mul _ h₂])
  rw [this, deriv_const_add]
  exact deriv_sq_mul_zero _

/-- The phase part alone (`S₀ = 0`). -/
theorem mixed_hessian_zero_phase (S : E → F → ℝ) (hS : ∀ G v (t : ℝ), S G (t • v) = t ^ 2 * S G v)
    (G u : E) (v : F) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => S (G + s • u) (t • v)) 0) 0 = 0 := by
  simpa using mixed_hessian_zero (fun _ => (0 : ℝ)) S hS G u v

omit [AddCommGroup E] [Module ℝ E] in
/-- A quadratic phase density with metric-dependent coefficients is homogeneous of degree
two in the phase field. -/
theorem quadratic_homogeneous_two {n : Type*} [Fintype n] (C : E → Matrix n n ℝ)
    (G : E) (v : n → ℝ) (t : ℝ) :
    (t • v) ⬝ᵥ (C G *ᵥ (t • v)) = t ^ 2 * (v ⬝ᵥ (C G *ᵥ v)) := by
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

end QEG.Unification
