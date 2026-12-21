module

public import QEG.PaperI.Comparison

/-!
# Paper I, Corollary «Stage-stability», (i), the degree-normalized tangent

* `euler_tangent`: for a return `R` homogeneous of degree `m` (`R(t x) = tᵐ R x`, `t > 0`) that is
  differentiable at `x`, the degree-normalized tangent `L_x = m⁻¹ DR_x` returns the datum itself,
  `L_x x = R x` (Euler's identity).
* `stage_stable_tangent`: when `L_x` is an invertible same-complete-datum return (an automorphism of
  the complete data), it preserves the recorded Hessian, `L_x^* H L_x = H`, by `stage_stable`.
-/

@[expose] public section

namespace QEG.PaperI

/-- **Euler's identity for the degree-normalized tangent.** -/
theorem euler_tangent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : V → V)
    (D : V →L[ℝ] V) (x : V) (m : ℕ) (hm : 1 ≤ m) (hD : HasFDerivAt R D x)
    (hhom : ∀ t : ℝ, 0 < t → R (t • x) = t ^ m • R x) :
    ((m : ℝ)⁻¹ • D) x = R x := by
  -- differentiate `t ↦ R (t • x)` at `t = 1` in two ways
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ => R (t • x)) (D x) 1 := by
    have hD' : HasFDerivAt R D ((1 : ℝ) • x) := by rw [one_smul]; exact hD
    exact hD'.comp_hasDerivAt (x := (1 : ℝ)) hline
  have h2 : HasDerivAt (fun t : ℝ => t ^ m • R x) (((m : ℝ) * 1 ^ (m - 1)) • R x) 1 := by
    simpa using (hasDerivAt_pow m (1 : ℝ)).smul_const (R x)
  have heq : (fun t : ℝ => R (t • x)) =ᶠ[nhds 1] fun t => t ^ m • R x := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hhom t ht
  have := (h1.congr_of_eventuallyEq heq.symm).unique h2
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [ContinuousLinearMap.smul_apply, this, one_pow, mul_one, smul_smul, inv_mul_cancel₀ hm0,
    one_smul]

/-- **Corollary «Stage-stability», (i), for the tangent.** -/
theorem stage_stable_tangent {G X : Type*} [Group G] [MulAction G X] (S : Stage G) {H : X}
    (hH : Physical S H) {L : G} (hL : L ∈ S.Aut) : L • H = H :=
  stage_stable S hH hL

end QEG.PaperI
