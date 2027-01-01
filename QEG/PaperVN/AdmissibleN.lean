module

public import Mathlib

/-!
# Non-emptiness of the admissible finite-resolution dynamical class (Paper V, Supplement, Prop. S1.63)

On a finite-dimensional principal stratum (a Euclidean chart `E`), a smooth local potential `V₀` prescribed on a
ball `O = B(x₀, r)` has a smooth extension `V = fV₀ + (1 − f)‖x − x₀‖⁴`, with `f` a smooth bump equal to one on
`B̄(x₀, r)` and supported in `B(x₀, 2r)`, which agrees with `V₀` on `O` (hence has the prescribed Taylor jet there),
is bounded below and coercive (`coercive_extension`).  A finite set of local moves with zero or any bounded kernels
and reverse kernels defined by adjunction is bounded and adjoint-paired (`adjoint_pairing`).  The complete
extension of a positive local kinetic metric by a partition of unity and a divergent barrier factor is cited
(Nomizu–Ozeki 1961: every Riemannian metric is conformal to a complete one, the conformal factor equal to one on
a given compact set).
-/

@[expose] public section

namespace QEG.PaperVN.Admissible

open Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Coercive extension with the prescribed jet**. -/
theorem coercive_extension (V₀ : E → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V₀) (x₀ : E) {r : ℝ} (hr : 0 < r) :
    ∃ V : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) V ∧ (∀ x ∈ ball x₀ r, V x = V₀ x) ∧ (∃ m, ∀ x, m ≤ V x) ∧
      Tendsto V (cocompact E) atTop := by
  let f : ContDiffBump x₀ := ⟨r, 2 * r, hr, by linarith⟩
  set V : E → ℝ := fun x => f x * V₀ x + (1 - f x) * (‖x - x₀‖ ^ 2) ^ 2 with hVdef
  have hcs : HasCompactSupport fun x => f x * V₀ x := f.hasCompactSupport.mul_right
  have hcont : Continuous fun x => f x * V₀ x := (f.contDiff (n := 0)).continuous.mul hV.continuous
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨V, ?_, fun x hx => ?_, ⟨-C, fun x => ?_⟩, ?_⟩
  · exact (f.contDiff.mul hV).add ((contDiff_const.sub f.contDiff).mul
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).pow 2))
  · have h1 : f x = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hx)
    simp [V, h1]
  · have h0 := f.nonneg (x := x); have h1 := f.le_one (x := x)
    have := hC x
    have hn : 0 ≤ (1 - f x) * (‖x - x₀‖ ^ 2) ^ 2 := by positivity
    have : -C ≤ f x * V₀ x := by
      have h2 := hC x
      rw [Real.norm_eq_abs] at h2
      have := abs_le.1 h2; linarith
    simp only [V]; linarith
  · -- outside `B(x₀, 2r)` the extension is `‖x − x₀‖⁴`
    have hnorm : Tendsto (fun x : E => ‖x - x₀‖) (cocompact E) atTop := by
      refine tendsto_atTop_mono (fun x => ?_)
        (tendsto_atTop_add_const_right _ (-‖x₀‖) (tendsto_norm_cocompact_atTop (E := E)))
      have := norm_sub_norm_le x x₀; linarith
    have hpow : Tendsto (fun x : E => (‖x - x₀‖ ^ 2) ^ 2) (cocompact E) atTop :=
      ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
        ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hnorm))
    refine hpow.congr' ?_
    have hev : ∀ᶠ x in cocompact E, 2 * r ≤ ‖x - x₀‖ := hnorm.eventually (eventually_ge_atTop _)
    filter_upwards [hev] with x hx
    have : f x = 0 := f.zero_of_le_dist (by rw [dist_eq_norm]; exact hx)
    simp [V, this]

/-- **Adjoint pairing of the local moves**: for any bounded kernels `J_m` the reverse kernels `J_m⋆` are bounded
and `J = Σ (J_m + J_m⋆)` is bounded and self-adjoint. -/
theorem adjoint_pairing {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} (s : Finset ι) (J : ι → H →L[ℂ] H) :
    IsSelfAdjoint (∑ m ∈ s, (J m + ContinuousLinearMap.adjoint (J m))) := by
  rw [IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [star_add, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

end QEG.PaperVN.Admissible
