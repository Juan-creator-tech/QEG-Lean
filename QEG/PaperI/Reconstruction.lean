module

public import QEG.PaperI.Model

/-!
# Paper I, Theorem «Bilinear reconstruction of the carrier on its physical quotient», (i)

On the model, the comparison is `F(v) = B(v, v)` with `B` symmetric (`quadratic_comparison`). Then
`G := ½ D²F(0)` is `B` (`metric_half_hessian`): the carrier is half the Hessian of the comparison.
`F` is constant on cosets of the radical `rad B` (`radical_invariant`), and the form induced on
`V / rad B` has trivial radical (`quotient_nondegenerate`).
-/

@[expose] public section

namespace QEG.PaperI

namespace CarrierModel

variable (M : CarrierModel)

/-- The continuous bilinear form of a symmetric bilinear map on the (finite-dimensional) chart. -/
noncomputable def contBilin (B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ) : M.V →L[ℝ] M.V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (M.V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (M.V →L[ℝ] ℝ)).toLinearMap ∘ₗ B)

/-- **`G = ½ D²F(0)`.** The second derivative of the comparison is `2B` at every increment. -/
theorem metric_half_hessian :
    ∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, M.F v = B v v) ∧
      ∀ x u w, fderiv ℝ (fderiv ℝ M.F) x u w = 2 * B u w := by
  obtain ⟨⟨B, hBs, hB⟩, -⟩ := M.quadratic_comparison
  refine ⟨B, hBs, hB, fun x u w => ?_⟩
  set Bc := M.contBilin B
  have hBc : ∀ u v, Bc u v = B u v := fun u v => rfl
  have hF : M.F = fun v => Bc v v := funext fun v => by rw [hB, hBc]
  -- first derivative: `DF(y) = B(y, ·) + B(·, y) = 2 B(y, ·)`
  have h1 : ∀ y, HasFDerivAt (fun v => Bc v v) (Bc y + Bc.flip y) y := by
    intro y
    have := Bc.hasFDerivAt_of_bilinear (hasFDerivAt_id y) (hasFDerivAt_id y)
    refine this.congr_fderiv ?_
    ext w
    simp [ContinuousLinearMap.precompR, ContinuousLinearMap.precompL, add_comm]
  have hD : fderiv ℝ M.F = fun y => Bc y + Bc.flip y := by
    rw [hF]; funext y; exact (h1 y).fderiv
  -- second derivative: the derivative of the linear map `y ↦ Bc y + Bc.flip y`
  have h2 : HasFDerivAt (fun y => Bc y + Bc.flip y) (Bc + Bc.flip) x :=
    Bc.hasFDerivAt.add Bc.flip.hasFDerivAt
  rw [hD, h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, hBc, hBs w u]
  ring

/-- **The comparison is constant on cosets of the radical.** -/
theorem radical_invariant (B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ) (hBs : ∀ u v, B u v = B v u)
    (hB : ∀ v, M.F v = B v v) (k : M.V) (hk : ∀ w, B k w = 0) (v : M.V) :
    M.F (v + k) = M.F v := by
  rw [hB, hB, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hk, hBs v k, hk, hk]
  ring

/-- **The induced form on the physical quotient has trivial radical**: if `B(v, w) = 0` for all
`w`, then `v` is in the radical, i.e. its class in `V / rad B` is zero. -/
theorem quotient_nondegenerate (B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ) :
    let rad : Submodule ℝ M.V := LinearMap.ker B
    ∀ v : M.V, (∀ w, B v w = 0) → Submodule.Quotient.mk (p := rad) v = 0 := by
  intro rad v hv
  rw [Submodule.Quotient.mk_eq_zero]
  show B v = 0
  exact LinearMap.ext hv

end CarrierModel

end QEG.PaperI
