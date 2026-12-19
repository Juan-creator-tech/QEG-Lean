module

public import Mathlib

/-!
# Paper IV: worldsheet zero modes and the parallel spatial projector

Supplemental Corollary `cor:qegIVv35worldsheet` and Lemma `lem:pdevparallel`:

* `worldsheet_mode`: `D₄(χ ⊗ u) = (D_∥χ) ⊗ u` for a transverse zero mode, zero iff `D_∥χ = 0`;
* `projector_parallel`: the spatial projector is parallel exactly when the history direction is.
-/

@[expose] public section

namespace QEG.PaperIV.FrameAndWorldsheet
open TensorProduct

/-- **Worldsheet support of a transverse zero mode** (Supp. Cor. `cor:qegIVv35worldsheet`): for
`D₄ = D_∥ ⊗ 1 + Γ_∥ ⊗ D_⊥` and a transverse zero mode `D_⊥u = 0`, `D₄(χ ⊗ u) = (D_∥χ) ⊗ u`, which
vanishes for `u ≠ 0` exactly when `D_∥χ = 0`. -/
theorem worldsheet_mode {K L T : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup T]
    [Module K T] (Dpar Γ : L →ₗ[K] L) (Dperp : T →ₗ[K] T) (χ : L) {u : T} (hu : Dperp u = 0)
    (hu0 : u ≠ 0) :
    (TensorProduct.map Dpar LinearMap.id + TensorProduct.map Γ Dperp : L ⊗[K] T →ₗ[K] L ⊗[K] T) (χ ⊗ₜ u) = Dpar χ ⊗ₜ u ∧
      ((TensorProduct.map Dpar LinearMap.id + TensorProduct.map Γ Dperp : L ⊗[K] T →ₗ[K] L ⊗[K] T) (χ ⊗ₜ u) = 0 ↔
        Dpar χ = 0) := by
  have h : (TensorProduct.map Dpar LinearMap.id + TensorProduct.map Γ Dperp : L ⊗[K] T →ₗ[K] L ⊗[K] T) (χ ⊗ₜ u) =
      Dpar χ ⊗ₜ u := by
    simp [TensorProduct.map_tmul, hu]
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro h0
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K T, φ u ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu0 ((Module.forall_dual_apply_eq_zero_iff K u).mp hc)
    have := congrArg (fun z => TensorProduct.rid K L (LinearMap.lTensor L φ z)) h0
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at this
    exact (smul_eq_zero.mp this).resolve_left hφ
  · intro h0; rw [h0, TensorProduct.zero_tmul]

/-- **The spatial projector is parallel exactly when the history direction is**
(Supp. Lemma `lem:pdevparallel`): with `P(u)v = v − B(u,v)u`, `B(u,u) = 1` and the tangency
`B(u,u') = 0`, the derivative `dP[u']v = −B(u',v)u − B(u,v)u'` vanishes for all `v` iff `u' = 0`. -/
theorem projector_parallel {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : B.IsSymm) {u u' : V} (hu : B u u = 1) (ht : B u u' = 0) :
    (∀ v, -(B u' v) • u - (B u v) • u' = 0) ↔ u' = 0 := by
  constructor
  · intro h
    have := h u
    rw [hB.eq u' u, ht, hu] at this
    simpa using this
  · rintro rfl v; simp

end QEG.PaperIV.FrameAndWorldsheet
