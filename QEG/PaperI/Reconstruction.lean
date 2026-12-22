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

/-- **Theorem «Complete comparison and exhaustion», the complete data.** The values of the comparison
on all linear combinations of a family determine, and are determined by, its Gram matrix
`Γ_{ij} = B(v_i, v_j)`: the complete data of a family (its relations and the comparison on its span)
are its relations and its Gram matrix. -/
theorem complete_data_iff_gram (B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ) (hBs : ∀ u v, B u v = B v u)
    (hB : ∀ v, M.F v = B v v) {r : ℕ} (u w : Fin r → M.V) :
    (∀ c : Fin r → ℝ, M.F (∑ i, c i • u i) = M.F (∑ i, c i • w i)) ↔
      ∀ i j, B (u i) (u j) = B (w i) (w j) := by
  have hexp : ∀ (v : Fin r → M.V) (c : Fin r → ℝ),
      M.F (∑ i, c i • v i) = ∑ i, ∑ j, c i * c j * B (v i) (v j) := by
    intro v c
    rw [hB]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  constructor
  · intro h i j
    classical
    have hsum : ∀ (v : Fin r → M.V) (k : Fin r), ∑ l, (Pi.single k (1 : ℝ) : Fin r → ℝ) l • v l = v k := by
      intro v k
      simp [Pi.single_apply, ite_smul]
    have hdiag : ∀ k, B (u k) (u k) = B (w k) (w k) := by
      intro k
      have := h (Pi.single k 1)
      rw [hsum, hsum, hB, hB] at this
      exact this
    have hsum2 : ∀ (v : Fin r → M.V),
        ∑ l, (((Pi.single i (1 : ℝ) : Fin r → ℝ) + (Pi.single j (1 : ℝ) : Fin r → ℝ)) l) • v l = v i + v j := by
      intro v
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hsum]
    have := h ((Pi.single i (1 : ℝ) : Fin r → ℝ) + (Pi.single j (1 : ℝ) : Fin r → ℝ))
    rw [hsum2, hsum2, hB, hB] at this
    simp only [map_add, LinearMap.add_apply] at this
    rw [hdiag i, hdiag j, hBs (u j) (u i), hBs (w j) (w i)] at this
    linarith
  · intro h c
    rw [hexp, hexp]
    simp only [h]

/-- **Every readout of the complete data factors through the relations and the Gram matrix.** -/
theorem readout_factors_gram (B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ) (hBs : ∀ u v, B u v = B v u)
    (hB : ∀ v, M.F v = B v v) {r : ℕ} {X : Type*}
    (Φ : ((Fin r → ℝ) → Prop) → ((Fin r → ℝ) → ℝ) → X) (u w : Fin r → M.V)
    (hrel : ∀ c : Fin r → ℝ, ∑ i, c i • u i = 0 ↔ ∑ i, c i • w i = 0)
    (hgram : ∀ i j, B (u i) (u j) = B (w i) (w j)) :
    Φ (fun c => ∑ i, c i • u i = 0) (fun c => M.F (∑ i, c i • u i)) =
      Φ (fun c => ∑ i, c i • w i = 0) (fun c => M.F (∑ i, c i • w i)) := by
  have h1 : (fun c : Fin r → ℝ => ∑ i, c i • u i = 0) = fun c => ∑ i, c i • w i = 0 :=
    funext fun c => propext (hrel c)
  have h2 : (fun c : Fin r → ℝ => M.F (∑ i, c i • u i)) = fun c => M.F (∑ i, c i • w i) :=
    funext ((M.complete_data_iff_gram B hBs hB u w).mpr hgram)
  rw [h1, h2]

/-- **Lemma «Configuration space», (i): no other configuration variable.** At each point the complete
data are the comparisons `F_x`; for quadratic comparisons `F(v) = B(v, v)` with `B` symmetric, two
comparisons agree exactly when their carrier forms agree (polarization). Hence any configuration
variable `Ψ`, a readout of the complete data, is a function of the section `G = B` alone, and `G`
is itself such a readout: no configuration variable beyond `x ↦ G_x` exists. -/
theorem no_other_configuration_variable {V : Type*} [AddCommGroup V] [Module ℝ V] {X : Type*}
    (Ψ : (V → ℝ) → X) (B₁ B₂ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (h₁ : ∀ u v, B₁ u v = B₁ v u)
    (h₂ : ∀ u v, B₂ u v = B₂ v u) :
    ((fun v => B₁ v v) = (fun v => B₂ v v) ↔ B₁ = B₂) ∧
      (B₁ = B₂ → Ψ (fun v => B₁ v v) = Ψ (fun v => B₂ v v)) := by
  refine ⟨⟨fun hF => ?_, fun h => by rw [h]⟩, fun h => by rw [h]⟩
  ext u w
  have e := congrFun hF (u + w)
  have eu := congrFun hF u
  have ew := congrFun hF w
  simp only [map_add, LinearMap.add_apply] at e
  rw [h₁ w u, h₂ w u] at e
  linarith

end CarrierModel

end QEG.PaperI
