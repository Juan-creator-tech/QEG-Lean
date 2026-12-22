module

public import QEG.PaperI.FlatRealization

/-!
# Paper I, Lemma «Configuration space», (ii): the pullback of fields by a relabelling

A relabelling `φ` of the chart acts on a symmetric-tensor field by `H ↦ (Dφ)ᵀ H(φ ·) Dφ`
(`pullD`). On vectorized fields this is `x ↦ Pt (Dφ x) h(φ x)`. It is functorial,
`(ψ ∘ χ)^* = χ^* ∘ ψ^*` (`pullD_comp`), it is the linear pullback `pull` on affine maps
(`pullD_affine`), and on a vectorized tensor field it is the tensor pullback (`pullD_vecF`).
-/

@[expose] public section

open Matrix QEG.TT

namespace QEG.PaperI.Hann

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- The matrix of the derivative of a map of the chart. -/
noncomputable def jacW (φ : (W n) → (W n)) (x : W n) : Matrix (Idx n) (Idx n) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Idx n) ℝ).toBasis
    (EuclideanSpace.basisFun (Idx n) ℝ).toBasis (fderiv ℝ φ x : (W n) →ₗ[ℝ] (W n))

theorem jacW_comp {ψ χ : (W n) → (W n)} {x : W n} (hψ : DifferentiableAt ℝ ψ (χ x))
    (hχ : DifferentiableAt ℝ χ x) : jacW (ψ ∘ χ) x = jacW ψ (χ x) * jacW χ x := by
  unfold jacW
  rw [fderiv_comp x hψ hχ, ← LinearMap.toMatrix_comp]
  rfl

theorem jacW_lin (B : Matrix (Idx n) (Idx n) ℝ) (x : W n) : jacW (fun y => lin B y) x = B := by
  unfold jacW
  have : fderiv ℝ (fun y => lin B y) x = LinearMap.toContinuousLinearMap (lin B) :=
    (LinearMap.toContinuousLinearMap (lin B)).fderiv
  rw [this]
  ext i j
  simp [LinearMap.toMatrix_apply, lin, Matrix.toEuclideanLin]

theorem jacW_add_const (f : (W n) → (W n)) (c : W n) (x : W n) :
    jacW (fun y => f y + c) x = jacW f x := by
  unfold jacW; rw [fderiv_add_const]

theorem jacW_id (x : W n) : jacW (fun y : W n => y) x = 1 := by
  unfold jacW; rw [fderiv_id']
  exact LinearMap.toMatrix_id _

/-- The tensor pullback composes contravariantly. -/
theorem tmat_mul (A B : Matrix (Idx n) (Idx n) ℝ) : tmat (A * B) = tmat A * tmat B := by
  ext p r
  simp only [tmat, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem Pt_mul (A B : Matrix (Idx n) (Idx n) ℝ) : Pt (A * B) = Pt B * Pt A := by
  ext i j
  simp only [Pt, tmat_mul, Matrix.mul_apply]
  push_cast
  rw [← Equiv.sum_comp eP]
  simp only [Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **The pullback of a vectorized field by a relabelling of the chart.** -/
noncomputable def pullD {m : ℕ} (P : Matrix (Idx n) (Idx n) ℝ → Matrix (Fin m) (Fin m) ℂ)
    (φ : (W n) → (W n)) (h : (W n) → Fin m → ℂ) : (W n) → Fin m → ℂ :=
  fun x => P (jacW φ x) *ᵥ h (φ x)

/-- The tensor pullback of a symmetric-tensor field (`P = Pt`). -/
noncomputable abbrev pullT (φ : (W n) → (W n)) (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :=
  pullD Pt φ h

/-- **Functoriality**: `(ψ ∘ χ)^* = χ^* ∘ ψ^*`. -/
theorem pullT_comp {ψ χ : (W n) → (W n)} (hψ : Differentiable ℝ ψ) (hχ : Differentiable ℝ χ)
    (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pullT (ψ ∘ χ) h = pullT χ (pullT ψ h) := by
  funext x
  simp only [pullD, jacW_comp (hψ (χ x)) (hχ x), Pt_mul, Function.comp_apply, Matrix.mulVec_mulVec]

theorem pullT_id (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pullT (fun y => y) h = h := by
  funext x; simp [pullD, jacW_id, Pt_one']

/-- On affine relabellings the pullback is the linear pullback `pull` composed with the shift. -/
theorem pullT_affine (B : Matrix (Idx n) (Idx n) ℝ) (c : W n)
    (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pullT (fun x => lin B x + c) h = pull (Pt B) B (fun x => h (x + c)) := by
  funext x
  simp only [pullD, pull, jacW_add_const (fun y => lin B y) c x, jacW_lin]

/-- A vectorized real symmetric-tensor field. -/
noncomputable def vecF (H : (W n) → Matrix (Idx n) (Idx n) ℝ) :
    (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  fun x i => ((H x (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)

theorem Pt_vec (B H : Matrix (Idx n) (Idx n) ℝ) :
    Pt B *ᵥ (fun i => ((H (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)) =
      fun i => (((Bᵀ * H * B) (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ) := by
  funext i
  have := pull_tensor B (fun _ => H) 0 (eP.symm i)
  simp only [Equiv.apply_symm_apply] at this
  simpa [pull] using this

/-- **The pullback of a tensor field is the tensor pullback** `(Dφ)ᵀ H(φ ·) Dφ`. -/
theorem pullT_vecF (φ : (W n) → (W n)) (H : (W n) → Matrix (Idx n) (Idx n) ℝ) :
    pullT φ (vecF H) = vecF fun x => (jacW φ x)ᵀ * H (φ x) * jacW φ x := by
  funext x
  exact Pt_vec (jacW φ x) (H (φ x))

theorem constField_eq_vecF (G : Matrix (Idx n) (Idx n) ℝ) :
    constField G = vecF (n := n) fun _ => G := rfl

theorem pullT_add (φ : (W n) → (W n)) (h g : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pullT φ (h + g) = pullT φ h + pullT φ g := by
  funext x; simp [pullD, Matrix.mulVec_add]

theorem pullT_smul (φ : (W n) → (W n)) (r : ℝ) (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pullT φ (r • h) = r • pullT φ h := by
  funext x
  simp only [pullD, Pi.smul_apply]
  rw [← Matrix.mulVec_smul]

/-- The pullback as a real-linear map of fields. -/
noncomputable def pullTL (φ : (W n) → (W n)) :
    ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) →ₗ[ℝ]
      ((W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) where
  toFun := pullT φ
  map_add' := pullT_add φ
  map_smul' := pullT_smul φ

/-! ## The Lie derivative of a tensor field along a vector field, in a chart -/

/-- The partial derivative `∂_c` of a field. -/
noncomputable def pd {m : ℕ} (f : (W n) → Fin m → ℂ) (c : Idx n) (x : W n) : Fin m → ℂ :=
  fderiv ℝ f x (EuclideanSpace.single c 1)

/-- **The Lie derivative** `(ℒ_X H)_{ab} = X^c ∂_c H_{ab} + H_{cb} ∂_a X^c + H_{ac} ∂_b X^c` of a
vectorized tensor field along a vector field, in the coordinates of a chart. -/
noncomputable def lieT (X : (W n) → Fin (Fintype.card (Idx n)) → ℂ)
    (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ :=
  fun x p => ∑ c, X x (eι c) * pd h c x p +
    ∑ c, h x (eP (c, (eP.symm p).2)) * pd X (eP.symm p).1 x (eι c) +
    ∑ c, h x (eP ((eP.symm p).1, c)) * pd X (eP.symm p).2 x (eι c)

/-- Lowering the index of a vector field with a constant comparison `G`. -/
noncomputable def lowerM (G : Matrix (Idx n) (Idx n) ℝ) :
    Matrix (Fin (Fintype.card (Idx n))) (Fin (Fintype.card (Idx n))) ℂ :=
  fun i j => ((G (eι.symm i) (eι.symm j) : ℝ) : ℂ)

/-- **On the constant comparison the Lie derivative is the infinitesimal relabelling**
`∂_a ζ_b + ∂_b ζ_a` of the lowered field `ζ = G X`. -/
theorem lieT_const (G : Matrix (Idx n) (Idx n) ℝ) (hG : Gᵀ = G)
    {X : (W n) → Fin (Fintype.card (Idx n)) → ℂ} (hX : Differentiable ℝ X) :
    lieT X (constField G) = relabOp fun x => lowerM G *ᵥ X x := by
  have hc : ∀ c x, pd (constField (n := n) G) c x = 0 := by
    intro c x
    have : constField (n := n) G = fun _ => constField G 0 := rfl
    rw [pd, this, fderiv_fun_const]; rfl
  have hl : ∀ x v, fderiv ℝ (fun x => lowerM G *ᵥ X x) x v = lowerM G *ᵥ fderiv ℝ X x v := by
    intro x v
    have : HasFDerivAt (fun x => lowerM G *ᵥ X x)
        (((Matrix.mulVecLin (lowerM G)).restrictScalars ℝ).toContinuousLinearMap.comp
          (fderiv ℝ X x)) x :=
      (((Matrix.mulVecLin (lowerM G)).restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt).comp x
        (hX x).hasFDerivAt
    rw [this.fderiv]; rfl
  funext x p
  simp only [lieT, hc, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  simp only [relabOp, hl, Matrix.mulVec, dotProduct, lowerM, pd, constField, Equiv.symm_apply_apply]
  congr 1
  · rw [← Equiv.sum_comp eι]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.symm_apply_apply]
    have e : G c (eP.symm p).2 = G (eP.symm p).2 c := by
      simpa using congrFun (congrFun hG (eP.symm p).2) c
    rw [e]
  · rw [← Equiv.sum_comp eι]
    simp only [Equiv.symm_apply_apply]

end QEG.PaperI.Hann
