module

public import QEG.PaperIV.Carrier
public import QEG.PaperIV.ChargedJet
public import QEG.PaperIV.EnergyReduction
public import QEG.PaperIV.MatrixFunctions
public import QEG.PaperIV.Scalar
public import QEG.PaperIV.ThermalChannel
public import QEG.PaperV.Admissibility
public import QEG.PaperV.SupplementII
public import QEG.Principle.GlobalSubstrate

/-!
# Hessian chains: the carrier Hessian consumers instantiated at the one substrate

`QEG.Principle.LaterChains` supplies the symmetric Hessian of a physical response of the one
substrate (`qeg_metric`). This file instantiates, as Lean theorems, the lemmas of Papers IV and V
that consume a symmetric Hessian: the Schur elimination and quartic feedback, the pencil slope, the
single elimination of the returned cochain, the feedback sign on the stable branch, the determinant
factorization and the Feshbach reconstruction, the sourced-energy minimum, the two-source
interaction, `det exp = exp tr`, and the symmetry of the Feshbach complement. Each statement takes
only the hypotheses of `qeg_metric` (a physical response of the pair grade vanishing at zero) plus
the side conditions that belong to the physics (invertibility, stability).
-/

@[expose] public section

open QEG.Readings Matrix

namespace QEG.Principle

/-- A symmetric `ℚ`-bilinear form on `ℚ^κ` with real values is a real symmetric matrix. -/
theorem form_matrix_idx {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : (κ → ℚ) →ₗ[ℚ] (κ → ℚ) →ₗ[ℚ] ℝ) (hsym : ∀ u v, B u v = B v u) :
    ∃ A : Matrix κ κ ℝ, Aᵀ = A ∧
      ∀ v, B v v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ)) := by
  set e : κ → (κ → ℚ) := fun i => fun j => if i = j then 1 else 0
  refine ⟨Matrix.of fun i j => B (e i) (e j), ?_, fun v => ?_⟩
  · ext i j; simp only [transpose_apply, Matrix.of_apply]; exact hsym _ _
  · have hv : v = ∑ i, v i • e i := pi_eq_sum_univ v
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Rat.smul_def,
      dotProduct, mulVec, Finset.mul_sum, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The inverse of a symmetric block is symmetric. -/
theorem symm_inverse {n : Type*} [Fintype n] [DecidableEq n] {C S : Matrix n n ℝ} (hC : Cᵀ = C)
    (hCS : C * S = 1) : Sᵀ = S := by
  have hSC : S * C = 1 := mul_eq_one_comm.mp hCS
  have h1 : Sᵀ * C = 1 := by rw [← hC, ← transpose_mul, hCS, transpose_one]
  calc Sᵀ = Sᵀ * (C * S) := by rw [hCS, Matrix.mul_one]
    _ = (Sᵀ * C) * S := by rw [Matrix.mul_assoc]
    _ = S := by rw [h1, Matrix.one_mul]

section Hessian

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℝ} {ρ : Type} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type} {rev : Equiv.Perm Γ}
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **The carrier Hessian on a retained–eliminated split.** For increments `ℚ^(α ⊕ β)` of the one
substrate, a physical response vanishing at zero and of the pair grade is the quadratic form of a
real symmetric matrix `A`, whose blocks `A_xx`, `A_xy`, `A_yy` satisfy `A_yyᵀ = A_yy` and
`A_xyᵀ = A_yx`. -/
theorem qeg_hessian_blocks {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (n : ℕ) (F : (α ⊕ β → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (α ⊕ β → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (α ⊕ β → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix (α ⊕ β) (α ⊕ β) ℝ, Aᵀ = A ∧
      (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      A.toBlocks₂₂ᵀ = A.toBlocks₂₂ ∧ A.toBlocks₁₂ᵀ = A.toBlocks₂₁ ∧ A.toBlocks₁₁ᵀ = A.toBlocks₁₁ := by
  obtain ⟨B, ⟨hsym, hB⟩, -⟩ := qeg_metric (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
    (Hp := Hp) n F hF h0 h3
  obtain ⟨A, hA, hAB⟩ := form_matrix_idx B hsym
  refine ⟨A, hA, fun v => by rw [hB, hAB], ?_, ?_, ?_⟩
  · ext i j; simp only [transpose_apply, toBlocks₂₂]; exact congrFun (congrFun hA _) _
  · ext i j; simp only [transpose_apply, toBlocks₁₂, toBlocks₂₁]; exact congrFun (congrFun hA _) _
  · ext i j; simp only [transpose_apply, toBlocks₁₁]; exact congrFun (congrFun hA _) _

/-- **Reduction of the energy selected by the principle** (Paper IV, Thm. `thm:qegIVv32reduction`):
on the symmetric Hessian of the one substrate, with `S = A_yy⁻¹`, the Schur elimination, the
quartic feedback `−⅛⟨r, Sr⟩`, the pencil slope and the single elimination of the returned cochain
hold, and `S` is symmetric. -/
theorem qeg_energy_reduction {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (n : ℕ) (F : (α ⊕ β → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (α ⊕ β → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (α ⊕ β → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix (α ⊕ β) (α ⊕ β) ℝ,
      (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      ∀ S : Matrix β β ℝ, A.toBlocks₂₂ * S = 1 →
        Sᵀ = S ∧
        (∀ (x : α → ℝ) (z : β → ℝ),
          x ⬝ᵥ (A.toBlocks₁₁ *ᵥ x) +
              2 * (x ⬝ᵥ (A.toBlocks₁₂ *ᵥ (-(S *ᵥ (A.toBlocks₁₂ᵀ *ᵥ x)) + z))) +
              (-(S *ᵥ (A.toBlocks₁₂ᵀ *ᵥ x)) + z) ⬝ᵥ
                (A.toBlocks₂₂ *ᵥ (-(S *ᵥ (A.toBlocks₁₂ᵀ *ᵥ x)) + z)) =
            x ⬝ᵥ ((A.toBlocks₁₁ - A.toBlocks₁₂ * S * A.toBlocks₁₂ᵀ) *ᵥ x) +
              z ⬝ᵥ (A.toBlocks₂₂ *ᵥ z)) ∧
        (∀ r : β → ℝ,
          1 / 2 * ((-(1 / 2 : ℝ) • (S *ᵥ r)) ⬝ᵥ (A.toBlocks₂₂ *ᵥ (-(1 / 2 : ℝ) • (S *ᵥ r)))) +
              1 / 2 * (r ⬝ᵥ (-(1 / 2 : ℝ) • (S *ᵥ r))) = -(1 / 8) * (r ⬝ᵥ (S *ᵥ r))) ∧
        (∀ (Mxx : Matrix α α ℝ) (Mxy : Matrix α β ℝ) (Myy : Matrix β β ℝ),
          -Mxx + Mxy * (S * A.toBlocks₁₂ᵀ) + A.toBlocks₁₂ * S * Mxyᵀ -
              A.toBlocks₁₂ * S * Myy * (S * A.toBlocks₁₂ᵀ) =
            -(Mxx + Mxy * (-(S * A.toBlocks₁₂ᵀ)) + (-(S * A.toBlocks₁₂ᵀ))ᵀ * Mxyᵀ +
              (-(S * A.toBlocks₁₂ᵀ))ᵀ * Myy * (-(S * A.toBlocks₁₂ᵀ)))) ∧
        (∀ {p : Type} [Fintype p] (J : Matrix α p ℝ) (u : p → ℝ),
          (J *ᵥ u) ⬝ᵥ (A.toBlocks₁₁ *ᵥ (J *ᵥ u)) +
              2 * ((J *ᵥ u) ⬝ᵥ (A.toBlocks₁₂ *ᵥ (-(S *ᵥ (A.toBlocks₁₂ᵀ *ᵥ (J *ᵥ u)))))) +
              (-(S *ᵥ (A.toBlocks₁₂ᵀ *ᵥ (J *ᵥ u)))) ⬝ᵥ
                (A.toBlocks₂₂ *ᵥ (-(S *ᵥ (A.toBlocks₁₂ᵀ *ᵥ (J *ᵥ u))))) =
            u ⬝ᵥ ((Jᵀ * (A.toBlocks₁₁ - A.toBlocks₁₂ * S * A.toBlocks₁₂ᵀ) * J) *ᵥ u)) := by
  obtain ⟨A, -, hF', hyy, -, -⟩ := qeg_hessian_blocks (ι := ι) (k := k) (ρ := ρ) (ψ := ψ)
    (rev := rev) (Hp := Hp) n F hF h0 h3
  refine ⟨A, hF', fun S hS => ⟨symm_inverse hyy hS, fun x z => ?_, fun r => ?_, fun Mxx Mxy Myy => ?_,
    fun J u => ?_⟩⟩
  · exact QEG.PaperIV.EnergyReduction.complete_square _ _ _ S hyy hS x z
  · exact QEG.PaperIV.EnergyReduction.quartic_feedback _ S hS r
  · exact QEG.PaperIV.EnergyReduction.pencil_slope _ S Mxx Mxy Myy (symm_inverse hyy hS)
  · exact QEG.PaperIV.ThermalChannel.single_elimination _ _ _ S hyy hS J u

/-- **Sign of the feedback on the stable carrier** (Paper IV, Thm. `thm:qegIVv46oneActionJet`(i)):
when the eliminated block of the symmetric Hessian of the one substrate is positive definite
(stable branch), the feedback `−⅛⟨r, A_yy⁻¹r⟩` is nonpositive and vanishes only for `r = 0`. -/
theorem qeg_feedback_sign {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (n : ℕ) (F : (α ⊕ β → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (α ⊕ β → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (α ⊕ β → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix (α ⊕ β) (α ⊕ β) ℝ,
      (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      (A.toBlocks₂₂.PosDef → ∀ r : β → ℝ, -(1 / 8) * (r ⬝ᵥ (A.toBlocks₂₂⁻¹ *ᵥ r)) ≤ 0 ∧
        (-(1 / 8) * (r ⬝ᵥ (A.toBlocks₂₂⁻¹ *ᵥ r)) = 0 ↔ r = 0)) := by
  obtain ⟨A, -, hF', -, -, -⟩ := qeg_hessian_blocks (ι := ι) (k := k) (ρ := ρ) (ψ := ψ)
    (rev := rev) (Hp := Hp) n F hF h0 h3
  exact ⟨A, hF', fun hP r => QEG.PaperIV.ChargedJet.feedback_sign hP r⟩

/-- **Determinant factorization and Feshbach reconstruction for the carrier of the one substrate**
(Supp. Thm. `thm:qegIVv38dynamicScalarSchur`, Supp. Thm. `thm:qeguvdynamicalresolutionquotient`):
with `A_yy` and its Schur complement invertible, `det A = det A_yy · det(A_xx − A_xy A_yy⁻¹ A_yx)`
and the retained block of `A⁻¹` is the inverse of the Schur–Feshbach operator. -/
theorem qeg_feshbach {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (n : ℕ) (F : (α ⊕ β → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (α ⊕ β → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (α ⊕ β → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix (α ⊕ β) (α ⊕ β) ℝ,
      (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      ∀ [Invertible A.toBlocks₂₂],
        (fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂).det =
          A.toBlocks₂₂.det *
            (A.toBlocks₁₁ - A.toBlocks₁₂ * ⅟A.toBlocks₂₂ * A.toBlocks₂₁).det ∧
        ∀ [Invertible (A.toBlocks₁₁ - A.toBlocks₁₂ * ⅟A.toBlocks₂₂ * A.toBlocks₂₁)]
          [Invertible (fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂)],
          (⅟(fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂)).toBlocks₁₁ =
            ⅟(A.toBlocks₁₁ - A.toBlocks₁₂ * ⅟A.toBlocks₂₂ * A.toBlocks₂₁) := by
  obtain ⟨A, -, hF', -, -, -⟩ := qeg_hessian_blocks (ι := ι) (k := k) (ρ := ρ) (ψ := ψ)
    (rev := rev) (Hp := Hp) n F hF h0 h3
  refine ⟨A, hF', fun {_} => ⟨?_, fun {_ _} => ?_⟩⟩
  · exact det_fromBlocks₂₂ _ _ _ _
  · exact QEG.PaperV.Admissibility.feshbach_retained _ _ _ _

end Hessian

section HessianIdx

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℝ} {ρ : Type} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E} {Γ : Type} {rev : Equiv.Perm Γ}
  {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **The carrier Hessian on any finite index set** (`qeg_hessian_matrix` for `ℚ^κ`). -/
theorem qeg_hessian_idx {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (F : (κ → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (κ → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (κ → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix κ κ ℝ, Aᵀ = A ∧
      ∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ)) := by
  obtain ⟨B, ⟨hsym, hB⟩, -⟩ := qeg_metric (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
    (Hp := Hp) n F hF h0 h3
  obtain ⟨A, hA, hAB⟩ := form_matrix_idx B hsym
  exact ⟨A, hA, fun v => by rw [hB, hAB]⟩

/-- **Responses of the carrier selected by the principle** (Paper IV, Sections 3, 8, 9; Supp.):
on the symmetric Hessian `A` of the one substrate, the sourced energy completes to its square and
the minimum `−½⟨J, A⁻¹J⟩`; two sources interact through `−⟨J₁, A⁻¹J₂⟩`; the Riesz frame splits the
sourced energy; the determinant of the exponential is the exponential of the trace; and a Feshbach
complement of `A` with a symmetric fast block is symmetric. -/
theorem qeg_carrier_responses {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (F : (κ → ℚ) → ℝ)
    (hF : Physical (stageMap (sInc ι (κ → ℚ) k ρ ψ rev Hp).proj
      ((qegSubstrate ι (κ → ℚ) k ρ ψ rev Hp).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ A : Matrix κ κ ℝ, (∀ v, F v = (fun i => (v i : ℝ)) ⬝ᵥ (A *ᵥ fun i => (v i : ℝ))) ∧
      (IsUnit A.det → ∀ J φ : κ → ℝ,
        (1 / 2 : ℝ) * (φ ⬝ᵥ A *ᵥ φ) - J ⬝ᵥ φ =
          (1 / 2 : ℝ) * ((φ - A⁻¹ *ᵥ J) ⬝ᵥ A *ᵥ (φ - A⁻¹ *ᵥ J)) - (1 / 2 : ℝ) * (J ⬝ᵥ A⁻¹ *ᵥ J)) ∧
      (∀ J₁ J₂ : κ → ℝ,
        -(1 / 2 : ℝ) * ((J₁ + J₂) ⬝ᵥ A⁻¹ *ᵥ (J₁ + J₂)) - (-(1 / 2 : ℝ) * (J₁ ⬝ᵥ A⁻¹ *ᵥ J₁)) -
          (-(1 / 2 : ℝ) * (J₂ ⬝ᵥ A⁻¹ *ᵥ J₂)) = -(J₁ ⬝ᵥ A⁻¹ *ᵥ J₂)) ∧
      (NormedSpace.exp A).det = Real.exp A.trace ∧
      (∀ {p : Type} [Fintype p] [DecidableEq p] (B : Matrix κ p ℝ) (D : Matrix p p ℝ), Dᵀ = D →
        (A - B * D⁻¹ * Bᵀ)ᵀ = A - B * D⁻¹ * Bᵀ) := by
  obtain ⟨A, hA, hF'⟩ := qeg_hessian_idx (ι := ι) (k := k) (ρ := ρ) (ψ := ψ) (rev := rev)
    (Hp := Hp) n F hF h0 h3
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hA]
  exact ⟨A, hF', fun hU J φ => QEG.PaperIV.source_energy A hA hU J φ,
    fun J₁ J₂ => QEG.PaperIV.cross_energy A hA J₁ J₂,
    QEG.PaperIV.det_exp_symm A hH,
    fun B D hD => QEG.PaperV.feshbach_symmetric A B D hA hD⟩

end HessianIdx

end QEG.Principle
