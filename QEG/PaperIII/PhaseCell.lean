module

public import Mathlib

/-!
# Paper III, Lemmas 6.4, 6.6 and 6.7: the gluing expectation and the coherent-frame contraction

`W = ℂ²` is the closed-cell boundary pair, regarded as a real space; `G = U(2)` acts by
conjugation on real-linear operators.

* `gluing_quarter` (Lemma 6.4, Thm. 6.6): any real-linear map `Γ` on operators that is invariant
  under unitary conjugation and fixes the unitarily invariant operators sends every real phase
  projector `P_ξ` to `I/4`. The proof is a certificate: `U(2)` is transitive on unit vectors, and
  the four images of `P_{e₁}` under `1, i, swap, i·swap` add up to the identity.
* `frame_contraction` (Lemma 6.7): for a unitarily invariant measure of total mass `π` carried by
  the unit sphere of `ℂ²`, the frame operator `∫ |ψ⟩⟨ψ|` is `(π/2) I`, with trace `π`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace QEG.PaperIII.Phase

/-- The boundary pair `ℂ²`. -/
abbrev W := Fin 2 → ℂ

/-- Real inner product `Re ⟨ξ, v⟩`. -/
noncomputable def rinner (ξ v : W) : ℝ := (star ξ ⬝ᵥ v).re

/-- The real orthogonal projector onto the real line `ℝξ`. -/
noncomputable def proj (ξ : W) : W →ₗ[ℝ] W where
  toFun v := rinner ξ v • ξ
  map_add' v w := by simp only [rinner, dotProduct_add, Complex.add_re, add_smul]
  map_smul' r v := by
    simp only [rinner, RingHom.id_apply, smul_smul]
    congr 1
    rw [dotProduct_smul]
    simp [dotProduct, Fin.sum_univ_two]
    ring

/-- Conjugation of a real-linear operator by a unitary. -/
noncomputable def conjU (U : Matrix (Fin 2) (Fin 2) ℂ) (A : W →ₗ[ℝ] W) : W →ₗ[ℝ] W :=
  (U.mulVecLin.restrictScalars ℝ) ∘ₗ A ∘ₗ ((star U).mulVecLin.restrictScalars ℝ)

theorem conjU_proj (U : Matrix (Fin 2) (Fin 2) ℂ) (ξ : W) :
    conjU U (proj ξ) = proj (U *ᵥ ξ) := by
  refine LinearMap.ext fun v => ?_
  simp only [conjU, proj, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    mulVecLin_apply, LinearMap.coe_mk, AddHom.coe_mk, rinner]
  rw [mulVec_smul]
  congr 2
  rw [dotProduct_mulVec, star_mulVec, star_eq_conjTranspose]

theorem conjU_id (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    conjU U LinearMap.id = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp only [conjU, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    mulVecLin_apply, LinearMap.id_apply, mulVec_mulVec]
  rw [show U * star U = 1 from hU.2, one_mulVec]

/-- `e₁`. -/
def e1 : W := ![1, 0]

/-- `U(2)` is transitive on unit vectors: the matrix with first column `ξ`. -/
noncomputable def frameOf (ξ : W) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![ξ 0, -star (ξ 1); ξ 1, star (ξ 0)]

theorem frameOf_unitary (ξ : W) (hξ : star ξ ⬝ᵥ ξ = 1) : frameOf ξ ∈ unitaryGroup (Fin 2) ℂ := by
  have h : star (ξ 0) * ξ 0 + star (ξ 1) * ξ 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hξ
  rw [mem_unitaryGroup_iff]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [star_apply, frameOf, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_fin_one]
  simp only [Complex.star_def] at h ⊢
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, map_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_neg, neg_mul, neg_neg, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_eq, one_apply_ne] <;>
    first | ring1 | linear_combination h

theorem frameOf_e1 (ξ : W) : frameOf ξ *ᵥ e1 = ξ := by
  funext i
  fin_cases i <;> simp [frameOf, e1, mulVec, dotProduct, Fin.sum_univ_two]

/-- The swap of the two complex coordinates. -/
def swapU : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

theorem unitary_check (U : Matrix (Fin 2) (Fin 2) ℂ) (h : U * star U = 1) :
    U ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]; exact h

theorem scalarI_unitary :
    (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ unitaryGroup (Fin 2) ℂ := by
  apply unitary_check
  rw [star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul]
  simp [Complex.conj_I]

theorem swapU_unitary : swapU ∈ unitaryGroup (Fin 2) ℂ := by
  apply unitary_check
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [swapU, star_apply]

theorem iswap_unitary : (Complex.I • swapU) ∈ unitaryGroup (Fin 2) ℂ := by
  apply unitary_check
  rw [star_smul, smul_mul_smul_comm, (mem_unitaryGroup_iff.mp swapU_unitary)]
  simp [Complex.conj_I]

theorem swap_e1 : swapU *ᵥ e1 = ![0, 1] := by
  funext i; fin_cases i <;> simp [swapU, e1, mulVec, dotProduct, Fin.sum_univ_two]

theorem iswap_e1 : (Complex.I • swapU) *ᵥ e1 = ![0, Complex.I] := by
  rw [smul_mulVec, swap_e1]; funext i; fin_cases i <;> simp

/-- The four images of `P_{e₁}` resolve the identity of `W_ℝ ≃ ℝ⁴`. -/
theorem four_projectors :
    proj e1 + proj (Complex.I • e1) + proj (swapU *ᵥ e1) + proj ((Complex.I • swapU) *ᵥ e1) =
      LinearMap.id := by
  rw [swap_e1, iswap_e1]
  refine LinearMap.ext fun v => ?_
  funext k
  fin_cases k <;>
    simp [proj, rinner, e1, dotProduct, Fin.sum_univ_two]

/-- The gluing expectation sends every real phase projector to `I/4`. -/
theorem gluing_quarter (Γ : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W))
    (hinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, ∀ A, Γ (conjU U A) = Γ A)
    (hfix : ∀ X, (∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) → Γ X = X)
    (ξ : W) (hξ : star ξ ⬝ᵥ ξ = 1) :
    Γ (proj ξ) = (1 / 4 : ℝ) • LinearMap.id := by
  have h1 : Γ (proj ξ) = Γ (proj e1) := by
    rw [← frameOf_e1 ξ, ← conjU_proj, hinv _ (frameOf_unitary ξ hξ)]
  have hid : Γ LinearMap.id = LinearMap.id := hfix _ (fun U hU => conjU_id U hU)
  have hI : Γ (proj (Complex.I • e1)) = Γ (proj e1) := by
    rw [show Complex.I • e1 = (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ e1 by
      rw [smul_mulVec, one_mulVec], ← conjU_proj, hinv _ scalarI_unitary]
  have hS : Γ (proj (swapU *ᵥ e1)) = Γ (proj e1) := by
    rw [← conjU_proj, hinv _ swapU_unitary]
  have hIS : Γ (proj ((Complex.I • swapU) *ᵥ e1)) = Γ (proj e1) := by
    rw [← conjU_proj, hinv _ iswap_unitary]
  have key : (LinearMap.id : W →ₗ[ℝ] W) = (4 : ℝ) • Γ (proj e1) := by
    rw [← hid, ← four_projectors, map_add, map_add, map_add, hI, hS, hIS]
    module
  rw [h1, key, smul_smul]
  norm_num

/-- The carrier-to-phase quarter response `N_g = ℓ_g Γ(P_ξ) b_g = 1/4` (Thm. 6.6). -/
theorem carrier_quarter (Γ : (W →ₗ[ℝ] W) →ₗ[ℝ] (W →ₗ[ℝ] W))
    (hinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, ∀ A, Γ (conjU U A) = Γ A)
    (hfix : ∀ X, (∀ U ∈ unitaryGroup (Fin 2) ℂ, conjU U X = X) → Γ X = X)
    (ξ : W) (hξ : star ξ ⬝ᵥ ξ = 1) (ℓ : W →ₗ[ℝ] ℝ) (b : W) (hℓb : ℓ b = 1) :
    ℓ (Γ (proj ξ) b) = 1 / 4 := by
  rw [gluing_quarter Γ hinv hfix ξ hξ, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hℓb,
    smul_eq_mul, mul_one]

/-! ## The coherent-frame contraction -/

section Frame

variable {μ : Measure W}

theorem frame_integral_invariant (hinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, μ.map (U *ᵥ ·) = μ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) (f : W → ℂ)
    (hf : Continuous f) : ∫ ψ, f (U *ᵥ ψ) ∂μ = ∫ ψ, f ψ ∂μ := by
  have hg : Continuous fun ψ : W => U *ᵥ ψ := by fun_prop
  rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable, hinv U hU]

theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem frame_integrable [IsFiniteMeasure μ] (hsph : ∀ᵐ ψ ∂μ, star ψ ⬝ᵥ ψ = 1) (i j : Fin 2) :
    Integrable (fun ψ : W => ψ i * star (ψ j)) μ := by
  refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 ?_
  filter_upwards [hsph] with ψ hψ
  have hn : ∀ k, ‖ψ k‖ ≤ 1 := by
    intro k
    have h2 : ∑ j, ‖ψ j‖ ^ 2 = 1 := by
      have := congrArg Complex.re hψ
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul_self,
        Complex.one_re] at this
      exact this
    have hk : ‖ψ k‖ ^ 2 ≤ 1 := by
      rw [← h2]
      exact Finset.single_le_sum (f := fun j => ‖ψ j‖ ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ k)
    nlinarith [norm_nonneg (ψ k)]
  rw [norm_mul, norm_star]
  calc ‖ψ i‖ * ‖ψ j‖ ≤ 1 * 1 := mul_le_mul (hn i) (hn j) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The frame operator `∫ |ψ⟩⟨ψ| dμ_FS` of a unitarily invariant measure of mass `π` on the
unit sphere is `(π/2) I`. -/
theorem frame_contraction [IsFiniteMeasure μ] (hmass : μ.real Set.univ = Real.pi)
    (hsph : ∀ᵐ ψ ∂μ, star ψ ⬝ᵥ ψ = 1)
    (hinv : ∀ U ∈ unitaryGroup (Fin 2) ℂ, μ.map (U *ᵥ ·) = μ) :
    ∫ ψ, ψ 0 * star (ψ 0) ∂μ = (Real.pi / 2 : ℝ) ∧ ∫ ψ, ψ 1 * star (ψ 1) ∂μ = (Real.pi / 2 : ℝ) ∧
    ∫ ψ, ψ 0 * star (ψ 1) ∂μ = 0 ∧ ∫ ψ, ψ 1 * star (ψ 0) ∂μ = 0 := by
  -- the reflection `diag(1, -1)`
  set R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hR : R ∈ unitaryGroup (Fin 2) ℂ := by
    apply unitary_check
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [R, star_apply]
  have hRψ : ∀ ψ : W, R *ᵥ ψ = ![ψ 0, -ψ 1] := by
    intro ψ; funext i; fin_cases i <;> simp [R, mulVec, dotProduct, Fin.sum_univ_two]
  have hSψ : ∀ ψ : W, swapU *ᵥ ψ = ![ψ 1, ψ 0] := by
    intro ψ; funext i; fin_cases i <;> simp [swapU, mulVec, dotProduct, Fin.sum_univ_two]
  have h01 : ∫ ψ, ψ 0 * star (ψ 1) ∂μ = 0 := by
    have h := frame_integral_invariant hinv R hR (fun ψ => ψ 0 * star (ψ 1)) (by fun_prop)
    simp only [hRψ, Matrix.cons_val_zero, Matrix.cons_val_one, star_neg,
      mul_neg, integral_neg] at h
    linear_combination -h / 2
  have h10 : ∫ ψ, ψ 1 * star (ψ 0) ∂μ = 0 := by
    have h := frame_integral_invariant hinv R hR (fun ψ => ψ 1 * star (ψ 0)) (by fun_prop)
    simp only [hRψ, Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul,
      integral_neg] at h
    linear_combination -h / 2
  have hdiag : ∫ ψ, ψ 0 * star (ψ 0) ∂μ = ∫ ψ, ψ 1 * star (ψ 1) ∂μ := by
    have h := frame_integral_invariant hinv swapU swapU_unitary
      (fun ψ => ψ 0 * star (ψ 0)) (by fun_prop)
    simp only [hSψ, Matrix.cons_val_zero] at h
    exact h.symm
  have htr : ∫ ψ, ψ 0 * star (ψ 0) ∂μ + ∫ ψ, ψ 1 * star (ψ 1) ∂μ = (Real.pi : ℂ) := by
    rw [← integral_add (frame_integrable hsph 0 0) (frame_integrable hsph 1 1)]
    rw [integral_congr_ae (g := fun _ => (1 : ℂ)) (by
      filter_upwards [hsph] with ψ hψ
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at hψ
      rw [mul_comm (ψ 0), mul_comm (ψ 1)]; exact hψ)]
    rw [integral_const, hmass, Complex.real_smul, mul_one]
  refine ⟨?_, ?_, h01, h10⟩
  · rw [← hdiag] at htr; push_cast; linear_combination htr / 2
  · rw [hdiag] at htr; push_cast; linear_combination htr / 2

end Frame

end QEG.PaperIII.Phase
