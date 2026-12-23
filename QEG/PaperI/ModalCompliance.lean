module

public import QEG.PaperI.NewtonHooke

/-!
# Paper I, Theorem «Carrier Newton–Hooke normal form» (l. 2779): the dressed response and the modal compliance

* `dressed_response`: a full Hessian related to the block by an invertible dressing `𝕂 = F K` has the response
  `𝕂⁻¹ = K⁻¹ F⁻¹`, the block's response dressed (item (i); the free pole is unchanged, `dressing_kernel`);
* `modal_compliance`: when the modal block is invariant under the full Hessian, the modal restriction of the
  compliance `ℂ = 𝕂⁻¹` is the inverse of the modal restriction of `𝕂`; with the modal stiffness `K = −π 𝕂 ι`, the
  restriction of `ℂ` is `−C`, `C = K⁻¹` (item (iii)).
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

/-- **The dressed source-to-response map.** -/
theorem dressed_response {n : Type*} [Fintype n] [DecidableEq n] (K F : Matrix n n ℝ) (hK : IsUnit K.det)
    (hF : IsUnit F.det) (J : n → ℝ) : (F * K)⁻¹ *ᵥ J = K⁻¹ *ᵥ (F⁻¹ *ᵥ J) ∧ (F * K) *ᵥ ((F * K)⁻¹ *ᵥ J) = J := by
  have hFK : IsUnit (F * K).det := by rw [det_mul]; exact hF.mul hK
  refine ⟨by rw [Matrix.mul_inv_rev, mulVec_mulVec], ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ hFK, one_mulVec]

theorem modal_mul {N n : Type*} [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n]
    (Kf : Matrix N N ℝ) (hK : IsUnit Kf.det) (ι : Matrix N n ℝ) (π : Matrix n N ℝ) (hπι : π * ι = 1)
    (hinv : Kf * (ι * π) = (ι * π) * Kf) : (π * Kf * ι) * (π * Kf⁻¹ * ι) = 1 := by
  have hinv' : (ι * π) * Kf⁻¹ = Kf⁻¹ * (ι * π) := by
    calc (ι * π) * Kf⁻¹ = Kf⁻¹ * (Kf * (ι * π)) * Kf⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hK, Matrix.one_mul]
      _ = Kf⁻¹ * ((ι * π) * Kf) * Kf⁻¹ := by rw [hinv]
      _ = Kf⁻¹ * (ι * π) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hK, Matrix.mul_one]
  calc (π * Kf * ι) * (π * Kf⁻¹ * ι) = π * (Kf * ((ι * π) * Kf⁻¹)) * ι := by simp only [Matrix.mul_assoc]
    _ = π * (Kf * (Kf⁻¹ * (ι * π))) * ι := by rw [hinv']
    _ = π * ι * (π * ι) := by rw [← Matrix.mul_assoc Kf, mul_nonsing_inv _ hK, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hπι, Matrix.one_mul]

/-- **The modal restriction of the compliance is the inverse of the modal restriction of the Hessian**, for a modal
block (`ι` its inclusion, `π` its projection, `π ι = 1`; sources enter through `ι`, with `ι = πᵀ` in an orthonormal
modal frame) invariant under the full Hessian. The invariance `hinv` is what «modal restriction» means, a summand of the
complete reduction; on the chain it holds by rotation invariance and the isotypic decomposition (`modal_block_diagonal`,
`source_pairing_block_diagonal`, `isotypic_commutant`). -/
theorem modal_compliance {N n : Type*} [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n]
    (Kf : Matrix N N ℝ) (hK : IsUnit Kf.det) (ι : Matrix N n ℝ) (π : Matrix n N ℝ) (hπι : π * ι = 1)
    (hinv : Kf * (ι * π) = (ι * π) * Kf) : π * Kf⁻¹ * ι = (π * Kf * ι)⁻¹ :=
  (Matrix.inv_eq_right_inv (modal_mul Kf hK ι π hπι hinv)).symm

/-- **`−C` is the modal restriction of `ℂ = 𝕂⁻¹`** (item (iii)): the full carrier obeys `𝕂 h = −J` (l. 2075-2081) and
the oriented modal representative `K u = J`, so the modal stiffness is `K = −π 𝕂 ι`, and the modal restriction of the
compliance is `−K⁻¹`. -/
theorem modal_restriction_neg {N n : Type*} [Fintype N] [DecidableEq N] [Fintype n] [DecidableEq n]
    (Kf : Matrix N N ℝ) (hK : IsUnit Kf.det) (ι : Matrix N n ℝ) (π : Matrix n N ℝ) (hπι : π * ι = 1)
    (hinv : Kf * (ι * π) = (ι * π) * Kf) (K : Matrix n n ℝ) (hmod : K = -(π * Kf * ι)) :
    π * Kf⁻¹ * ι = -K⁻¹ := by
  have h1 := modal_mul Kf hK ι π hπι hinv
  have h2 : K * -(π * Kf⁻¹ * ι) = 1 := by rw [hmod, neg_mul_neg]; exact h1
  rw [Matrix.inv_eq_right_inv h2, neg_neg]

end QEG.PaperI
