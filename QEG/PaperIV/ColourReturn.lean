module

public import Mathlib
public import QEG.PaperIV.SpectralCalculus

/-!
# Paper IV, Theorem 11.3 and Lemma 11.4: the compact dual and the compact return

* `bracket_closure`: the brackets of `𝔨 = 𝔰𝔬(3)` and `i𝔭 = i Sym₀(3)` close as in the compact dual:
  `[A, iS] = i[A,S]` with `[A,S] ∈ Sym₀`, and `[iS, iS'] = −[S,S']` with `[S,S'] ∈ 𝔰𝔬(3)`.
* `compactReturn_unitary`: for `R` orthogonal and `P` symmetric, `Φ_c = R exp(i (log P)_TF)` is
  unitary (the exponent is skew-Hermitian), and the exponent is traceless; with Jacobi's formula
  `det e^X = e^{tr X}` (cited) `det Φ_c = det R = 1`, so `Φ_c ∈ SU(3)`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.ColourReturn

/-- Brackets of the Cartan decomposition. -/
theorem bracket_closure (A A' S S' : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ = -A) (hA' : A'ᵀ = -A')
    (hS : Sᵀ = S) (hS' : S'ᵀ = S') :
    (A * A' - A' * A)ᵀ = -(A * A' - A' * A) ∧
    ((A * S - S * A)ᵀ = A * S - S * A ∧ (A * S - S * A).trace = 0) ∧
    ((S * S' - S' * S)ᵀ = -(S * S' - S' * S)) ∧
    ∀ (s s' : Matrix (Fin 3) (Fin 3) ℂ), s = Complex.I • S.map Complex.ofReal →
      s' = Complex.I • S'.map Complex.ofReal →
      s * s' - s' * s = -((S * S' - S' * S).map Complex.ofReal) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, hA, hA']; noncomm_ring
  · rw [transpose_sub, transpose_mul, transpose_mul, hA, hS]; noncomm_ring
  · rw [trace_sub, trace_mul_comm]; simp
  · rw [transpose_sub, transpose_mul, transpose_mul, hS, hS']; noncomm_ring
  · intro s s' hs hs'
    subst hs hs'
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply]
    ring_nf; simp [Complex.I_sq]; ring

/-- `exp(iS)` is unitary for real symmetric `S`. -/
theorem exp_symm_unitary (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    NormedSpace.exp (Complex.I • S.map Complex.ofReal) ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
  set X := Complex.I • S.map Complex.ofReal
  have hX : Xᴴ = -X := by
    ext i j
    have := congrFun (congrFun hS i) j
    simp only [transpose_apply] at this
    simp [X, Matrix.conjTranspose_apply, this]
  have hs : star (NormedSpace.exp X) = NormedSpace.exp (-X) := by
    rw [Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hX]
  rw [Unitary.mem_iff, hs]
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
      NormedSpace.exp_zero]

/-- The exponent `i (log P)_TF` is traceless. -/
theorem exponent_traceless (X : Matrix (Fin 3) (Fin 3) ℝ) :
    (Complex.I • (tf3 X).map Complex.ofReal).trace = 0 := by
  rw [trace_smul]
  have : (tf3 X).trace = 0 := by
    unfold tf3; rw [trace_sub, trace_smul, trace_one]; simp
  have h2 : ((tf3 X).map Complex.ofReal).trace = ((tf3 X).trace : ℂ) := by
    simp [Matrix.trace]
  rw [h2, this]; simp

/-- The compact return of an orthogonal `R` and a symmetric logarithm is unitary. -/
theorem compactReturn_unitary (R P : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1)
    (hL : (tf3 (matLog P))ᵀ = tf3 (matLog P)) :
    compactReturn R P ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) := by
  unfold compactReturn
  refine Submonoid.mul_mem _ ?_ (exp_symm_unitary _ hL)
  rw [Unitary.mem_iff]
  have hR' : Rᵀ * R = 1 := mul_eq_one_comm.mp hR
  constructor
  · ext i j
    have := congrFun₂ hR' i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  · ext i j
    have := congrFun₂ hR i j
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this

/-- `(log P)_TF` is symmetric: the functional calculus of a real function is self-adjoint. -/
theorem tf3_matLog_symm (P : Matrix (Fin 3) (Fin 3) ℝ) : (tf3 (matLog P))ᵀ = tf3 (matLog P) := by
  have h : IsSelfAdjoint (matLog P) := by unfold matLog; exact IsSelfAdjoint.cfc
  have hT : (matLog P)ᵀ = matLog P := by
    have := h.star_eq; rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  unfold tf3; rw [transpose_sub, transpose_smul, transpose_one, hT]

/-- For `R` orthogonal, the compact return is unitary with traceless exponent. -/
theorem compactReturn_in_U3 (R P : Matrix (Fin 3) (Fin 3) ℝ) (hR : R * Rᵀ = 1) :
    compactReturn R P ∈ unitary (Matrix (Fin 3) (Fin 3) ℂ) ∧
      (Complex.I • (tf3 (matLog P)).map Complex.ofReal).trace = 0 :=
  ⟨compactReturn_unitary R P hR (tf3_matLog_symm P), exponent_traceless _⟩

/-- Lemma 11.6: `det C_f > 0` for oriented frames and an orientation-preserving `Θ_f`. -/
theorem face_det_pos (Ft Θ Fs : Matrix (Fin 3) (Fin 3) ℝ) (ht : 0 < Ft.det) (hΘ : 0 < Θ.det)
    (hs : 0 < Fs.det) : 0 < (Ft⁻¹ * Θ * Fs).det := by
  rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
  have := inv_pos.mpr ht
  positivity

/-- Lemma 11.4: `aC = R(aP)` with `aP` positive definite, so by the cited uniqueness of the polar
decomposition the polar factors of `aC` are `R` and `aP`. -/
theorem polar_scale (R P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) {a : ℝ} (ha : 0 < a) :
    a • (R * P) = R * (a • P) ∧ (a • P).PosDef :=
  ⟨(Matrix.mul_smul R a P).symm, hP.smul ha⟩

end QEG.PaperIV.ColourReturn
