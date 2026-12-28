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

/-- `log` commutes with orthogonal conjugation: `log(QᵀPQ) = Qᵀ(log P)Q` for symmetric `P`. -/
theorem matLog_conj (Q P : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) (hP : Pᵀ = P) :
    matLog (Qᵀ * P * Q) = Qᵀ * matLog P * Q := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hu : Qᵀ ∈ unitary (Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
    exact ⟨hQ', hQ⟩
  have hsa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hP]
  have hst : star Qᵀ = Q := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  have hc : Continuous (Unitary.conjStarAlgAut ℝ (Matrix (Fin 3) (Fin 3) ℝ) ⟨Qᵀ, hu⟩) := by
    show Continuous fun x : Matrix (Fin 3) (Fin 3) ℝ => Qᵀ * x * star Qᵀ
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hfin := (Matrix.finite_real_spectrum (A := P))
  have h := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℝ (Matrix (Fin 3) (Fin 3) ℝ) ⟨Qᵀ, hu⟩)
    Real.log P (hfin.continuousOn _) hc hsa (by
      show IsSelfAdjoint (Qᵀ * P * star Qᵀ)
      exact hsa.conjugate _)
  simp only [Unitary.conjStarAlgAut_apply, hst] at h
  unfold matLog; exact h.symm

/-- The traceless part commutes with orthogonal conjugation. -/
theorem tf3_conj (Q X : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1) :
    tf3 (Qᵀ * X * Q) = Qᵀ * tf3 X * Q := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  unfold tf3
  rw [trace_mul_cycle, hQ', one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hQ]

/-- `exp` commutes with orthogonal conjugation. -/
theorem exp_conj_orth (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    NormedSpace.exp (Complex.I • (Qᵀ * X * Q).map Complex.ofReal) =
      Qᵀ.map Complex.ofReal * NormedSpace.exp (Complex.I • X.map Complex.ofReal) * Q.map Complex.ofReal := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hm : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, (A * B).map Complex.ofReal =
      A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hinv : (Q.map Complex.ofReal) * (Qᵀ.map Complex.ofReal) = 1 := by
    rw [← hm, hQ']; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hinv' : (Qᵀ.map Complex.ofReal) * (Q.map Complex.ofReal) = 1 := by
    rw [← hm, hQ]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  let U : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨Qᵀ.map Complex.ofReal, Q.map Complex.ofReal, hinv', hinv⟩
  have := Matrix.exp_units_conj U (Complex.I • X.map Complex.ofReal)
  have e1 : ((U⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) = Q.map Complex.ofReal := rfl
  have e2 : ((U : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) = Qᵀ.map Complex.ofReal := rfl
  rw [e1, e2] at this
  rw [← this, hm, hm, Matrix.mul_smul, Matrix.smul_mul]

/-- **`SO(3)`-equivariance of the compact return** (Thm 11.5): for the polar pair `(R, P)` of `C`,
the polar pair of `R₁ᵀCR₂` is `(R₁ᵀRR₂, R₂ᵀPR₂)`, and `Φ_c` transforms by `R₁ᵀ Φ_c R₂`. -/
theorem compactReturn_equivariant (R R₁ R₂ P : Matrix (Fin 3) (Fin 3) ℝ) (h₁ : R₁ᵀ * R₁ = 1)
    (h₂ : R₂ᵀ * R₂ = 1) (hP : Pᵀ = P) :
    compactReturn (R₁ᵀ * R * R₂) (R₂ᵀ * P * R₂) =
      R₁ᵀ.map Complex.ofReal * compactReturn R P * R₂.map Complex.ofReal ∧
    (R₁ᵀ * R * R₂) * (R₂ᵀ * P * R₂) = R₁ᵀ * (R * P) * R₂ := by
  have h₂' : R₂ * R₂ᵀ = 1 := mul_eq_one_comm.mp h₂
  have hm : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, (A * B).map Complex.ofReal =
      A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hinv : (R₂.map Complex.ofReal) * (R₂ᵀ.map Complex.ofReal) = 1 := by
    rw [← hm, h₂']; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · unfold compactReturn
    rw [matLog_conj R₂ P h₂ hP, tf3_conj R₂ _ h₂, exp_conj_orth R₂ h₂, hm, hm]
    calc R₁ᵀ.map Complex.ofReal * R.map Complex.ofReal * R₂.map Complex.ofReal *
          (R₂ᵀ.map Complex.ofReal * NormedSpace.exp (Complex.I • (tf3 (matLog P)).map Complex.ofReal) *
            R₂.map Complex.ofReal)
        = R₁ᵀ.map Complex.ofReal * R.map Complex.ofReal * (R₂.map Complex.ofReal *
          R₂ᵀ.map Complex.ofReal) * NormedSpace.exp (Complex.I • (tf3 (matLog P)).map Complex.ofReal) *
            R₂.map Complex.ofReal := by noncomm_ring
      _ = _ := by rw [hinv, Matrix.mul_one]; noncomm_ring
  · calc (R₁ᵀ * R * R₂) * (R₂ᵀ * P * R₂) = R₁ᵀ * R * (R₂ * R₂ᵀ) * P * R₂ := by noncomm_ring
      _ = _ := by rw [h₂', Matrix.mul_one]; noncomm_ring

/-- The conjugated positive factor `R₂ᵀPR₂` is positive definite, so by the cited uniqueness the
polar pair of `R₁ᵀ(RP)R₂` is `(R₁ᵀRR₂, R₂ᵀPR₂)`. -/
theorem conj_posDef (R₂ P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) (h₂ : R₂ᵀ * R₂ = 1) :
    (R₂ᵀ * P * R₂).PosDef := by
  have hdet : IsUnit R₂ := by
    have : IsUnit (R₂ᵀ * R₂) := by rw [h₂]; exact isUnit_one
    exact isUnit_of_mul_isUnit_right this
  have := hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hdet)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this

/-- `log(P⁻¹) = −log P` for positive definite `P`. -/
theorem matLog_inv (P : Matrix (Fin 3) (Fin 3) ℝ) (hP : P.PosDef) : matLog P⁻¹ = -matLog P := by
  have hsa : IsSelfAdjoint P := hP.isHermitian.isSelfAdjoint
  have hfin := (Matrix.finite_real_spectrum (A := P))
  have hU : IsUnit P := hP.isUnit
  have hinv : cfc (fun x : ℝ => x⁻¹) P = P⁻¹ := by
    rw [cfc_ringInverse_id (a := P) hU hsa]; exact (Matrix.nonsing_inv_eq_ringInverse P).symm
  unfold matLog
  rw [← hinv, ← cfc_comp' Real.log (fun x : ℝ => x⁻¹) P ((hfin.image _).continuousOn _)
    ((hfin.continuousOn _)) hsa]
  rw [← cfc_neg]
  exact cfc_congr (fun x hx => by simp [Real.log_inv])

theorem tf3_neg (X : Matrix (Fin 3) (Fin 3) ℝ) : tf3 (-X) = -tf3 X := by
  unfold tf3; rw [trace_neg]; simp [neg_div, neg_smul]; abel

/-- **Inverse** (Thm 11.5): the polar pair of `C⁻¹ = (RP)⁻¹` is `(Rᵀ, RP⁻¹Rᵀ)`, and
`Φ_c(R,P) · Φ_c(Rᵀ, RP⁻¹Rᵀ) = 1`, i.e. `Φ_c(C⁻¹) = Φ_c(C)⁻¹`. -/
theorem compactReturn_inv (R P : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) (hP : P.PosDef) :
    (R * P) * (Rᵀ * (R * P⁻¹ * Rᵀ)) = 1 ∧ (R * P⁻¹ * Rᵀ).PosDef ∧
      compactReturn R P * compactReturn Rᵀ (R * P⁻¹ * Rᵀ) = 1 := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hU : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hPinv : P⁻¹.PosDef := hP.inv
  have hRT : Rᵀᵀ * Rᵀ = 1 := by rw [transpose_transpose]; exact hR'
  have hsymm : (P⁻¹)ᵀ = P⁻¹ := by
    have := hPinv.isHermitian; rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨?_, ?_, ?_⟩
  · calc (R * P) * (Rᵀ * (R * P⁻¹ * Rᵀ)) = R * P * (Rᵀ * R) * P⁻¹ * Rᵀ := by noncomm_ring
      _ = 1 := by rw [hR, Matrix.mul_one, Matrix.mul_assoc R P, Matrix.mul_nonsing_inv _ hU,
          Matrix.mul_one, hR']
  · have := conj_posDef Rᵀ P⁻¹ hPinv hRT
    simpa [transpose_transpose] using this
  · have hlog : matLog (R * P⁻¹ * Rᵀ) = R * (-matLog P) * Rᵀ := by
      have := matLog_conj Rᵀ P⁻¹ hRT hsymm
      rw [transpose_transpose] at this
      rw [this, matLog_inv P hP]
    unfold compactReturn
    have hm : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, (A * B).map Complex.ofReal =
        A.map Complex.ofReal * B.map Complex.ofReal := by
      intro A B; ext i j; simp [Matrix.mul_apply]
    have hc := exp_conj_orth Rᵀ hRT (-tf3 (matLog P))
    rw [transpose_transpose] at hc
    rw [hlog, show R * -matLog P * Rᵀ = Rᵀᵀ * -matLog P * Rᵀ by rw [transpose_transpose],
      tf3_conj Rᵀ _ hRT, transpose_transpose, tf3_neg, hc]
    have hneg : NormedSpace.exp (Complex.I • (-tf3 (matLog P)).map Complex.ofReal) =
        NormedSpace.exp (-(Complex.I • (tf3 (matLog P)).map Complex.ofReal)) := by
      congr 1; ext i j; simp
    have hRR : R.map Complex.ofReal * Rᵀ.map Complex.ofReal = 1 := by
      rw [← hm, hR']; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    have hRR' : Rᵀ.map Complex.ofReal * R.map Complex.ofReal = 1 := by
      rw [← hm, hR]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
    set X := Complex.I • (tf3 (matLog P)).map Complex.ofReal
    have hXX : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    rw [hneg]
    calc R.map Complex.ofReal * NormedSpace.exp X *
          (Rᵀ.map Complex.ofReal * (R.map Complex.ofReal * NormedSpace.exp (-X) * Rᵀ.map Complex.ofReal))
        = R.map Complex.ofReal * NormedSpace.exp X * (Rᵀ.map Complex.ofReal * R.map Complex.ofReal) *
          NormedSpace.exp (-X) * Rᵀ.map Complex.ofReal := by noncomm_ring
      _ = 1 := by rw [hRR', Matrix.mul_one, Matrix.mul_assoc (R.map Complex.ofReal), hXX,
          Matrix.mul_one, hRR]

/-- `log(exp S) = S` for real symmetric `S`, by the functional calculus. -/
theorem matLog_exp (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) : matLog (cfc Real.exp S) = S := by
  have hsa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hS]
  unfold matLog
  rw [← cfc_comp' Real.log Real.exp S (Real.continuousOn_log.mono (by
      rintro _ ⟨x, -, rfl⟩; exact (Real.exp_pos x).ne')) Real.continuous_exp.continuousOn hsa]
  rw [cfc_congr (g := id) (fun x _ => Real.log_exp x)]; exact cfc_id ℝ S

/-- The traceless part of a traceless matrix is itself. -/
theorem tf3_traceless (X : Matrix (Fin 3) (Fin 3) ℝ) (h : X.trace = 0) : tf3 X = X := by
  unfold tf3; rw [h]; simp

/-- `exp(i O diag(v) Oᵀ) = O diag(e^{iv}) Oᵀ` for real orthogonal `O`. -/
theorem exp_diag_conj (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * Oᵀ = 1) (v : Fin 3 → ℝ) :
    NormedSpace.exp (Complex.I • (O * diagonal v * Oᵀ).map Complex.ofReal) =
      O.map Complex.ofReal * diagonal (fun j => Complex.exp (Complex.I * v j)) * Oᵀ.map Complex.ofReal := by
  have h := exp_conj_orth Oᵀ (by rw [transpose_transpose]; exact hO) (diagonal v)
  rw [transpose_transpose] at h
  rw [h]
  congr 2
  have : Complex.I • (diagonal v).map Complex.ofReal = diagonal (fun j => Complex.I * (v j : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
  rw [this, Matrix.exp_diagonal]
  congr 1; funext j; simp [Complex.exp_eq_exp_ℂ]

/-- **Surjectivity, compact-return form** (Thm 11.5): for `S = O diag(θ/2) Oᵀ` with `Σθ = 0` and
`P = exp S`, `Φ_c(R, P) = R · O diag(e^{iθ/2}) Oᵀ`. -/
theorem compactReturn_onto (R O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * Oᵀ = 1) (θ : Fin 3 → ℝ)
    (hθ : ∑ j, θ j = 0) :
    compactReturn R (cfc Real.exp (O * diagonal (fun j => θ j / 2) * Oᵀ)) =
      R.map Complex.ofReal * (O.map Complex.ofReal *
        diagonal (fun j => Complex.exp (Complex.I * (θ j / 2 : ℝ))) * Oᵀ.map Complex.ofReal) := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have hS : (O * diagonal (fun j => θ j / 2) * Oᵀ)ᵀ = O * diagonal (fun j => θ j / 2) * Oᵀ := by
    simp [transpose_mul, Matrix.mul_assoc]
  have htr : (O * diagonal (fun j => θ j / 2) * Oᵀ).trace = 0 := by
    rw [trace_mul_cycle, hO', Matrix.one_mul, trace_diagonal]
    rw [← Finset.sum_div, hθ, zero_div]
  unfold compactReturn
  rw [matLog_exp _ hS, tf3_traceless _ htr, exp_diag_conj O hO]

/-- `exp S` is positive definite for real symmetric `S`, so `(R, exp S)` is a genuine polar pair. -/
theorem exp_posDef (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) : (cfc Real.exp S).PosDef := by
  have hsa : IsSelfAdjoint S := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hS]
  have hP : IsSelfAdjoint (cfc Real.exp S) := IsSelfAdjoint.cfc
  have hH : (cfc Real.exp S).IsHermitian := hP
  rw [hH.posDef_iff_eigenvalues_pos]
  intro i
  have hmem := hH.eigenvalues_mem_spectrum_real i
  rw [cfc_map_spectrum Real.exp S] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  rw [← hx]; exact Real.exp_pos x

end QEG.PaperIV.ColourReturn
