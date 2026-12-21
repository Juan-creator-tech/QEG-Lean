module

public import QEG.PaperI.FieldComplexStructure

/-!
# Paper I, Proposition «The represented field state is the Fock vacuum», finite family of modes

In the energy frame (`R(t) = exp(tB)`, `B` skew-symmetric and invertible):

* `linear_term_vanishes`: a linear term `ℓ` of a return-invariant generating functional satisfies
  `ℓ ∘ (R(t) − 1) = 0`, hence `ℓ ∘ B = 0`, hence `ℓ = 0` (`ker A = 0`);
* `covariance_commutes`: a return-invariant covariance `T` (`R(t)ᵀ T R(t) = T`) commutes with `B`,
  with `|B|` and with `J = B|B|⁻¹`, so it is `J`-linear.

A `J`-linear covariance defines a state exactly when `T = 1 + 2N` with `N ≥ 0` (Bratteli–Robinson),
and `N = 0` is the Fock vacuum.
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A linear term of an invariant state vanishes.** -/
theorem linear_term_vanishes (B : Matrix n n ℝ) (hu : IsUnit B) (ℓ : n → ℝ)
    (h : ∀ (t : ℝ) x, ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x - x) = 0) : ℓ = 0 := by
  -- differentiate `t ↦ ℓ · exp(tB) x` at `0`
  have hB : ∀ x, ℓ ⬝ᵥ (B *ᵥ x) = 0 := by
    intro x
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) (NormedSpace.exp ((0 : ℝ) • B) * B)
        0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
    have hlin : HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x))
        (ℓ ⬝ᵥ ((NormedSpace.exp ((0 : ℝ) • B) * B) *ᵥ x)) 0 := by
      let Φ : Matrix n n ℝ →L[ℝ] ℝ :=
        { toFun := fun M => ℓ ⬝ᵥ (M *ᵥ x)
          map_add' := fun M N => by simp [add_mulVec, dotProduct_add]
          map_smul' := fun c M => by simp [smul_mulVec, dotProduct_smul]
          cont := by
            apply Continuous.dotProduct continuous_const
            exact (continuous_id.matrix_mulVec continuous_const) }
      exact Φ.hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hd
    have hconst : HasDerivAt (fun t : ℝ => ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x)) 0 0 := by
      have : (fun t : ℝ => ℓ ⬝ᵥ (NormedSpace.exp (t • B) *ᵥ x)) = fun _ => ℓ ⬝ᵥ x := by
        funext t
        have := h t x
        rw [dotProduct_sub, sub_eq_zero] at this
        exact this
      rw [this]; exact hasDerivAt_const _ _
    have := hlin.unique hconst
    simpa using this
  -- `B` is invertible: take `x = B⁻¹ y`
  funext i
  have := hB (B⁻¹ *ᵥ Pi.single i 1)
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hu), one_mulVec] at this
  simpa using this

/-- **An invariant covariance commutes with the generator, with `|B|` and with `J`.** -/
theorem covariance_commutes (B T : Matrix n n ℝ) (hB : Bᵀ = -B)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B) = T) :
    Commute T B ∧ Commute T (CFC.sqrt (Bᵀ * B)) ∧
      Commute T (B * (CFC.sqrt (Bᵀ * B))⁻¹) := by
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) (NormedSpace.exp ((0 : ℝ) • B) * B)
      0 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B 0
  have hdT : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ)
      ((NormedSpace.exp ((0 : ℝ) • B) * B)ᵀ) 0 := by
    have := (Matrix.transposeLinearEquiv n n ℝ ℝ).toContinuousLinearEquiv.hasFDerivAt
      (x := NormedSpace.exp ((0 : ℝ) • B))
    exact this.comp_hasDerivAt (x := (0 : ℝ)) hd
  have hprod := (hdT.mul_const T).mul hd
  have hconst : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ * T *
      NormedSpace.exp (t • B)) 0 0 := by
    rw [show (fun t : ℝ => (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B)) =
      fun _ => T from funext h]
    exact hasDerivAt_const _ _
  have heq := hprod.unique hconst
  simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, transpose_one, Matrix.mul_one,
    Matrix.one_mul] at heq
  rw [hB, Matrix.neg_mul] at heq
  have hTB : Commute T B := by
    show T * B = B * T
    have : -(B * T) + T * B = 0 := heq
    linear_combination (norm := module) this
  refine ⟨hTB, ?_, ?_⟩
  · have hc : Commute (Bᵀ * B) T := by
      rw [hB, Matrix.neg_mul]
      exact ((hTB.symm.mul_left hTB.symm)).neg_left
    rw [CFC.sqrt_eq_cfc]
    exact (hc.cfc_nnreal _).symm
  · have hP : Commute T (CFC.sqrt (Bᵀ * B)) := by
      have hc : Commute (Bᵀ * B) T := by
        rw [hB, Matrix.neg_mul]
        exact ((hTB.symm.mul_left hTB.symm)).neg_left
      rw [CFC.sqrt_eq_cfc]
      exact (hc.cfc_nnreal _).symm
    have hPinv : Commute T (CFC.sqrt (Bᵀ * B))⁻¹ := by
      set P := CFC.sqrt (Bᵀ * B)
      by_cases hu : IsUnit P.det
      · show T * P⁻¹ = P⁻¹ * T
        calc T * P⁻¹ = P⁻¹ * P * T * P⁻¹ := by rw [nonsing_inv_mul _ hu, Matrix.one_mul]
          _ = P⁻¹ * (T * P) * P⁻¹ := by
              rw [hP.eq, Matrix.mul_assoc (P⁻¹) P T]
          _ = P⁻¹ * T := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu,
              Matrix.mul_one]
      · rw [nonsing_inv_apply_not_isUnit _ hu]; exact Commute.zero_right _
    exact hTB.mul_right hPinv

/-- **Uniqueness of the positive-frequency complex structure** (the finite-dimensional content of
Kay 1979 / Weinless 1969): a complex structure commuting with the generator and making
`Ω(·, J·)` positive is `J = B|B|⁻¹`. -/
theorem J_unique (B J : Matrix n n ℝ) (hB : Bᵀ = -B) (hu : IsUnit B) (hJ2 : J * J = -1)
    (hJB : Commute J B) (hpos : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ ((B⁻¹ * J) *ᵥ x)) :
    J = B * (CFC.sqrt (Bᵀ * B))⁻¹ := by
  obtain ⟨P, Jc, hPd, hJcd, hPP, hPB, hJc2, hJcB, -, -, hJcpos⟩ := field_J B hB hu
  rw [← hPd, ← hJcd]
  -- `J` commutes with `P`, hence with `J_can`
  have hJP : Commute J P := by
    have hc : Commute (Bᵀ * B) J := by
      rw [hB, Matrix.neg_mul]; exact ((hJB.symm.mul_left hJB.symm)).neg_left
    rw [hPd, CFC.sqrt_eq_cfc]; exact (hc.cfc_nnreal _).symm
  have hPu : IsUnit P.det := by
    have hBdet := (isUnit_iff_isUnit_det B).mp hu
    have : P.det * P.det = (B.det) * (B.det) * (-1) ^ Fintype.card n := by
      rw [← det_mul, hPP, det_neg, det_mul]; ring
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero hBdet.ne_zero hBdet.ne_zero) (pow_ne_zero _ (by norm_num))
      this.symm
  have hJPinv : Commute J P⁻¹ := by
    show J * P⁻¹ = P⁻¹ * J
    calc J * P⁻¹ = P⁻¹ * P * J * P⁻¹ := by rw [nonsing_inv_mul _ hPu, Matrix.one_mul]
      _ = P⁻¹ * (J * P) * P⁻¹ := by rw [hJP.eq, ← Matrix.mul_assoc (P⁻¹) P J]
      _ = P⁻¹ * J := by rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hPu,
          Matrix.mul_one]
  have hJJc : Commute J Jc := by rw [hJcd]; exact hJB.mul_right hJPinv
  -- `K = −J_can J` is an involution and `J = J_can K`
  set K := -(Jc * J) with hKd
  have hKK : K * K = 1 := by
    calc K * K = Jc * (J * Jc) * J := by rw [hKd, neg_mul_neg]; simp only [Matrix.mul_assoc]
      _ = Jc * (Jc * J) * J := by rw [hJJc.eq]
      _ = (Jc * Jc) * (J * J) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hJc2, hJ2, neg_mul_neg, Matrix.one_mul]
  have hJK : J = Jc * K := by
    rw [hKd, Matrix.mul_neg, ← Matrix.mul_assoc, hJc2, Matrix.neg_mul, Matrix.one_mul, neg_neg]
  -- `K = 1`: on the `−1` eigenspace of `K` the form `Ω(·, J·)` would be negative
  have hK1 : K = 1 := by
    have hx : ∀ y, (1 - K) *ᵥ y = 0 := by
      intro y
      by_contra hne
      set x := (1 - K) *ᵥ y
      have hKx : K *ᵥ x = -x := by
        simp only [x, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec, hKK, neg_sub]
      have h1 := hpos x hne
      rw [hJK, ← Matrix.mul_assoc, ← mulVec_mulVec, hKx, mulVec_neg, dotProduct_neg] at h1
      have h2 := hJcpos x hne
      linarith
    ext i j
    have := congrFun (hx (Pi.single j 1)) i
    simp [sub_mulVec, mulVec_single] at this
    rw [Matrix.one_apply] at this ⊢
    linarith
  rw [hJK, hK1, Matrix.mul_one]

/-- **The vacuum is the unique invariant state of least energy.** The energy of an occupation
`N ≥ 0` above the vacuum is `tr(|A| N) ≥ 0`, with equality exactly for `N = 0`: every other
admissible state carries an occupation, a datum the recorded data `(Z, Ω, R, J, ħ)` do not contain;
minimality selects `N = 0`, the Fock vacuum. -/
theorem vacuum_least_energy (P N : Matrix n n ℝ) (hP : P.PosDef) (hN : N.PosSemidef) :
    0 ≤ trace (P * N) ∧ (trace (P * N) = 0 ↔ N = 0) := by
  set S := CFC.sqrt P
  have hP0 : 0 ≤ P := hP.posSemidef.nonneg
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP0
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg P
  have hSt : Sᴴ = S := hS0.posSemidef.isHermitian
  have htr : trace (P * N) = trace (S * N * Sᴴ) := by
    rw [hSt, ← hSS, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have hpsd : (S * N * Sᴴ).PosSemidef := hN.mul_mul_conjTranspose_same S
  refine ⟨htr ▸ hpsd.trace_nonneg, ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  rw [htr, hpsd.trace_eq_zero_iff] at h
  have hSu : IsUnit S.det := by
    have : S.det * S.det = P.det := by rw [← det_mul, hSS]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_mul] at this
    exact hP.det_pos.ne' this.symm
  rw [hSt] at h
  have := congrArg (fun X => S⁻¹ * X * S⁻¹) h
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ hSu, Matrix.one_mul, Matrix.mul_zero,
    Matrix.zero_mul] at this
  rwa [Matrix.mul_assoc, mul_nonsing_inv _ hSu, Matrix.mul_one] at this

end QEG.PaperI.FieldFock
