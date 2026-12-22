module

public import QEG.PaperI.FieldReturnWitness

/-!
# Paper I: the quarter turn of the transverse blocks in four dimensions

In a frame where the comparison is `s·diag(1, −1, −1, −1)` and `ds` is a multiple of the first covector, the quarter
turn of `W_ξ` used here is the vector product by `ξ/|ξ|` (a construction of this file, not of the text). It defines a `Turn` (`turn`), hence a return of the
field block in `D = 4` (`fieldReturn`).
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock.RetWitness

open Matrix QEG.TT QEG.PaperI

abbrev I4 := Idx 2

/-- the vector product by the spatial part of `k` -/
def X (k : I4 → ℝ) : Matrix I4 I4 ℝ :=
  fromBlocks 0 !![0, 0; -k (.inr 1), k (.inr 0)] !![0, k (.inr 1); 0, -k (.inr 0)] !![0, -k (.inl 1); k (.inl 1), 0]

/-- `|k|²` for the spatial part -/
def sq3 (k : I4 → ℝ) : ℝ := k (.inl 1) ^ 2 + k (.inr 0) ^ 2 + k (.inr 1) ^ 2

/-- the spatial, symmetric, `k`-transverse and traceless matrices -/
def Sp (k : I4 → ℝ) (M : Matrix I4 I4 ℝ) : Prop :=
  Mᵀ = M ∧ (∀ i, M i (.inl 0) = 0) ∧ M *ᵥ k = 0 ∧ trace M = 0

set_option maxHeartbeats 1600000 in
theorem X_sp {k : I4 → ℝ} {M : Matrix I4 I4 ℝ} (h : Sp k M) :
    Sp k (X k * M) ∧ X k * (X k * M) = -(sq3 k • M) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have sy : ∀ i j, M j i = M i j := fun i j => congrFun (congrFun h1 i) j
  have a : ∀ i, _ = (0 : ℝ) := fun i => congrFun h3 i
  have r : ∀ j, M (.inl 0) j = 0 := fun j => by rw [sy]; exact h2 j
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h2, zero_mul, zero_add] at a
  simp only [Matrix.trace, diag, Fintype.sum_sum_type, Fin.sum_univ_two, h2, zero_add] at h4
  have a1 := a (.inl 1)
  have a2 := a (.inr 0)
  have a3 := a (.inr 1)
  have s1 := sy (.inl 1) (.inr 0)
  have s2 := sy (.inl 1) (.inr 1)
  have s3 := sy (.inr 0) (.inr 1)
  rw [s1] at a2; rw [s2, s3] at a3
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h2, r, s1, s2, s3] <;>
      (first
        | linear_combination a1 - k (.inl 1) * h4
        | linear_combination -a1 + k (.inl 1) * h4
        | linear_combination a2 - k (.inr 0) * h4
        | linear_combination -a2 + k (.inr 0) * h4
        | linear_combination a3 - k (.inr 1) * h4
        | linear_combination -a3 + k (.inr 1) * h4)
  · intro i; simp [Matrix.mul_apply, h2]
  · rw [← mulVec_mulVec, h3, mulVec_zero]
  · simp [X, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h2, r, s1, s2, s3]; ring
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [X, sq3, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, h2, r, s1, s2, s3] <;>
      (first
        | linear_combination k (.inl 1) * a1
        | linear_combination k (.inl 1) * a2
        | linear_combination k (.inl 1) * a3
        | linear_combination k (.inr 0) * a1
        | linear_combination k (.inr 0) * a2
        | linear_combination k (.inr 0) * a3
        | linear_combination k (.inr 1) * a1
        | linear_combination k (.inr 1) * a2
        | linear_combination k (.inr 1) * a3
        )

set_option maxHeartbeats 1600000 in
/-- `Qᵀ [Qk]ₓ Q = det(Q) [k]ₓ` -/
theorem X_conj (Q : Matrix I4 I4 ℝ) (h0 : ∀ j, Q (.inl 0) j = if j = .inl 0 then 1 else 0)
    (h1 : ∀ i, Q i (.inl 0) = if i = .inl 0 then 1 else 0) (k : I4 → ℝ) :
    ∃ d : ℝ, d = !![Q (.inl 1) (.inl 1), Q (.inl 1) (.inr 0), Q (.inl 1) (.inr 1);
      Q (.inr 0) (.inl 1), Q (.inr 0) (.inr 0), Q (.inr 0) (.inr 1);
      Q (.inr 1) (.inl 1), Q (.inr 1) (.inr 0), Q (.inr 1) (.inr 1)].det ∧ Qᵀ * X (Q *ᵥ k) * Q = d • X k := by
  refine ⟨_, rfl, ?_⟩
  rw [Matrix.det_fin_three]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [X, Matrix.mul_apply, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, h0, h1] <;> ring

/-- the signs of the comparison in the frame -/
def sg (s : ℝ) : I4 → ℝ := fun μ => if μ = .inl 0 then s else -s

/-- `[k]ₓ` is natural, up to the sign of the determinant, under the isometries that fix `ds` and `k`. -/
theorem X_nat {s : ℝ} (hs : s ≠ 0) (Q : Matrix I4 I4 ℝ) (hQ : Qᵀ * diagonal (sg s) * Q = diagonal (sg s))
    (h0 : Qᵀ *ᵥ (Pi.single (.inl 0) 1) = Pi.single (.inl 0) 1) (k : I4 → ℝ) (hk0 : k (.inl 0) = 0) (hk : Qᵀ *ᵥ k = k) :
    X k * Qᵀ = Qᵀ * X k ∨ X k * Qᵀ = -(Qᵀ * X k) := by
  have r0 : ∀ j, Q (.inl 0) j = if j = .inl 0 then 1 else 0 := fun j => by
    have := congrFun h0 j
    simpa [mulVec, dotProduct, Pi.single_apply] using this
  have c0 : ∀ i, Q i (.inl 0) = if i = .inl 0 then 1 else 0 := by
    have h1 := congrFun (congrFun hQ (.inl 0)) (.inl 0)
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, diagonal_apply, sg, r0] at h1
    have h2 : Q (.inl 1) (.inl 0) ^ 2 + Q (.inr 0) (.inl 0) ^ 2 + Q (.inr 1) (.inl 0) ^ 2 = 0 := by
      refine mul_left_cancel₀ hs ?_; linear_combination -h1
    have e1 : Q (.inl 1) (.inl 0) = 0 := by nlinarith [sq_nonneg (Q (.inl 1) (.inl 0)), sq_nonneg (Q (.inr 0) (.inl 0)), sq_nonneg (Q (.inr 1) (.inl 0))]
    have e2 : Q (.inr 0) (.inl 0) = 0 := by nlinarith [sq_nonneg (Q (.inl 1) (.inl 0)), sq_nonneg (Q (.inr 0) (.inl 0)), sq_nonneg (Q (.inr 1) (.inl 0))]
    have e3 : Q (.inr 1) (.inl 0) = 0 := by nlinarith [sq_nonneg (Q (.inl 1) (.inl 0)), sq_nonneg (Q (.inr 0) (.inl 0)), sq_nonneg (Q (.inr 1) (.inl 0))]
    intro i
    rcases i with i | i <;> fin_cases i <;> simp [e1, e2, e3, r0]
  have hO : Qᵀ * Q = 1 := by
    ext i j
    have h1 := congrFun (congrFun hQ i) j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, diagonal_apply, sg, r0, c0, Matrix.one_apply] at h1 ⊢ <;>
      (refine mul_left_cancel₀ hs ?_; linear_combination -h1)
  have hO' : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hO
  have hk' : Q *ᵥ k = k := by
    conv_lhs => rw [← hk]
    rw [mulVec_mulVec, hO', one_mulVec]
  obtain ⟨d, hd, h⟩ := X_conj Q r0 c0 k
  rw [hk'] at h
  have h2 : Qᵀ * X k = d • (X k * Qᵀ) := by
    calc Qᵀ * X k = Qᵀ * X k * (Q * Qᵀ) := by rw [hO', Matrix.mul_one]
      _ = (Qᵀ * X k * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.smul_mul]
  have hd2 : d * d = 1 := by
    let R : Matrix (Fin 3) (Fin 3) ℝ := !![Q (.inl 1) (.inl 1), Q (.inl 1) (.inr 0), Q (.inl 1) (.inr 1);
      Q (.inr 0) (.inl 1), Q (.inr 0) (.inr 0), Q (.inr 0) (.inr 1);
      Q (.inr 1) (.inl 1), Q (.inr 1) (.inr 0), Q (.inr 1) (.inr 1)]
    have hR : Rᵀ * R = 1 := by
      have e : ∀ i j, (Qᵀ * Q) i j = (1 : Matrix I4 I4 ℝ) i j := fun i j => by rw [hO]
      ext i j
      have e11 := e (.inl 1) (.inl 1); have e12 := e (.inl 1) (.inr 0); have e13 := e (.inl 1) (.inr 1)
      have e21 := e (.inr 0) (.inl 1); have e22 := e (.inr 0) (.inr 0); have e23 := e (.inr 0) (.inr 1)
      have e31 := e (.inr 1) (.inl 1); have e32 := e (.inr 1) (.inr 0); have e33 := e (.inr 1) (.inr 1)
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, r0, Matrix.one_apply] at e11 e12 e13 e21 e22 e23 e31 e32 e33
      fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply, Fin.sum_univ_three] <;>
        (first
          | linarith [e11]
          | linarith [e12]
          | linarith [e13]
          | linarith [e21]
          | linarith [e22]
          | linarith [e23]
          | linarith [e31]
          | linarith [e32]
          | linarith [e33]
          )
    have h3 := congrArg Matrix.det hR
    rw [det_mul, det_transpose, det_one] at h3
    rw [hd]; exact h3
  rcases mul_self_eq_one_iff.1 hd2 with h3 | h3 <;> rw [h3] at h2
  · left; rw [h2, one_smul]
  · right; rw [h2, neg_smul, one_smul, neg_neg]

/-! ### in a frame -/

/-- a frame of a comparison of inertia `(1, 3)` with first covector along `ds` -/
structure Fr (G : Matrix I4 I4 ℝ) (ds : I4 → ℝ) where
  F : Matrix I4 I4 ℝ
  Finv : Matrix I4 I4 ℝ
  inv : Finv * F = 1
  s : ℝ
  hs : s = 1 ∨ s = -1
  frame : Fᵀ * G * F = diagonal (sg s)
  d0 : ℝ
  d0_ne : d0 ≠ 0
  hds : Fᵀ *ᵥ ds = d0 • Pi.single (.inl 0) 1

namespace Fr
variable {G : Matrix I4 I4 ℝ} {ds : I4 → ℝ} (f : Fr G ds)

theorem inv' : f.F * f.Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 f.inv
theorem invT : f.Fᵀ * f.Finvᵀ = 1 := by rw [← transpose_mul, f.inv, transpose_one]
theorem invT' : f.Finvᵀ * f.Fᵀ = 1 := by rw [← transpose_mul, f.inv', transpose_one]
theorem s_ne : f.s ≠ 0 := by rcases f.hs with h | h <;> rw [h] <;> norm_num
theorem s_sq : f.s * f.s = 1 := by rcases f.hs with h | h <;> rw [h] <;> norm_num
theorem sg_sq : diagonal (sg f.s) * diagonal (sg f.s) = 1 := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  simp only [sg]; split_ifs <;> simp [f.s_sq]

theorem Gi : G⁻¹ = f.F * diagonal (sg f.s) * f.Fᵀ := by
  have hG : G = f.Finvᵀ * diagonal (sg f.s) * f.Finv := by
    rw [← f.frame]
    calc G = (f.Finvᵀ * f.Fᵀ) * G * (f.F * f.Finv) := by rw [f.invT', f.inv', Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  refine inv_eq_right_inv ?_
  calc G * (f.F * diagonal (sg f.s) * f.Fᵀ) = f.Finvᵀ * diagonal (sg f.s) * (f.Finv * f.F) * diagonal (sg f.s) * f.Fᵀ := by
        refine (congrArg (· * (f.F * diagonal (sg f.s) * f.Fᵀ)) hG).trans ?_
        simp only [Matrix.mul_assoc]
    _ = f.Finvᵀ * (diagonal (sg f.s) * diagonal (sg f.s)) * f.Fᵀ := by rw [f.inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [f.sg_sq, Matrix.mul_one, f.invT']

include f in
theorem Gi_symm : G⁻¹ᵀ = G⁻¹ := by
  rw [f.Gi, transpose_mul, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

theorem dot (x y : I4 → ℝ) : x ⬝ᵥ (G⁻¹ *ᵥ y) = (f.Fᵀ *ᵥ x) ⬝ᵥ (diagonal (sg f.s) *ᵥ (f.Fᵀ *ᵥ y)) := by
  rw [f.Gi, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

include f in
theorem hq : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0 := by
  rw [f.dot, f.hds]
  simp [mulVec_diagonal, dotProduct, Fintype.sum_sum_type, sg, Pi.single_apply, f.d0_ne, f.s_ne]

/-- a covector in the frame -/
def k (ξ : I4 → ℝ) : I4 → ℝ := f.Fᵀ *ᵥ ξ

theorem k0 {ξ : I4 → ℝ} (h : Transverse G ds ξ) : f.k ξ (.inl 0) = 0 := by
  have h1 := h.1
  rw [f.dot, f.hds] at h1
  simp [mulVec_diagonal, dotProduct, Fintype.sum_sum_type, sg, Pi.single_apply, f.d0_ne, f.s_ne] at h1
  simpa [k, mulVec, dotProduct, Fintype.sum_sum_type] using h1

theorem k_sq {ξ : I4 → ℝ} (h : Transverse G ds ξ) : ξ ⬝ᵥ (G⁻¹ *ᵥ ξ) = -f.s * sq3 (f.k ξ) := by
  rw [f.dot]
  have := f.k0 h
  change (f.k ξ) ⬝ᵥ (diagonal (sg f.s) *ᵥ f.k ξ) = _
  simp [mulVec_diagonal, dotProduct, Fintype.sum_sum_type, sg, this, sq3]; ring

theorem sq_pos {ξ : I4 → ℝ} (h : Transverse G ds ξ) : 0 < sq3 (f.k ξ) := by
  have h1 := h.2
  rw [f.k_sq h] at h1
  have h2 : sq3 (f.k ξ) ≠ 0 := fun h => h1 (by rw [h, mul_zero])
  exact lt_of_le_of_ne (by unfold sq3; positivity) (Ne.symm h2)

/-- a tensor in the frame -/
def M (w : TI 2) : Matrix I4 I4 ℝ := f.Fᵀ * mI w * f.F

theorem M_inj {w w' : TI 2} (h : f.M w = f.M w') : w = w' := by
  have e : ∀ w, f.Finvᵀ * f.M w * f.Finv = mI w := fun w => by
    calc f.Finvᵀ * (f.Fᵀ * mI w * f.F) * f.Finv = (f.Finvᵀ * f.Fᵀ) * mI w * (f.F * f.Finv) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [f.invT', f.inv', Matrix.one_mul, Matrix.mul_one]
  have h1 : mI w = mI w' := by rw [← e, h, e]
  ext p; exact congrFun (congrFun h1 p.1) p.2

theorem mem_iff {ξ : I4 → ℝ} (hξ : Transverse G ds ξ) (w : TI 2) : w ∈ polT G⁻¹ ds ξ ↔ Sp (f.k ξ) (f.M w) := by
  have inj : ∀ v : I4 → ℝ, f.Fᵀ *ᵥ v = 0 ↔ v = 0 := fun v => ⟨fun h => by
    have := congrArg (fun x => f.Finvᵀ *ᵥ x) h
    simpa [mulVec_mulVec, f.invT'] using this, fun h => by rw [h, mulVec_zero]⟩
  have hv : ∀ x, f.Fᵀ *ᵥ (mI w *ᵥ (G⁻¹ *ᵥ x)) = f.M w *ᵥ (diagonal (sg f.s) *ᵥ (f.Fᵀ *ᵥ x)) := fun x => by
    rw [f.Gi, M]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have a1 : (mI w)ᵀ = mI w ↔ (f.M w)ᵀ = f.M w := by
    constructor
    · intro h; rw [M, transpose_mul, transpose_mul, transpose_transpose, h, Matrix.mul_assoc]
    · intro h
      have h2 : f.M (WithLp.toLp 2 fun p => mI w p.2 p.1) = f.M w := by
        rw [← h]; simp only [M]
        rw [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc]; rfl
      have h3 := f.M_inj h2
      exact congrArg mI h3
  have a2 : mI w *ᵥ (G⁻¹ *ᵥ ds) = 0 ↔ ∀ i, f.M w i (.inl 0) = 0 := by
    rw [← inj, hv, f.hds, funext_iff]
    refine forall_congr' fun i => ?_
    simp [mulVec, dotProduct, diagonal_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Pi.single_apply, sg, f.d0_ne, f.s_ne]
  have a3 : mI w *ᵥ (G⁻¹ *ᵥ ξ) = 0 ↔ f.M w *ᵥ f.k ξ = 0 := by
    have : diagonal (sg f.s) *ᵥ (f.Fᵀ *ᵥ ξ) = (-f.s) • f.k ξ := by
      funext i
      rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = .inl 0
      · subst hi; have := f.k0 hξ; rw [this]; change _ * f.k ξ _ = _; rw [this]; simp
      · simp [sg, hi, k]
    rw [← inj, hv, this, mulVec_smul, smul_eq_zero, or_iff_right (neg_ne_zero.2 f.s_ne)]
  have a4 : (∀ i, f.M w i (.inl 0) = 0) → (trace (G⁻¹ * mI w) = 0 ↔ trace (f.M w) = 0) := fun h => by
    have : trace (G⁻¹ * mI w) = trace (diagonal (sg f.s) * f.M w) := by
      rw [f.Gi, M, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]; simp only [Matrix.mul_assoc]
    rw [this]
    have h2 : trace (diagonal (sg f.s) * f.M w) = -f.s * trace (f.M w) := by
      simp [Matrix.trace, diagonal_mul, Fintype.sum_sum_type, Fin.sum_univ_two, sg, h]; ring
    rw [h2, mul_eq_zero, or_iff_right (neg_ne_zero.2 f.s_ne)]
  show ((mI w)ᵀ = mI w ∧ _ ∧ _ ∧ _) ↔ _
  rw [a1, a2, a3]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (a4 h2).1 h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, (a4 h2).2 h4⟩⟩

/-- the quarter turn in the chart -/
noncomputable def J (ξ : Xi G ds) : Matrix I4 I4 ℝ := (Real.sqrt (sq3 (f.k ξ.1)))⁻¹ • (f.Finvᵀ * X (f.k ξ.1) * f.Fᵀ)

theorem M_J (ξ : Xi G ds) (w : TI 2) : f.M (lmR (f.J ξ) w) = (Real.sqrt (sq3 (f.k ξ.1)))⁻¹ • (X (f.k ξ.1) * f.M w) := by
  have e : mI (lmR (f.J ξ) w) = f.J ξ * mI w := rfl
  rw [M, e, J, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  calc f.Fᵀ * (f.Finvᵀ * X (f.k ξ.1) * f.Fᵀ * mI w) * f.F = (f.Fᵀ * f.Finvᵀ) * X (f.k ξ.1) * (f.Fᵀ * mI w * f.F) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [f.invT, Matrix.one_mul]; rfl

theorem Sp_smul {k : I4 → ℝ} {M : Matrix I4 I4 ℝ} (h : Sp k M) (c : ℝ) : Sp k (c • M) :=
  ⟨by rw [transpose_smul, h.1], fun i => by rw [Matrix.smul_apply, h.2.1, smul_zero],
    by rw [smul_mulVec, h.2.2.1, smul_zero], by rw [trace_smul, h.2.2.2, smul_zero]⟩

theorem X_entry (k : I4 → ℝ) (i j) : |X k i j| ≤ Real.sqrt (sq3 k) := by
  refine Real.abs_le_sqrt ?_
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [X, sq3] <;> nlinarith [sq_nonneg (k (.inl 1)), sq_nonneg (k (.inr 0)), sq_nonneg (k (.inr 1))]

/-- **The quarter turn of the transverse blocks in `D = 4`.** -/
noncomputable def turn : Turn G ds where
  J := f.J
  mem := fun ξ w hw => by
    rw [f.mem_iff ξ.2] at hw ⊢
    rw [f.M_J]; exact Sp_smul (X_sp hw).1 _
  sq := fun ξ w hw => by
    rw [f.mem_iff ξ.2] at hw
    refine f.M_inj ?_
    have h0 := f.sq_pos ξ.2
    have h1 : f.M (-w) = -f.M w := by
      have : mI (-w) = -mI w := rfl
      rw [M, this, Matrix.mul_neg, Matrix.neg_mul]; rfl
    rw [f.M_J, f.M_J, h1, Matrix.mul_smul, smul_smul, (X_sp hw).2, smul_neg, smul_smul, ← mul_inv, Real.mul_self_sqrt h0.le,
      inv_mul_cancel₀ h0.ne', one_smul]
  c := ∑ a, ∑ b, ∑ i, ∑ j, |f.Finv a i| * |f.F j b|
  bdd := fun ξ i j => by
    have h0 := Real.sqrt_pos.2 (f.sq_pos ξ.2)
    have h1 : f.J ξ i j = ∑ b, ∑ a, f.Finv a i * ((Real.sqrt (sq3 (f.k ξ.1)))⁻¹ * X (f.k ξ.1) a b) * f.F j b := by
      rw [J, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by simp only [transpose_apply]; ring
    rw [h1, Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ => ?_))
    have h2 : |(Real.sqrt (sq3 (f.k ξ.1)))⁻¹ * X (f.k ξ.1) a b| ≤ 1 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 h0), inv_mul_le_iff₀ h0, mul_one]; exact X_entry _ _ _
    calc _ = |f.Finv a i| * |(Real.sqrt (sq3 (f.k ξ.1)))⁻¹ * X (f.k ξ.1) a b| * |f.F j b| := by rw [abs_mul, abs_mul]
      _ ≤ |f.Finv a i| * |f.F j b| := by
        refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) h2) (abs_nonneg _)
      _ ≤ ∑ j', |f.Finv a i| * |f.F j' b| := Finset.single_le_sum (f := fun j' => |f.Finv a i| * |f.F j' b|) (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i' => ∑ j', |f.Finv a i'| * |f.F j' b|) (fun _ _ => by positivity) (Finset.mem_univ i)
  nat := fun ξ Λ h1 h2 h3 => by
    let Q := f.Finv * Λ * f.F
    have hQT : Qᵀ * f.Fᵀ = f.Fᵀ * Λᵀ := by
      calc Qᵀ * f.Fᵀ = f.Fᵀ * Λᵀ * (f.Finvᵀ * f.Fᵀ) := by simp only [Q, transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [f.invT', Matrix.mul_one]
    have hQv : ∀ x, Λᵀ *ᵥ x = x → Qᵀ *ᵥ (f.Fᵀ *ᵥ x) = f.Fᵀ *ᵥ x := fun x hx => by
      rw [mulVec_mulVec, hQT, ← mulVec_mulVec, hx]
    have hFQ : f.F * Q = Λ * f.F := by
      calc f.F * (f.Finv * Λ * f.F) = (f.F * f.Finv) * Λ * f.F := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [f.inv', Matrix.one_mul]
    have hQ : Qᵀ * diagonal (sg f.s) * Q = diagonal (sg f.s) := by
      rw [← f.frame]
      calc Qᵀ * (f.Fᵀ * G * f.F) * Q = (Qᵀ * f.Fᵀ) * G * (f.F * Q) := by simp only [Matrix.mul_assoc]
        _ = f.Fᵀ * (Λᵀ * G * Λ) * f.F := by rw [hQT, hFQ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]
    have hQ0 : Qᵀ *ᵥ (Pi.single (.inl 0) 1) = Pi.single (.inl 0) 1 := by
      have := hQv ds h2
      rw [f.hds, mulVec_smul] at this
      exact smul_right_injective _ f.d0_ne this
    have hM : ∀ w, f.M (act Λ w) = Qᵀ * f.M w * Q := fun w => by
      have e : mI (act Λ w) = Λᵀ * mI w * Λ := rfl
      calc f.Fᵀ * mI (act Λ w) * f.F = (f.Fᵀ * Λᵀ) * mI w * (Λ * f.F) := by rw [e]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← hQT, ← hFQ, M]; simp only [Matrix.mul_assoc]
    rcases X_nat f.s_ne Q hQ hQ0 (f.k ξ.1) (f.k0 ξ.2) (hQv _ h3) with h | h
    · left; intro w
      refine f.M_inj ?_
      rw [f.M_J, hM, hM, f.M_J, Matrix.mul_smul, Matrix.smul_mul]
      congr 1; simp only [← Matrix.mul_assoc]; rw [h]
    · right; intro w
      have h1 : ∀ v, f.M (-v) = -f.M v := fun v => by
        have : mI (-v) = -mI v := rfl
        rw [M, this, Matrix.mul_neg, Matrix.neg_mul]; rfl
      refine f.M_inj ?_
      rw [h1, f.M_J, hM, hM, f.M_J, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]
      congr 1; simp only [← Matrix.mul_assoc]; rw [h]; simp only [Matrix.neg_mul]

end Fr
end QEG.PaperI.FieldBlock.RetWitness
