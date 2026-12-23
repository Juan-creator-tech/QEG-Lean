module

public import QEG.Unification.Chain.Signature

/-!
# The frame of a null covector of the carrier

**Starting point**: `exists_sheet` (`Signature`): the comparison of the carrier has the signature of `s η`.

* `null_frame`: at every nonzero covector `k`, null for the inverse comparison, there is a frame `P` of the carrier in which the inverse comparison is
  `−s` times the null-coordinate metric `Gm 2` and `k` is the unit null covector `dx⁺`.
* `k2_frame`, `lgen_frame`: the quadratic symbols in that frame.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.TT QEG.FPGeneral QEG.PaperI QEG.PaperII

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A null frame** at the covector `k` for the inverse comparison `M`, with sign `σ`: a basis `P`, with inverse `Q`. -/
structure NullFrame (M : Matrix ι ι ℝ) (k : ι → ℝ) (σ : ℝ) where
  P : Matrix ι (Idx 2) ℝ
  Q : Matrix (Idx 2) ι ℝ
  PQ : P * Q = 1
  QP : Q * P = 1
  metric : M = σ • (P * Gm 2 * Pᵀ)
  ray : Pᵀ *ᵥ k = kl 1

/-- the frame of a unit vector of space -/
theorem unit_frame (n : Fin 3 → ℝ) (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ u v : Fin 3 → ℝ, (∀ i j, u i * u j + v i * v j + n i * n j = if i = j then 1 else 0) ∧
      n 0 * u 0 + n 1 * u 1 + n 2 * u 2 = 0 ∧ n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0 := by
  by_cases h3 : 1 + n 2 = 0
  · have e3 : n 2 = -1 := by linarith
    have e0 : n 0 = 0 := by rw [e3] at h; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have e1 : n 1 = 0 := by rw [e3] at h; nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [e0, e1, e3]
    · simp [e0]
    · simp [e1]
  · obtain ⟨r, hr⟩ : ∃ r, r * (1 + n 2) = 1 := ⟨(1 + n 2)⁻¹, inv_mul_cancel₀ h3⟩
    set a := n 0; set b := n 1; set c := n 2
    have hs : r * (a ^ 2 + b ^ 2) = 1 - c := by linear_combination r * h + (1 - c) * hr
    refine ⟨![1 - a ^ 2 * r, -(a * b * r), -a], ![-(a * b * r), 1 - b ^ 2 * r, -b], ?_, ?_, ?_⟩
    · have e00 : (1 - a ^ 2 * r) * (1 - a ^ 2 * r) + -(a * b * r) * -(a * b * r) + a * a = 1 := by
        linear_combination (a ^ 2 * r) * hs - a ^ 2 * hr
      have e01 : (1 - a ^ 2 * r) * -(a * b * r) + -(a * b * r) * (1 - b ^ 2 * r) + a * b = 0 := by
        linear_combination (a * b * r) * hs - a * b * hr
      have e02 : (1 - a ^ 2 * r) * -a + -(a * b * r) * -b + a * c = 0 := by linear_combination a * hs
      have e11 : -(a * b * r) * -(a * b * r) + (1 - b ^ 2 * r) * (1 - b ^ 2 * r) + b * b = 1 := by
        linear_combination (b ^ 2 * r) * hs - b ^ 2 * hr
      have e12 : -(a * b * r) * -a + (1 - b ^ 2 * r) * -b + b * c = 0 := by linear_combination b * hs
      have e22 : -a * -a + -b * -b + c * c = 1 := by linear_combination h
      intro i j
      fin_cases i <;> fin_cases j
      · simpa using e00
      · simpa using e01
      · simpa using e02
      · simpa using (by linear_combination e01 : -(a * b * r) * (1 - a ^ 2 * r) + (1 - b ^ 2 * r) * -(a * b * r) + b * a = 0)
      · simpa using e11
      · simpa using e12
      · simpa using (by linear_combination e02 : -a * (1 - a ^ 2 * r) + -b * -(a * b * r) + c * a = 0)
      · simpa using (by linear_combination e12 : -a * -(a * b * r) + -b * (1 - b ^ 2 * r) + c * b = 0)
      · simpa using e22
    · show a * (1 - a ^ 2 * r) + b * -(a * b * r) + c * -a = 0
      linear_combination (-a) * hs
    · show a * -(a * b * r) + b * (1 - b ^ 2 * r) + c * -b = 0
      linear_combination (-b) * hs

/-- the null frame of the reference comparison -/
theorem eta_frame (k : Fin 4 → ℝ) (hk : k ≠ 0) (h0 : k 0 ^ 2 - k 1 ^ 2 - k 2 ^ 2 - k 3 ^ 2 = 0) :
    ∃ L : Matrix (Fin 4) (Idx 2) ℝ, L * Gm 2 * Lᵀ = -eta ∧ Lᵀ *ᵥ k = kl 1 := by
  have k0 : k 0 ≠ 0 := by
    intro h; rw [h] at h0
    apply hk; funext i
    have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
    fin_cases i <;> simp [h, h1, h2, h3]
  obtain ⟨w, hw⟩ : ∃ w, w * k 0 = 1 := ⟨(k 0)⁻¹, inv_mul_cancel₀ k0⟩
  let n : Fin 3 → ℝ := ![k 1 * w, k 2 * w, k 3 * w]
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    show (k 1 * w) ^ 2 + (k 2 * w) ^ 2 + (k 3 * w) ^ 2 = 1
    linear_combination (-w ^ 2) * h0 + (w * k 0 + 1) * hw
  obtain ⟨u, v, h1, h2, h3⟩ := unit_frame n hn
  have kn : k 1 = k 0 * n 0 ∧ k 2 = k 0 * n 1 ∧ k 3 = k 0 * n 2 := by
    refine ⟨?_, ?_, ?_⟩
    · show k 1 = k 0 * (k 1 * w); linear_combination (-k 1) * hw
    · show k 2 = k 0 * (k 2 * w); linear_combination (-k 2) * hw
    · show k 3 = k 0 * (k 3 * w); linear_combination (-k 3) * hw
  let L : Matrix (Fin 4) (Idx 2) ℝ := Matrix.of fun i μ => Sum.elim
    (![(![w / 2, w / 2 * n 0, w / 2 * n 1, w / 2 * n 2] : Fin 4 → ℝ) i, (![-k 0, k 0 * n 0, k 0 * n 1, k 0 * n 2] : Fin 4 → ℝ) i] : Fin 2 → ℝ)
    (![(![0, u 0, u 1, u 2] : Fin 4 → ℝ) i, (![0, v 0, v 1, v 2] : Fin 4 → ℝ) i] : Fin 2 → ℝ) μ
  have a00 := h1 0 0; have a01 := h1 0 1; have a02 := h1 0 2; have a11 := h1 1 1; have a12 := h1 1 2; have a22 := h1 2 2
  have a10 := h1 1 0; have a20 := h1 2 0; have a21 := h1 2 1
  simp only [Fin.isValue, ite_true, Fin.reduceEq, ite_false] at a00 a01 a02 a11 a12 a22 a10 a20 a21
  refine ⟨L, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [L, Matrix.mul_apply, Gm, G, Fintype.sum_sum_type, Fin.sum_univ_two, eta, transpose_apply, Matrix.of_apply] <;> simp
    all_goals first
      | linear_combination (-1) * hw
      | linear_combination (0 : ℝ) * hw
      | linear_combination a00 + (n 0 * n 0) * hw
      | linear_combination a01 + (n 0 * n 1) * hw
      | linear_combination a02 + (n 0 * n 2) * hw
      | linear_combination a10 + (n 1 * n 0) * hw
      | linear_combination a11 + (n 1 * n 1) * hw
      | linear_combination a12 + (n 1 * n 2) * hw
      | linear_combination a20 + (n 2 * n 0) * hw
      | linear_combination a21 + (n 2 * n 1) * hw
      | linear_combination a22 + (n 2 * n 2) * hw
  · obtain ⟨k1, k2, k3⟩ := kn
    funext μ
    rcases μ with a | A
    · fin_cases a
      · simp [L, Matrix.mulVec, transpose_apply, dotProduct, Fin.sum_univ_four, kl, k1, k2, k3]
        linear_combination (w * k 0 / 2) * hn + hw
      · simp [L, Matrix.mulVec, transpose_apply, dotProduct, Fin.sum_univ_four, kl, k1, k2, k3]
        linear_combination (k 0 ^ 2) * hn
    · fin_cases A
      · simp [L, Matrix.mulVec, transpose_apply, dotProduct, Fin.sum_univ_four, kl, k1, k2, k3]
        linear_combination (k 0) * h2
      · simp [L, Matrix.mulVec, transpose_apply, dotProduct, Fin.sum_univ_four, kl, k1, k2, k3]
        linear_combination (k 0) * h3

theorem Gm_sq : Gm 2 * Gm 2 = 1 := by
  ext i j
  rcases i with a | A <;> rcases j with b | B <;>
    simp [Matrix.mul_apply, Gm, G, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  fin_cases a <;> fin_cases b <;> simp

/-- **The null frame of the carrier**: the inverse comparison is `−s Gm` and the covector is `dx⁺`. -/
theorem null_frame {s : ℝ} (hs : s ^ 2 = 1) {g : M4} (h : OnSheet s g) (k : Fin 4 → ℝ) (hk : k ≠ 0) (h0 : k2 g⁻¹ k = 0) :
    Nonempty (NullFrame g⁻¹ k (-s)) := by
  have hs' : s * s = 1 := by rw [← sq]; exact hs
  obtain ⟨B, hB, hg⟩ := h
  have hB' : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have hBt : IsUnit Bᵀ.det := by rwa [det_transpose]
  have hi : g⁻¹ = s • (B⁻¹ * eta * (B⁻¹)ᵀ) := by
    apply inv_eq_right_inv
    rw [hg, transpose_nonsing_inv]
    calc Bᵀ * (s • eta) * B * (s • (B⁻¹ * eta * Bᵀ⁻¹)) = (s * s) • (Bᵀ * eta * (B * B⁻¹) * eta * Bᵀ⁻¹) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hs', one_smul, mul_nonsing_inv _ hB', Matrix.mul_one, Matrix.mul_assoc Bᵀ, eta_sq, Matrix.mul_one, mul_nonsing_inv _ hBt]
  set k' := (B⁻¹)ᵀ *ᵥ k with hk'
  have hk0 : k' ≠ 0 := fun h => hk (by
    have := congrArg (fun x => Bᵀ *ᵥ x) h
    simpa [hk', mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ hB'] using this)
  have hq : k' 0 ^ 2 - k' 1 ^ 2 - k' 2 ^ 2 - k' 3 ^ 2 = 0 := by
    have h1 : k2 g⁻¹ k = s * (k' ⬝ᵥ eta *ᵥ k') := by
      rw [k2, hi, smul_mulVec, dotProduct_smul, smul_eq_mul, hk', ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec k B⁻¹, mulVec_transpose]
    rw [h1] at h0
    have h2 : k' ⬝ᵥ eta *ᵥ k' = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h] at hs; norm_num at hs
      · exact h
    simp [eta, mulVec_diagonal, dotProduct, Fin.sum_univ_four] at h2
    linarith
  obtain ⟨L, h1, h2⟩ := eta_frame k' hk0 hq
  have hP : B⁻¹ * L * (Gm 2 * Lᵀ * -(eta * B)) = 1 := by
    calc B⁻¹ * L * (Gm 2 * Lᵀ * -(eta * B)) = B⁻¹ * (L * Gm 2 * Lᵀ) * -(eta * B) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (eta * eta) * B := by rw [h1]; simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
      _ = 1 := by rw [eta_sq, Matrix.mul_one, nonsing_inv_mul _ hB']
  refine ⟨⟨B⁻¹ * L, Gm 2 * Lᵀ * -(eta * B), hP, (mul_eq_one_comm_of_card_eq _ _ _ (by simp [Idx])).1 hP, ?_, ?_⟩⟩
  · rw [hi, transpose_mul]
    calc s • (B⁻¹ * eta * (B⁻¹)ᵀ) = -s • (B⁻¹ * (L * Gm 2 * Lᵀ) * (B⁻¹)ᵀ) := by
          rw [h1]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  · rw [transpose_mul, ← mulVec_mulVec]; exact h2

section frame
variable {M : Matrix ι ι ℝ} {k : ι → ℝ} {σ : ℝ}

theorem dot_frame (F : NullFrame M k σ) (x y : ι → ℝ) : x ⬝ᵥ M *ᵥ y = σ * ((F.Pᵀ *ᵥ x) ⬝ᵥ Gm 2 *ᵥ (F.Pᵀ *ᵥ y)) := by
  conv_lhs => rw [F.metric]
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x F.P, ← mulVec_transpose]

theorem tr_frame (F : NullFrame M k σ) (H : Matrix ι ι ℝ) : trace (M * H) = σ * trace (Gm 2 * (F.Pᵀ * H * F.P)) := by
  conv_lhs => rw [F.metric]
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc, trace_mul_comm (F.P * Gm 2), ← Matrix.mul_assoc, trace_mul_comm _ (Gm 2)]

/-- **The general quadratic symbol in the null frame.** -/
theorem lgen_frame (F : NullFrame M k σ) (a : Fin 4 → ℝ) (H : Matrix ι ι ℝ) :
    Lgen (M := M) a k H = σ ^ 3 * Lgen (M := Gm 2) a (kl 1) (F.Pᵀ * H * F.P) := by
  have e1 : ∀ x y : ι → ℝ, x ⬝ᵥ M *ᵥ y = σ * ((F.Pᵀ *ᵥ x) ⬝ᵥ Gm 2 *ᵥ (F.Pᵀ *ᵥ y)) := dot_frame F
  have eM : ∀ y : ι → ℝ, M *ᵥ y = σ • (F.P *ᵥ (Gm 2 *ᵥ (F.Pᵀ *ᵥ y))) := fun y => by
    conv_lhs => rw [F.metric]
    rw [smul_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hk2 : k2 M k = σ * k2 (Gm 2) (kl 1) := by rw [k2, e1, F.ray]; rfl
  have hv : F.Pᵀ *ᵥ (H *ᵥ (M *ᵥ k)) = σ • ((F.Pᵀ * H * F.P) *ᵥ (Gm 2 *ᵥ kl 1)) := by
    rw [eM, F.ray, mulVec_smul, mulVec_smul]; simp only [mulVec_mulVec, Matrix.mul_assoc]
  have h2 : I2 M k H = σ ^ 3 * I2 (Gm 2) (kl 1) (F.Pᵀ * H * F.P) := by
    unfold I2
    rw [e1, hv, mulVec_smul, smul_dotProduct, dotProduct_smul]; simp only [smul_eq_mul]; ring
  have h1 : trace (M * H * M * H) = σ ^ 2 * trace (Gm 2 * (F.Pᵀ * H * F.P) * Gm 2 * (F.Pᵀ * H * F.P)) := by
    have : M * H * M * H = M * (H * M * H) := by simp only [Matrix.mul_assoc]
    have h : F.Pᵀ * (H * M * H) * F.P = σ • ((F.Pᵀ * H * F.P) * Gm 2 * (F.Pᵀ * H * F.P)) := by
      have : ∀ N, N = σ • (F.P * Gm 2 * F.Pᵀ) → F.Pᵀ * (H * N * H) * F.P = σ • ((F.Pᵀ * H * F.P) * Gm 2 * (F.Pᵀ * H * F.P)) := by
        rintro N rfl
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      exact this M F.metric
    rw [this, tr_frame F, h, Matrix.mul_smul, trace_smul, smul_eq_mul]
    simp only [Matrix.mul_assoc]; ring
  have h3 : (M *ᵥ k) ⬝ᵥ (H *ᵥ (M *ᵥ k)) = σ ^ 2 * ((Gm 2 *ᵥ kl 1) ⬝ᵥ ((F.Pᵀ * H * F.P) *ᵥ (Gm 2 *ᵥ kl 1))) := by
    rw [eM, F.ray, smul_dotProduct, mulVec_smul, dotProduct_smul, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [smul_eq_mul, mulVec_mulVec, Matrix.mul_assoc]; ring
  unfold Lgen
  rw [h2]
  unfold I1 I3 I4
  rw [hk2, h1, h3, tr_frame F]
  ring

end frame

end QEG.Unification.Chain
