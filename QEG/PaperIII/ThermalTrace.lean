module

public import Mathlib

/-!
# Paper III, §9: the thermal trace, record entropy and KMS temperature

* `schur_scalarization` (Lemma 9.1): the trace block of the inverse of
  `[[A, B], [C, D]]` is the inverse of the Schur kernel `A - B D⁻¹ C`.
* `thermal_trace_ratio` (Thm. 9.2): `F_T = (1/k_T(α))/(1/k_T(0)) = k_T(0)/k_T(α)`.
* `prepared_trace_contact` (Thm. 9.3): `α k₀ (b gᵀ + g bᵀ) = √3 α k₀ bbᵀ` on the frame record.
* `unit_generator_unique` (Thm. 9.4): a unit vector of an oriented line is unique.
* `gibbs_variational`, `uniform_record_entropy` (Thm. 9.6): `s(p) - β⟨E⟩_p ≤ log Z` for every
  record distribution, with equality at the Gibbs weights, and `s = log Ω` on `Ω` equiprobable
  unit records.
* `kms_condition` (Thm. 9.8): the Gibbs state satisfies `ω(A σ_{iβ}(B)) = ω(BA)`.
* `det_exp_spectral`, `trace_record_entropy`, `record_composition` (Lemmas 9.9, 9.10):
  `det e^L = e^{tr L}`, so `Δs_R = ½ log(det G_f/det G_i) = ½ tr L`, and commuting records
  compose additively.
* `unit_trace_record` (Thm. 9.11): `L = b_Θ` has `‖L‖_HS = 1`, `Δs_R = √3/2` and
  `(1/3) tr L = 1/√3 = (2/3) Δs_R`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

/-! ## Scalarization of the trace compliance -/

theorem schur_scalarization {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hD : IsUnit D.det) (hS : IsUnit (A - B * D⁻¹ * C).det) :
    ((fromBlocks A B C D)⁻¹).toBlocks₁₁ = (A - B * D⁻¹ * C)⁻¹ := by
  let := D.invertibleOfIsUnitDet hD
  let : Invertible (A - B * ⅟D * C) := by
    rw [invOf_eq_nonsing_inv]; exact (A - B * D⁻¹ * C).invertibleOfIsUnitDet hS
  let := fromBlocks₂₂Invertible A B C D
  rw [← invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq, toBlocks_fromBlocks₁₁, invOf_eq_nonsing_inv,
    invOf_eq_nonsing_inv]

theorem thermal_trace_ratio (k0 kα : ℝ) (h0 : k0 ≠ 0) (hα : kα ≠ 0) :
    kα⁻¹ / k0⁻¹ = k0 / kα := by
  field_simp

theorem prepared_trace_contact (α k0 : ℝ) :
    let b : Fin 3 → ℝ := fun _ => (Real.sqrt 3)⁻¹
    let g : Fin 3 → ℝ := fun _ => 1 / 2
    (α * k0) • (vecMulVec b g + vecMulVec g b) = (Real.sqrt 3 * α * k0) • vecMulVec b b := by
  intro b g
  ext i j
  simp [b, g, vecMulVec_apply]
  field_simp
  ring

theorem unit_generator_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : E) (D : E →ₗ[ℝ] ℝ) (t : ℝ) (hb : ‖b‖ = 1) (hDb : 0 < D b) (ht : ‖t • b‖ = 1)
    (hDt : 0 < D (t • b)) : t • b = b := by
  rw [norm_smul, hb, mul_one, Real.norm_eq_abs] at ht
  rw [map_smul, smul_eq_mul] at hDt
  have htpos : 0 < t := by
    by_contra h; push Not at h; nlinarith
  rw [abs_of_pos htpos] at ht
  rw [ht, one_smul]

/-! ## Record entropy and the Gibbs bridge -/

theorem gibbs_variational {N : Type*} [Fintype N] [Nonempty N] (E : N → ℝ) (β : ℝ)
    (p : N → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1) :
    let Z := ∑ a, Real.exp (-β * E a)
    let q : N → ℝ := fun a => Real.exp (-β * E a) / Z
    (-∑ a, p a * Real.log (p a)) - β * ∑ a, p a * E a ≤ Real.log Z ∧
    (-∑ a, q a * Real.log (q a)) - β * ∑ a, q a * E a = Real.log Z := by
  intro Z q
  have hZ : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  have hq : ∀ a, 0 < q a := fun a => div_pos (Real.exp_pos _) hZ
  have hqsum : ∑ a, q a = 1 := by
    simp only [q, ← Finset.sum_div]; exact div_self hZ.ne'
  have hlogq : ∀ a, Real.log (q a) = -β * E a - Real.log Z := by
    intro a; simp only [q]; rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  constructor
  · have hterm : ∀ a, p a * (Real.log (q a) - Real.log (p a)) ≤ q a - p a := by
      intro a
      rcases (hp a).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul, sub_zero]; exact (hq a).le
      · rw [← Real.log_div (hq a).ne' hpos.ne']
        have := Real.log_le_sub_one_of_pos (div_pos (hq a) hpos)
        calc p a * Real.log (q a / p a) ≤ p a * (q a / p a - 1) :=
              mul_le_mul_of_nonneg_left this hpos.le
          _ = q a - p a := by field_simp
    have hsum' : ∑ a, p a * (Real.log (q a) - Real.log (p a)) ≤ 0 := by
      calc _ ≤ ∑ a, (q a - p a) := Finset.sum_le_sum (fun a _ => hterm a)
        _ = 0 := by rw [Finset.sum_sub_distrib, hqsum, hsum, sub_self]
    simp only [hlogq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum] at hsum'
    have : ∑ a, p a * (-β * E a) = -β * ∑ a, p a * E a := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    rw [this] at hsum'
    linarith
  · simp only [hlogq, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hqsum]
    have : ∑ a, q a * (-β * E a) = -β * ∑ a, q a * E a := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    rw [this]; ring

theorem uniform_record_entropy (Ω : ℕ) (hΩ : 0 < Ω) :
    -∑ _a : Fin Ω, (1 / (Ω : ℝ)) * Real.log (1 / Ω) = Real.log Ω := by
  have : (0 : ℝ) < Ω := by exact_mod_cast hΩ
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
    Real.log_inv]
  field_simp

/-! ## KMS condition -/

theorem kms_condition {n : Type*} [Fintype n] [DecidableEq n] (E : n → ℝ) (β Z : ℝ)
    (A B : Matrix n n ℝ) :
    let p : n → ℝ := fun a => Real.exp (-β * E a) / Z
    (diagonal p * A * (diagonal (fun a => Real.exp (-β * E a)) * B *
      diagonal (fun a => Real.exp (β * E a)))).trace = (diagonal p * B * A).trace := by
  intro p
  set u : n → ℝ := fun a => Real.exp (-β * E a)
  set w : n → ℝ := fun a => Real.exp (β * E a)
  have hwp : diagonal w * diagonal p = Z⁻¹ • (1 : Matrix n n ℝ) := by
    rw [diagonal_mul_diagonal, smul_one_eq_diagonal]
    congr 1; funext a
    simp only [w, p]
    rw [mul_div_assoc', ← Real.exp_add]; ring_nf; rw [Real.exp_zero, one_mul]
  have hpu : diagonal p = Z⁻¹ • diagonal u := by
    rw [← diagonal_smul]; congr 1; funext a; simp only [p, u, Pi.smul_apply, smul_eq_mul]; ring
  calc (diagonal p * A * (diagonal u * B * diagonal w)).trace
      = (diagonal w * (diagonal p * A * (diagonal u * B))).trace := by
        have h : diagonal p * A * (diagonal u * B * diagonal w) =
            (diagonal p * A * (diagonal u * B)) * diagonal w := by simp only [Matrix.mul_assoc]
        rw [h, trace_mul_comm]
    _ = ((diagonal w * diagonal p) * (A * (diagonal u * B))).trace := by
        simp only [Matrix.mul_assoc]
    _ = Z⁻¹ * (A * (diagonal u * B)).trace := by
        rw [hwp, smul_mul_assoc, Matrix.one_mul, trace_smul, smul_eq_mul]
    _ = Z⁻¹ * (diagonal u * B * A).trace := by rw [trace_mul_comm]
    _ = (diagonal p * B * A).trace := by
        rw [hpu, smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul]

/-! ## The finite trace record -/

theorem det_exp_spectral {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (hU : IsUnit U) (ℓ : n → ℝ) :
    (NormedSpace.exp (U * diagonal ℓ * U⁻¹)).det = Real.exp (U * diagonal ℓ * U⁻¹).trace := by
  rw [Matrix.exp_conj U _ hU, det_conj hU, trace_conj hU, Matrix.exp_diagonal, det_diagonal,
    trace_diagonal, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.exp_eq_exp_ℝ]
  exact Pi.coe_exp ℓ i

/-- The record of a finite homogeneous change `G_f = S e^L S` from `G_i = S S`, with the
symmetric logarithm `L = U diag(ℓ) U⁻¹`: `Δs_R = ½ log(det G_f / det G_i) = ½ tr L`. -/
theorem trace_record_entropy {n : Type*} [Fintype n] [DecidableEq n] (S U : Matrix n n ℝ)
    (hS : S.det ≠ 0) (hU : IsUnit U) (ℓ : n → ℝ) :
    let L := U * diagonal ℓ * U⁻¹
    (1 / 2) * Real.log ((S * NormedSpace.exp L * S).det / (S * S).det) = (1 / 2) * L.trace := by
  intro L
  have hdet : (S * NormedSpace.exp L * S).det / (S * S).det = (NormedSpace.exp L).det := by
    rw [det_mul, det_mul, det_mul]
    field_simp
  rw [hdet, det_exp_spectral U hU ℓ, Real.log_exp]

/-- Commuting records compose additively: in a frame orthonormal for `G_i`, the first change
gives `G₁ = e^{L₁}` with square root `e^{L₁/2}`, and the second change, taken relative to the
frame it starts from, gives `e^{L₁/2} e^{L₂} e^{L₁/2} = e^{L₁ + L₂}`. -/
theorem record_composition {n : Type*} [Fintype n] [DecidableEq n] (L₁ L₂ : Matrix n n ℝ)
    (h : Commute L₁ L₂) :
    NormedSpace.exp ((1 / 2 : ℝ) • L₁) * NormedSpace.exp ((1 / 2 : ℝ) • L₁) =
      NormedSpace.exp L₁ ∧
    NormedSpace.exp ((1 / 2 : ℝ) • L₁) * NormedSpace.exp L₂ *
      NormedSpace.exp ((1 / 2 : ℝ) • L₁) = NormedSpace.exp (L₁ + L₂) := by
  have hc : Commute ((1 / 2 : ℝ) • L₁) L₂ := h.smul_left _
  have hh : Commute ((1 / 2 : ℝ) • L₁) ((1 / 2 : ℝ) • L₁) := Commute.refl _
  have hsplit : L₁ = (1 / 2 : ℝ) • L₁ + (1 / 2 : ℝ) • L₁ := by
    rw [← add_smul]; norm_num
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ hh, ← hsplit]
  · rw [← Matrix.exp_add_of_commute _ _ hc, ← Matrix.exp_add_of_commute _ _
      ((hh.add_left hc.symm).symm.symm)]
    congr 1
    conv_rhs => rw [hsplit]
    abel

/-- The unit record `L = b_Θ = 3^{-1/2} I`. -/
theorem unit_trace_record :
    let L : Matrix (Fin 3) (Fin 3) ℝ := (Real.sqrt 3)⁻¹ • 1
    (L * L).trace = 1 ∧ L.trace = Real.sqrt 3 ∧ (1 / 2) * L.trace = Real.sqrt 3 / 2 ∧
      (1 / 3) * L.trace = 1 / Real.sqrt 3 ∧ 1 / Real.sqrt 3 = (2 / 3) * (Real.sqrt 3 / 2) := by
  intro L
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hss : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htr : L.trace = Real.sqrt 3 := by
    simp only [L, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
    field_simp; push_cast; linarith [hss]
  refine ⟨?_, htr, by rw [htr]; ring, by rw [htr]; field_simp; linarith [hss], ?_⟩
  · simp only [L, smul_mul_smul_comm, Matrix.one_mul, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul]
    field_simp; push_cast; linarith [hss]
  · field_simp; linarith [hss]

end QEG.PaperIII
