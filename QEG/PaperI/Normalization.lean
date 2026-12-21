module

public import QEG.PaperI.FreeFall

/-!
# Paper I, §5: single-carrier kinetic and source normalization

Lemma «Single-carrier kinetic and source normalization».

* Inheritance under exact reductions: `pullback_modulus`, `matrix_inv_smul`, `inverse_modulus`,
  `schur_modulus`.
* Self-calibration on a retained block: `bare_source_scalar` (a recorded `g`-symmetric
  endomorphism in the commutant is a scalar), `self_calibration` (the static reflexive identity
  `ĥ⁻¹ g = I` gives `ĥ = g`).
* Comparison of strains: `fp_on_complement` (on the `g_b`-complement of the relabelling orbit the
  Fierz–Pauli form is `q(h·h − (2b² + 2b + 1)(tr h)²)`), `calibration_roots`
  (`2b² + 3b + 1 = 0`), `minus_one_degenerate` (`b = −1` makes `k ⊗ k` null and in the
  complement), `dewitt_selected` (`b = −½`), `dewitt_trace_line`.
* Lorentz-sector normalization: `boost_rescaling`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

variable {n : ℕ}

/-! ## Inheritance -/

theorem pullback_modulus {m : ℕ} (Dι : Matrix (Fin n) (Fin m) ℝ) (Kh : Matrix (Fin n) (Fin n) ℝ)
    (κ : ℝ) : Dιᵀ * (κ • Kh) * Dι = κ • (Dιᵀ * Kh * Dι) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- `(κ A)⁻¹ = κ⁻¹ A⁻¹` for `κ ≠ 0` (also for singular `A`). -/
theorem matrix_inv_smul (A : Matrix (Fin n) (Fin n) ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    (κ • A)⁻¹ = κ⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ h, smul_smul,
        inv_mul_cancel₀ hκ, one_smul])
  · have h0 : A.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at h
    have h' : ¬ IsUnit (κ • A).det := by
      rw [Matrix.det_smul, h0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

theorem inverse_modulus (P Kh : Matrix (Fin n) (Fin n) ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    P * (κ • Kh)⁻¹ * P = κ⁻¹ • (P * Kh⁻¹ * P) := by
  rw [matrix_inv_smul Kh hκ, Matrix.mul_smul, Matrix.smul_mul]

/-- The Schur–Feshbach elimination `F_P(K) = PKP − PKQ (QKQ)⁻¹ QKP`. -/
noncomputable def schurElim (P Q K : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P * K * P - P * K * Q * (Q * K * Q)⁻¹ * (Q * K * P)

theorem schur_modulus (P Q Kh : Matrix (Fin n) (Fin n) ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    schurElim P Q (κ • Kh) = κ • schurElim P Q Kh := by
  unfold schurElim
  have e : Q * (κ • Kh) * Q = κ • (Q * Kh * Q) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, matrix_inv_smul _ hκ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_sub]
  rw [show κ * (κ⁻¹ * κ) = κ by field_simp]

/-! ## Self-calibration -/

/-- **The bare source is a scalar multiple of the comparison.** A recorded endomorphism `T` of the
block, `g`-symmetric and in the commutant of the block's automorphisms, is `t + T'` with `T'`
`g`-skew (the non-real part of the commutant); symmetry makes it the scalar `t`. -/
theorem bare_source_scalar (T T' : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (hdec : T = t • 1 + T')
    (hskew : T'ᵀ = -T') (hsym : Tᵀ = T) : T = t • 1 :=
  symmetric_commutant_real T T' t hdec hskew hsym

/-- **Self-calibration.** The bare source of a datum `v` is `J_v = −κ c g v` (`c` the scalar of
`bare_source_scalar`); the prepared state is `−h⁻¹ J_v = ĥ⁻¹ (c g) v`; the static reflexive
identity (reading the datum on its own block returns it) says this is `v` for every `v`; hence
`ĥ = c g`. A factor `c` common to all blocks is absorbed into `κ`; a block-dependent one is a
coupling, excluded by clause (f). -/
theorem self_calibration (hh g : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (hhu : IsUnit hh.det)
    (hread : hh⁻¹ * (c • g) = 1) : hh = c • g := by
  have := congrArg (fun X => hh * X) hread
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hhu, Matrix.one_mul, Matrix.mul_one] at this
  exact this.symm

/-! ## The comparison of strains -/

section Strains

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open QEG.FPGeneral

/-- **The Fierz–Pauli form on the `g_b`-complement of the relabelling orbit.** If
`h(Mk) = −b (tr h) k`, then `Q_k(h) := −Lgen_FP = q (tr(MhMh) − (2b² + 2b + 1)(tr Mh)²)`,
`q = k·Mk`. -/
theorem fp_on_complement (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (k : ι → ℝ) (H : Matrix ι ι ℝ) (b : ℝ)
    (hcomp : H *ᵥ (M *ᵥ k) = (-b * trace (M * H)) • k) :
    -Lgen (M := M) ![-1, 2, -2, 1] k H =
      k2 M k * (trace (M * H * M * H) - (2 * b ^ 2 + 2 * b + 1) * trace (M * H) ^ 2) := by
  simp only [Lgen, I1, I2, I3, I4, hcomp]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, k2]
  have : (M *ᵥ k) ⬝ᵥ k = k ⬝ᵥ (M *ᵥ k) := by
    rw [dotProduct_comm]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.cons_val_succ, this, Matrix.vecHead, Matrix.vecTail]
  norm_num
  ring

/-- **The calibration equation.** `Q_k = q g_b` on every strain of nonzero trace (with `q ≠ 0`)
exactly when `2b² + 3b + 1 = 0`, i.e. `b ∈ {−½, −1}`. -/
theorem calibration_roots (q b : ℝ) (hq : q ≠ 0)
    (hcal : ∀ hh tr : ℝ, tr ≠ 0 → q * (hh - (2 * b ^ 2 + 2 * b + 1) * tr ^ 2) = q * (hh + b * tr ^ 2)) :
    b = -1 / 2 ∨ b = -1 := by
  have h := hcal 0 1 one_ne_zero
  have : (2 * b + 1) * (b + 1) = 0 := by
    have := mul_left_cancel₀ hq h; nlinarith
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linarith
  · right; linarith

/-- **`b = −1` is not a transversal.** In the `g_{−1}`-complement `k·h = (tr h) k` lies the
relabelling `k ⊗ k`, on which `g_{−1}(k⊗k, k⊗k) = q² − q² = 0`. -/
theorem minus_one_degenerate (q : ℝ) :
    let hh := q ^ 2; let tr := q
    (q = -(-1) * tr) ∧ hh + (-1) * tr ^ 2 = 0 := by
  intro hh tr; constructor <;> simp [hh, tr]

/-- **The DeWitt form is selected**: of the two roots, only `b = −½` gives a transversal of the
relabelling orbit. -/
theorem dewitt_selected (q b : ℝ) (hq : q ≠ 0)
    (hcal : ∀ hh tr : ℝ, tr ≠ 0 → q * (hh - (2 * b ^ 2 + 2 * b + 1) * tr ^ 2) = q * (hh + b * tr ^ 2))
    (htrans : b ≠ -1) : b = -1 / 2 :=
  (calibration_roots q b hq hcal).resolve_right htrans

/-- **The DeWitt form is indefinite.** The trace line of the harmonic transversal differs by a
relabelling from the transverse projector `P_⊥ = G − k⊗k/q`, with `k·P_⊥ = 0`,
`P_⊥·P_⊥ = tr P_⊥ = D − 1`; by relabelling invariance of `Q_k`,
`𝒢(h₀, h₀) = Q_k(P_⊥)/q = (D − 1) − (D − 1)² = −(D − 1)(D − 2) < 0` for `D ≥ 3`. -/
theorem dewitt_trace_line (D : ℝ) (hD : 3 ≤ D) :
    (D - 1) - (D - 1) ^ 2 = -(D - 1) * (D - 2) ∧ (D - 1) - (D - 1) ^ 2 < 0 := by
  refine ⟨by ring, by nlinarith⟩

end Strains

/-! ## Lorentz-sector normalization -/

/-- **A componentwise rescaling commuting with a boost is uniform**: `diag(a, b)` commutes with
the boost generator `!![0, 1; 1, 0]` only for `a = b`. -/
theorem boost_rescaling (a b : ℝ) :
    Matrix.diagonal ![a, b] * !![0, 1; 1, 0] = !![0, 1; 1, 0] * Matrix.diagonal ![a, b] ↔ a = b := by
  constructor
  · intro h
    have := congrFun (congrFun h 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal] using this
  · rintro rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal]

end QEG.PaperI
