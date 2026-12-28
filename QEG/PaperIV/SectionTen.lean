module

public import Mathlib
public import QEG.PaperIII.CubeCochain
public import QEG.PaperIV.Series

/-!
# Paper IV, Section 10: incidence traces and the boundary Cayley ratio

* `frame_projector`: `C = Σₐ eₐ⊗eₐ` of an orthonormal frame is a symmetric idempotent.
* `frame_residue_trace`: with `K̂ eₐ = r_V eₐ`, `Tr(K̂ C) = r_V · r` (residue one gives `r`).
* `cayley_ratio`: `a₋/a₊ = (1 − z)/(1 + z)` for `p = zq`, `q ≠ 0`, `|z| < 1`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.SectionTen

theorem frame_projector {n r : ℕ} (e : Fin r → Fin n → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) :
    let C := ∑ a, vecMulVec (e a) (e a)
    Cᵀ = C ∧ C * C = C := by
  intro C
  refine ⟨?_, ?_⟩
  · simp only [C, transpose_sum, transpose_vecMulVec]
  · simp only [C, Finset.sum_mul, Finset.mul_sum, vecMulVec_mul_vecMulVec, he, ite_smul, one_smul,
      zero_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]; simp

theorem trace_mul_vecMulVec {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    (K * vecMulVec v w).trace = w ⬝ᵥ (K *ᵥ v) := by
  simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
  congr 1; ext i; congr 1; ext j; ring

theorem frame_residue_trace {n r : ℕ} (e : Fin r → Fin n → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (K : Matrix (Fin n) (Fin n) ℝ) (rV : ℝ)
    (hK : ∀ a, K *ᵥ e a = rV • e a) :
    (K * ∑ a, vecMulVec (e a) (e a)).trace = rV * r := by
  rw [Finset.mul_sum, trace_sum]
  have : ∀ a, (K * vecMulVec (e a) (e a)).trace = rV := by
    intro a
    rw [trace_mul_vecMulVec, hK, dotProduct_smul, he, if_pos rfl, smul_eq_mul, mul_one]
  simp [this, Finset.sum_const, Finset.card_univ, mul_comm]

/-- **`C_P = P`**: for a symmetric `P` fixing an orthonormal frame `eₐ` whose span contains the
range of `P`, `P = Σₐ eₐ⊗eₐ`. -/
theorem frame_eq_projector {n r : ℕ} (e : Fin r → Fin n → ℝ)
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : Pᵀ = P) (hfix : ∀ a, P *ᵥ e a = e a)
    (hspan : ∀ v, ∃ c : Fin r → ℝ, P *ᵥ v = ∑ a, c a • e a) :
    P = ∑ a, vecMulVec (e a) (e a) := by
  have hC : ∀ v, (∑ a, vecMulVec (e a) (e a)) *ᵥ v = ∑ a, (e a ⬝ᵥ v) • e a := by
    intro v; rw [sum_mulVec]; refine Finset.sum_congr rfl fun a _ => ?_
    ext i; simp [vecMulVec_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  have hdot : ∀ a v, e a ⬝ᵥ (P *ᵥ v) = e a ⬝ᵥ v := by
    intro a v
    rw [dotProduct_mulVec, ← mulVec_transpose, hP, hfix]
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [hC]
  obtain ⟨c, hc⟩ := hspan v
  have hcoef : ∀ a, e a ⬝ᵥ v = c a := by
    intro a
    rw [← hdot, hc, dotProduct_sum]
    simp only [dotProduct_smul, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hcoef]; exact hc

theorem cayley_ratio {q z : ℝ} (hq : q ≠ 0) (hz : |z| < 1) :
    (q - z * q) / (q + z * q) = (1 - z) / (1 + z) := by
  have h1 : 1 + z ≠ 0 := by
    have := (abs_lt.mp hz).1; intro h; linarith
  rw [show q - z * q = (1 - z) * q by ring, show q + z * q = (1 + z) * q by ring,
    mul_div_mul_right _ _ hq]


/-- **Proposition 14.1 (single elimination)**: substituting `a = J u` in the Schur form gives the
reduced block `Jᵀ(K_aa − K_aq K_qq⁻¹ K_qa)J` on `u`. -/
theorem single_elimination {m k l : Type*} [Fintype m] [Fintype k] [Fintype l]
    (Kaa : Matrix m m ℝ) (Kaq : Matrix m k ℝ) (S : Matrix k k ℝ) (J : Matrix m l ℝ) (u : l → ℝ) :
    (J *ᵥ u) ⬝ᵥ ((Kaa - Kaq * S * Kaqᵀ) *ᵥ (J *ᵥ u))
      = u ⬝ᵥ ((Jᵀ * (Kaa - Kaq * S * Kaqᵀ) * J) *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec]
  rw [dotProduct_comm]


/-- **Bridge to the characters of Paper III Thm 8.21** (row 7344): `F_E/F_B = r` and
`F_μ = (1+3α)/(1−α)` for the definitions `QEG.PaperIII.FE`, `FB`, `Fmu`. -/
theorem core_bridge {a : ℝ} (ha : 0 < a) :
    QEG.PaperIII.FE a / QEG.PaperIII.FB a = QEG.PaperIV.coreR a ∧
    QEG.PaperIII.Fmu a = (1 + 3 * a) / (1 - a) := by
  refine ⟨?_, rfl⟩
  unfold QEG.PaperIII.FE QEG.PaperIII.FB QEG.PaperIV.coreR
  have h1 : (0:ℝ) < 1 + 2 * a := by linarith
  have h2 : (0:ℝ) < 1 + 3 * a := by linarith
  have h3 : (0:ℝ) < 1 + 4 * a := by linarith
  have h4 : (0:ℝ) < 1 + 5 * a + 6 * a ^ 2 := by positivity
  field_simp
  ring

end QEG.PaperIV.SectionTen
