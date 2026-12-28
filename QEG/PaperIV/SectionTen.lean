module

public import Mathlib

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

theorem cayley_ratio {q z : ℝ} (hq : q ≠ 0) (hz : |z| < 1) :
    (q - z * q) / (q + z * q) = (1 - z) / (1 + z) := by
  have h1 : 1 + z ≠ 0 := by
    have := (abs_lt.mp hz).1; intro h; linarith
  rw [show q - z * q = (1 - z) * q by ring, show q + z * q = (1 + z) * q by ring,
    mul_div_mul_right _ _ hq]

end QEG.PaperIV.SectionTen
