module

public import Mathlib

/-!
# Paper III, Supplementary Lemma S5.16: canonical closed-channel trace

A Gram-normalized reconstruction `W : ℝʳ → V` (`W*W = I`, `WW* = I`) and any orthonormal basis
`E_j` of `ℝʳ` give rank-one orthogonal projectors `P_j = W E_j E_j* W*` with `Σ P_j = I_V`, each of
trace one, so every closed-channel trace is the ordinary trace (`closed_channel_trace`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem closed_channel_trace {r v : Type*} [Fintype r] [DecidableEq r] [Fintype v] [DecidableEq v]
    (W : Matrix v r ℝ) (hWW : Wᵀ * W = 1) (hWWt : W * Wᵀ = 1) (K : Matrix v v ℝ) :
    let P : r → Matrix v v ℝ := fun j => vecMulVec (W *ᵥ Pi.single j 1) (W *ᵥ Pi.single j 1)
    (∑ j, P j = 1) ∧ (∀ j, P j * P j = P j ∧ trace (P j) = 1) ∧ ∑ j, trace (K * P j) = trace K := by
  intro P
  have hcol : ∀ j a, (W *ᵥ Pi.single j (1 : ℝ)) a = W a j := fun j a => by
    simp [mulVec_single]
  have hsum : ∑ j, P j = 1 := by
    rw [← hWWt]
    ext a b
    simp only [P, Matrix.sum_apply, vecMulVec_apply, hcol, Matrix.mul_apply, transpose_apply]
  have hn : ∀ j, (W *ᵥ Pi.single j (1 : ℝ)) ⬝ᵥ (W *ᵥ Pi.single j 1) = 1 := fun j => by
    have := congrFun (congrFun hWW j) j
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq] at this
    simp only [dotProduct, hcol]; exact this
  refine ⟨hsum, fun j => ⟨?_, ?_⟩, ?_⟩
  · simp only [P, vecMulVec_mul_vecMulVec, hn, one_smul]
  · simp only [P, trace_vecMulVec, hn]
  · rw [← Matrix.trace_sum, ← Matrix.mul_sum, hsum, Matrix.mul_one]

/-- **Uniqueness of the closed-channel trace** (Lemma S5.16): a closure that assigns to a closed channel of rank `n`
with common eigenvalue `λ` a scalar, with unit residue on one channel and additive under direct sums, is `n λ`; this
excludes the averaged closure `tr/r`. -/
theorem closure_unique (D : ℕ → ℝ → ℝ) (hone : ∀ l, D 1 l = l) (hadd : ∀ n m l, D (n + m) l = D n l + D m l) :
    ∀ n l, D n l = n * l := by
  intro n l
  have h0 : D 0 l = 0 := by have := hadd 0 0 l; simp at this; linarith
  induction n with
  | zero => simp [h0]
  | succ k ih => rw [hadd, ih, hone]; push_cast; ring

/-- **Common-energy homogeneity of the Schur problem** (Lemma S5.27): with a common energy factor `E ≠ 0`, the Schur
complement of `E 𝕂` is `E` times that of `𝕂`. -/
theorem schur_homogeneous {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (E : ℝ) (hE : E ≠ 0)
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) (hD : IsUnit D.det) :
    (E • A) - (E • B) * (E • D)⁻¹ * (E • C) = E • (A - B * D⁻¹ * C) := by
  have hinv : (E • D)⁻¹ = E⁻¹ • D⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hE, one_smul, Matrix.nonsing_inv_mul _ hD]
  rw [hinv]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
  congr 2
  field_simp

end QEG.PaperIII
