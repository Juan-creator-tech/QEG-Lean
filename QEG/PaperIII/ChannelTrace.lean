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

end QEG.PaperIII
