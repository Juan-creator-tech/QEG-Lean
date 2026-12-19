module

public import Mathlib

/-!
# Paper V: rank of the glued carrier amplitude

Thm. `thm:v53gluing`: `rank_mul_injective_left`, `glued_rank` — with minimal profile families on
both sides the external kernel `A M Bᵀ` has the rank of the boundary overlap `M` (its Schmidt rank).
-/

@[expose] public section
namespace QEG.PaperV.Gluing
open Matrix

variable {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l]
  [DecidableEq m] [DecidableEq n] [DecidableEq k] [DecidableEq l]

theorem rank_mul_injective_left (A : Matrix m n ℝ) (N : Matrix n k ℝ)
    (hA : Function.Injective A.mulVec) : (A * N).rank = N.rank := by
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, Matrix.mulVecLin_mul,
    LinearMap.range_comp]
  have hinj : Function.Injective (Matrix.mulVecLin A) := hA
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

/-- **Rank of the glued carrier amplitude** (Thm. `thm:v53gluing`): with minimal (injective) profile
families `A`, `B` on the two sides, the external kernel `A M Bᵀ` has the rank of the boundary
overlap matrix `M`; rank one is a product, rank greater than one is nonproduct (its Schmidt rank). -/
theorem glued_rank (A : Matrix m n ℝ) (M : Matrix n k ℝ) (B : Matrix l k ℝ)
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    (A * M * Bᵀ).rank = M.rank := by
  rw [← rank_transpose, transpose_mul, transpose_transpose, rank_mul_injective_left _ _ hB,
    rank_transpose, rank_mul_injective_left _ _ hA]

end QEG.PaperV.Gluing
