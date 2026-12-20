module

public import Mathlib

/-!
# Paper V: completion of partially formalized statements (eighth batch)

* The block map preserves the Weyl central character (Thm. `thm:qeguveinsteinuniversality`(ii)):
  `sympJ`, `haar_symplectic`, `haar2_orthogonal`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperV.Partials

/-! ## The block map preserves the Weyl central character (Thm. `thm:qeguveinsteinuniversality`(ii)) -/

/-- The canonical symplectic matrix `J = [[0, 1], [−1, 0]]` of the pairs `(q, p)`. -/
def sympJ (n : Type*) [Fintype n] [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks 0 1 (-1) 0

/-- **Weyl central character**: the Haar block map applies the same orthogonal matrix `O` to the
coordinates and to the momenta; `O ⊕ O` is symplectic, so the canonical commutator `[q, p] = iħ`
and with it the central character `ħ_QEG` are preserved at every blocking step. -/
theorem haar_symplectic {n : Type*} [Fintype n] [DecidableEq n] (O : Matrix n n ℝ)
    (hO : O * Oᵀ = 1) :
    fromBlocks O 0 0 O * sympJ n * (fromBlocks O 0 0 O)ᵀ = sympJ n := by
  simp only [sympJ, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, hO, neg_zero]

/-- The two-cell Haar matrix is orthogonal. -/
theorem haar2_orthogonal :
    let O : Matrix (Fin 2) (Fin 2) ℝ := !![1 / √2, 1 / √2; 1 / √2, -1 / √2]
    O * Oᵀ = 1 := by
  intro O
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [O, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith

end QEG.PaperV.Partials
