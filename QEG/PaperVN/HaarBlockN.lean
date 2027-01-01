module

public import Mathlib

/-!
# The Haar pairing is orthogonal (Paper V, Supplement, Prop. S3.6 (ii))

The Haar transform of one pairing, `(q₊, q₋) = ((q₁ + q₂)/√2, (q₁ − q₂)/√2)` (eq. `qeguvhaartransform`), is
orthogonal with `|det| = 1`, so blocking produces no linear measure Jacobian; the three-direction block transform
is its Kronecker cube, orthogonal with `|det| = 1` as well.
-/

@[expose] public section

namespace QEG.PaperVN.HaarBlock

open Matrix

/-- The Haar pairing matrix. -/
noncomputable def haar : Matrix (Fin 2) (Fin 2) ℝ := !![1 / Real.sqrt 2, 1 / Real.sqrt 2; 1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

theorem haar_orthogonal : haarᵀ * haar = 1 ∧ |haar.det| = 1 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [haar, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> linarith
  · rw [haar, Matrix.det_fin_two_of]
    have : 1 / Real.sqrt 2 * -(1 / Real.sqrt 2) - 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = -1 := by
      field_simp; linarith
    rw [this]; norm_num

/-- The three-direction block transform: orthogonal, `|det| = 1`. -/
theorem haar_cube : let H3 := kroneckerMap (· * ·) (kroneckerMap (· * ·) haar haar) haar
    H3ᵀ * H3 = 1 ∧ |H3.det| = 1 := by
  intro H3
  obtain ⟨ho, hd⟩ := haar_orthogonal
  constructor
  · show (kroneckerMap (· * ·) (kroneckerMap (· * ·) haar haar) haar)ᵀ *
        kroneckerMap (· * ·) (kroneckerMap (· * ·) haar haar) haar = 1
    rw [← kroneckerMap_transpose, ← kroneckerMap_transpose]
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ho, one_kronecker_one, one_kronecker_one]
  · simp only [H3, det_kronecker, abs_mul, abs_pow, hd, one_pow, mul_one]

end QEG.PaperVN.HaarBlock
