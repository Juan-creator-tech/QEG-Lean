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

/-- **The block transform preserves the Weyl central character** (Paper V Thm 14.17 (ii)): an orthogonal map
applied to positions and momenta preserves the symplectic form `ω((q,p),(q',p')) = q·p' − p·q'`, so the retained
block coordinates obey the same canonical relations `[q̂₊, p̂₊] = iħ_QEG` as the cell coordinates. -/
theorem symplectic_of_orthogonal {n : Type*} [Fintype n] [DecidableEq n] (O : Matrix n n ℝ) (hO : Oᵀ * O = 1)
    (q p q' p' : n → ℝ) :
    (O *ᵥ q) ⬝ᵥ (O *ᵥ p') - (O *ᵥ p) ⬝ᵥ (O *ᵥ q') = q ⬝ᵥ p' - p ⬝ᵥ q' := by
  have key : ∀ x y : n → ℝ, (O *ᵥ x) ⬝ᵥ (O *ᵥ y) = x ⬝ᵥ y := fun x y => by
    calc (O *ᵥ x) ⬝ᵥ (O *ᵥ y) = (x ᵥ* Oᵀ) ⬝ᵥ (O *ᵥ y) := by rw [vecMul_transpose]
      _ = ((x ᵥ* Oᵀ) ᵥ* O) ⬝ᵥ y := dotProduct_mulVec _ _ _
      _ = x ⬝ᵥ y := by rw [vecMul_vecMul, hO, vecMul_one]
  rw [key, key]

theorem haar_symplectic (q p q' p' : Fin 2 → ℝ) :
    (haar *ᵥ q) ⬝ᵥ (haar *ᵥ p') - (haar *ᵥ p) ⬝ᵥ (haar *ᵥ q') = q ⬝ᵥ p' - p ⬝ᵥ q' :=
  symplectic_of_orthogonal haar haar_orthogonal.1 q p q' p'

end QEG.PaperVN.HaarBlock
