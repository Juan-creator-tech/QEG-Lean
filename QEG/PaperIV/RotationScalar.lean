module

public import Mathlib

/-!
# Paper IV: rotation-invariant rank-two tensors are scalar

Pure linear algebra (no QEG input): a `3 × 3` matrix fixed by every rotation is a multiple of the
identity. Three rotations suffice (`π` about two axes, and the cyclic permutation). Neutral copy of the
argument, so that Paper IV modules do not import the older layer.
-/

@[expose] public section

namespace QEG.PaperIV.RotationScalar
open Matrix

/-- Rotation by `π` about the first axis. -/
def rx : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, -1]
/-- Rotation by `π` about the second axis. -/
def ry : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]
/-- The cyclic rotation `e₁ → e₂ → e₃ → e₁`. -/
def rc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

theorem rx_mem : rx ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rx, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [rx, Matrix.det_fin_three]

theorem ry_mem : ry ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ry, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [ry, Matrix.det_fin_three]

theorem rc_mem : rc ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [rc, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [rc, Matrix.det_fin_three]

/-- **Only the trace channel is rotation invariant.** A rank-two tensor invariant under every
rotation is a multiple of the identity. -/
theorem rotation_invariant_scalar (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R * M * Rᵀ = M) :
    M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h1 := hM rx rx_mem
  have h2 := hM ry ry_mem
  have h3 := hM rc rc_mem
  have E : ∀ (R : Matrix (Fin 3) (Fin 3) ℝ), R * M * Rᵀ = M → ∀ i j,
      ∑ a, ∑ b, R i a * M a b * R j b = M i j := by
    intro R h i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul] at this
    rw [← this, Finset.sum_comm]
  have rx01 := E rx h1 0 1
  simp [Fin.sum_univ_three, rx] at rx01
  have rx02 := E rx h1 0 2
  simp [Fin.sum_univ_three, rx] at rx02
  have rx10 := E rx h1 1 0
  simp [Fin.sum_univ_three, rx] at rx10
  have rx20 := E rx h1 2 0
  simp [Fin.sum_univ_three, rx] at rx20
  have ry01 := E ry h2 0 1
  simp [Fin.sum_univ_three, ry] at ry01
  have ry10 := E ry h2 1 0
  simp [Fin.sum_univ_three, ry] at ry10
  have ry12 := E ry h2 1 2
  simp [Fin.sum_univ_three, ry] at ry12
  have ry21 := E ry h2 2 1
  simp [Fin.sum_univ_three, ry] at ry21
  have rc00 := E rc h3 0 0
  simp [Fin.sum_univ_three, rc] at rc00
  have rc11 := E rc h3 1 1
  simp [Fin.sum_univ_three, rc] at rc11
  have rc22 := E rc h3 2 2
  simp [Fin.sum_univ_three, rc] at rc22
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    linarith [rx01, rx02, rx10, rx20, ry01, ry10, ry12, ry21, rc00, rc11, rc22]

end QEG.PaperIV.RotationScalar
