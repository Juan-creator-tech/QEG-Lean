module

public import Mathlib

/-!
# The rotation group `SO(n)` (neutral linear algebra, moved from `Principle.SelectedInstances`)
-/

@[expose] public section

namespace QEG.Principle

open Matrix

/-- The transverse rotations. -/
abbrev SO (n : ℕ) := ↥(specialOrthogonalGroup (Fin n) ℝ)

theorem SO_mul_transpose {n : ℕ} (R : SO n) :
    (R : Matrix (Fin n) (Fin n) ℝ) * (R : Matrix _ _ ℝ)ᵀ = 1 := by
  have := (mem_specialOrthogonalGroup_iff.mp R.property).1
  rw [mem_orthogonalGroup_iff] at this; exact this

theorem SO_transpose_mul {n : ℕ} (R : SO n) :
    (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (R : Matrix _ _ ℝ) = 1 := by
  have := (mem_specialOrthogonalGroup_iff.mp R.property).1
  rw [mem_orthogonalGroup_iff'] at this; exact this

theorem SO_inv_val {n : ℕ} (R : SO n) :
    ((R⁻¹ : SO n) : Matrix (Fin n) (Fin n) ℝ) = (R : Matrix _ _ ℝ)ᵀ := by
  rw [show ((R⁻¹ : SO n) : Matrix (Fin n) (Fin n) ℝ) = star (R : Matrix _ _ ℝ) from rfl,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

end QEG.Principle
