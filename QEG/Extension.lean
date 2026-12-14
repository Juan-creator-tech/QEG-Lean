module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Section 3.3: the real chart is fixed by the recorded increments

The increments recorded at a state span a finite-dimensional vector space `W`
over `ℚ`, and the real increment chart is `V = ℝ ⊗[ℚ] W`. A real-bilinear
comparison on `V` is determined by its values on recorded increments `1 ⊗ w`:
two real-bilinear forms that agree there are equal. Any other way of assigning
values to real increments would need data that no finite family of changes
produces.
-/

namespace QEG

open TensorProduct

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- A real-linear functional on `ℝ ⊗[ℚ] W` is fixed by its values on recorded
increments `1 ⊗ w`. -/
theorem real_linear_ext {f g : ℝ ⊗[ℚ] W →ₗ[ℝ] ℝ}
    (h : ∀ w : W, f (1 ⊗ₜ w) = g (1 ⊗ₜ w)) : f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a w
  have ha : (a ⊗ₜ[ℚ] w : ℝ ⊗[ℚ] W) = a • ((1 : ℝ) ⊗ₜ[ℚ] w) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ha, map_smul, map_smul, h]

/-- **Uniqueness of the real comparison.** Two real-bilinear forms on the real
increment chart `ℝ ⊗[ℚ] W` that agree on recorded increments are equal. -/
theorem real_bilinear_ext {β₁ β₂ : ℝ ⊗[ℚ] W →ₗ[ℝ] ℝ ⊗[ℚ] W →ₗ[ℝ] ℝ}
    (h : ∀ u v : W, β₁ (1 ⊗ₜ u) (1 ⊗ₜ v) = β₂ (1 ⊗ₜ u) (1 ⊗ₜ v)) : β₁ = β₂ := by
  have hfirst : ∀ u : W, β₁ (1 ⊗ₜ u) = β₂ (1 ⊗ₜ u) := fun u =>
    real_linear_ext (fun v => h u v)
  have hflip : ∀ y, β₁.flip y = β₂.flip y := by
    intro y
    apply real_linear_ext
    intro u
    simp only [LinearMap.flip_apply]
    rw [hfirst u]
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have := LinearMap.congr_fun (hflip y) x
  simpa [LinearMap.flip_apply] using this

end QEG
