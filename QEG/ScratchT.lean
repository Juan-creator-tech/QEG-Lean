import Mathlib
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem diag_single (σ : ι → ℝ) (i j : ι) (c : ℝ) : diagonal σ * single i j c = single i j (σ i * c) := by
  ext a b; by_cases h : a = i <;> by_cases h' : b = j <;> simp [single_apply, h, h'] <;> intro e <;> simp_all [eq_comm]
example (A B : ι) (hAB : A ≠ B) (σ : ι → ℝ) (p q s : ℝ) (hA : σ A = s) (hB : σ B = s) (hs : s^2 = 1) :
    let P : Matrix ι ι ℝ := p • (single A A 1 - single B B 1) + q • (single A B 1 + single B A 1)
    trace (diagonal σ * P * diagonal σ * P) = 2 * (p^2 + q^2) ∧ trace (diagonal σ * P) = 0 := by
  intro P
  simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    diag_single, Matrix.mul_assoc]
  simp [hAB, hAB.symm, trace_single_eq_of_ne, hA, hB]
  constructor
  · nlinarith [hs]
  · ring
