module

public import Mathlib

/-!
# Paper IV, Section 7: neutral copies of the triplet commutant and projected curvature

Copies of `schur_equivariant`, `triplet_commutant` (with `tripRot`, `tripRefl`, `tripP0`, `tripP1`) from `Partials2` and
`projected_curvature` from `Partials3`, whose import closures reach the old layer.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.TripletNeutral

/-- **The Schur complement of an equivariant family is equivariant**: if `A` commutes with a
block-diagonal symmetry `diag(g₃, g_C)` and its `CC` block is invertible, the effective operator
`A₃₃ − A₃C A_CC⁻¹ A_C₃` commutes with `g₃`. -/
theorem schur_equivariant {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (A33 : Matrix m m ℂ) (A3C : Matrix m k ℂ) (AC3 : Matrix k m ℂ) (ACC : Matrix k k ℂ)
    (g3 : Matrix m m ℂ) (gC : Matrix k k ℂ) (hU : IsUnit ACC.det)
    (h33 : g3 * A33 = A33 * g3) (h3C : g3 * A3C = A3C * gC) (hC3 : gC * AC3 = AC3 * g3)
    (hCC : gC * ACC = ACC * gC) :
    g3 * (A33 - A3C * ACC⁻¹ * AC3) = (A33 - A3C * ACC⁻¹ * AC3) * g3 := by
  have hinv : gC * ACC⁻¹ = ACC⁻¹ * gC := by
    have h1 : ACC⁻¹ * ACC = 1 := nonsing_inv_mul _ hU
    have h2 : ACC * ACC⁻¹ = 1 := mul_nonsing_inv _ hU
    calc gC * ACC⁻¹ = ACC⁻¹ * ACC * gC * ACC⁻¹ := by rw [h1, Matrix.one_mul]
      _ = ACC⁻¹ * (gC * ACC) * ACC⁻¹ := by rw [hCC]; simp [Matrix.mul_assoc]
      _ = ACC⁻¹ * gC := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [Matrix.mul_sub, Matrix.sub_mul, h33]
  congr 1
  calc g3 * (A3C * ACC⁻¹ * AC3) = A3C * (gC * ACC⁻¹) * AC3 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3C]; simp [Matrix.mul_assoc]
    _ = A3C * ACC⁻¹ * (gC * AC3) := by rw [hinv]; simp [Matrix.mul_assoc]
    _ = A3C * ACC⁻¹ * AC3 * g3 := by rw [hC3]; simp [Matrix.mul_assoc]

/-- The axis stabilizer `O(2)` on the triplet: a quarter turn about `e₃` and a reflection. -/
def tripRot : Matrix (Fin 3) (Fin 3) ℂ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]
def tripRefl : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 1]
/-- Projectors on the axis (`P₀`) and on the transverse plane (`P₁`). -/
def tripP0 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
def tripP1 : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]

/-- **The `1 + 2` form for complex non-symmetric families**: a complex operator on the triplet
commuting with the axis stabilizer is `d₀P₀ + d₁P₁`, and its determinant is `d₀d₁²`. -/
theorem triplet_commutant (M : Matrix (Fin 3) (Fin 3) ℂ) (hr : tripRot * M = M * tripRot)
    (hs : tripRefl * M = M * tripRefl) :
    M = M 2 2 • tripP0 + M 0 0 • tripP1 ∧ M.det = M 2 2 * M 0 0 ^ 2 := by
  have r := fun i j => congrFun (congrFun hr i) j
  have s := fun i j => congrFun (congrFun hs i) j
  simp only [tripRot, tripRefl, Matrix.mul_apply, Fin.sum_univ_three] at r s
  have r00 := r 0 0; have r01 := r 0 1; have r02 := r 0 2; have r10 := r 1 0
  have r12 := r 1 2; have r20 := r 2 0; have r21 := r 2 1
  have s01 := s 0 1; have s10 := s 1 0; have s12 := s 1 2; have s21 := s 2 1
  simp at r00 r01 r02 r10 r12 r20 r21 s01 s10 s12 s21
  have e01 : M 0 1 = 0 := by linear_combination (exp := 1) s01 / 2
  have e10 : M 1 0 = 0 := by linear_combination (exp := 1) -s10 / 2
  have e12 : M 1 2 = 0 := by linear_combination -s12 / 2
  have e21 : M 2 1 = 0 := by linear_combination s21 / 2
  have e02 : M 0 2 = 0 := by linear_combination r12 + e12
  have e20 : M 2 0 = 0 := by linear_combination r21 - e21
  have e11 : M 1 1 = M 0 0 := by linear_combination -r10
  have hM : M = M 2 2 • tripP0 + M 0 0 • tripP1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [tripP0, tripP1, e01, e10, e12, e21, e02, e20, e11]
  refine ⟨hM, ?_⟩
  rw [Matrix.det_fin_three, e01, e10, e12, e21, e02, e20, e11]; ring

/-- **Curvature of a projected connection**: for a projector `P` (`P² = P`) and covariant
derivatives `a = ∇_μ`, `b = ∇_ν`, the commutator of `P∇_μP` and `P∇_νP` is
`P[∇_μ, ∇_ν]P + P((∇_μP)(∇_νP) − (∇_νP)(∇_μP))P`, with `∇_μP = [∇_μ, P]`: the curvature of
`∇^{E₃} = P₃∇^{(2)}P₃` is `P₃R^{(2)}P₃ + P₃(∇P₃) ∧ (∇P₃)P₃`. -/
theorem projected_curvature {R : Type*} [Ring R] (P a b : R) (hP : P * P = P) :
    (P * a * P) * (P * b * P) - (P * b * P) * (P * a * P) =
      P * (a * b - b * a) * P +
        P * ((a * P - P * a) * (b * P - P * b) - (b * P - P * b) * (a * P - P * a)) * P := by
  have h : ∀ x : R, x * P * P = x * P := fun x => by rw [mul_assoc, hP]
  have h' : ∀ x y : R, x * P * (P * y) = x * P * y := fun x y => by
    rw [← mul_assoc, h]
  simp only [mul_sub, sub_mul, ← mul_assoc, h, hP]
  abel

end QEG.PaperIV.TripletNeutral
