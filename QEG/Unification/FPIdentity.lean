module

public import Mathlib

@[expose] public section

/-!
# The Fierz–Pauli bilinear form and the linearized Einstein tensor

Arrays `X (μ, ν) κ` stand for first derivatives `∂_κ h_{μν}` of a field with sixteen
components; `symA` is the symmetric part in `(μ, ν)`. With the Minkowski signs `η`:

* `Bfp X Y`: the Fierz–Pauli bilinear form with the coefficients `(-½, 1, -1, ½)`;
  `Bfp (∂h) (∂h)` is the Fierz–Pauli density of the symmetric field.
* `Bfp_left`, `Bfp_right`: it is bilinear; `Bfp_basis_left`, `Bfp_basis_right`: it is
  determined by its values on the unit arrays.
* `G1`: the linearized Einstein tensor of second derivatives `D (μ, ν) ρ σ = ∂_ρ∂_σ h_{μν}`
  (taken through their symmetrization `Ds`).
* `fp_einstein_identity`: the Euler–Lagrange expression of the Fierz–Pauli density equals
  `-2 G1^{μν}` for every array of second derivatives.
-/

namespace QEG.Unification.FP

/-- Minkowski signs. -/
noncomputable def η (μ : Fin 4) : ℝ := if μ = 0 then -1 else 1

abbrev Arr := Fin 4 × Fin 4 → Fin 4 → ℝ

/-- Symmetric part in the component indices. -/
noncomputable def symA (X : Arr) (μ ν κ : Fin 4) : ℝ := (X (μ, ν) κ + X (ν, μ) κ) / 2

/-- The Fierz–Pauli bilinear form. -/
noncomputable def Bfp (X Y : Arr) : ℝ :=
  -(1 / 2) * (∑ k, ∑ m, ∑ n, η k * η m * η n * symA X m n k * symA Y m n k) +
  (∑ m, ∑ n, ∑ r, η m * η n * η r * symA X m n m * symA Y r n r) -
  (∑ m, ∑ n, ∑ a, η m * η n * η a * symA X m n m * symA Y a a n) +
  (1 / 2) * (∑ k, ∑ a, ∑ b, η k * η a * η b * symA X a a k * symA Y b b k)

/-- Unit arrays. -/
noncomputable def unitA (c : Fin 4 × Fin 4) (ρ : Fin 4) : Arr :=
  fun b σ => if b = c ∧ σ = ρ then 1 else 0

theorem Bfp_add_left (X X' Y : Arr) : Bfp (X + X') Y = Bfp X Y + Bfp X' Y := by
  simp only [Bfp, symA, Pi.add_apply, add_div, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem symA_smul (c : ℝ) (X : Arr) (m n k : Fin 4) : symA (c • X) m n k = c * symA X m n k := by
  simp only [symA, Pi.smul_apply, smul_eq_mul]; ring

theorem Bfp_smul_left (c : ℝ) (X Y : Arr) : Bfp (c • X) Y = c * Bfp X Y := by
  have hterm : ∀ a b d e f : ℝ, a * b * d * (c * e) * f = c * (a * b * d * e * f) := by
    intros; ring
  simp only [Bfp, symA_smul, hterm, ← Finset.mul_sum]
  ring

theorem Bfp_add_right (X Y Y' : Arr) : Bfp X (Y + Y') = Bfp X Y + Bfp X Y' := by
  simp only [Bfp, symA, Pi.add_apply, add_div, mul_add, add_mul, Finset.sum_add_distrib]
  ring

theorem Bfp_smul_right (c : ℝ) (X Y : Arr) : Bfp X (c • Y) = c * Bfp X Y := by
  have hterm : ∀ a b d e f : ℝ, a * b * d * e * (c * f) = c * (a * b * d * e * f) := by
    intros; ring
  simp only [Bfp, symA_smul, hterm, ← Finset.mul_sum]
  ring

/-- `Bfp (·, Y)` as a linear functional. -/
noncomputable def BfpL (Y : Arr) : Arr →ₗ[ℝ] ℝ where
  toFun X := Bfp X Y
  map_add' X X' := Bfp_add_left X X' Y
  map_smul' c X := Bfp_smul_left c X Y

/-- `Bfp (X, ·)` as a linear functional. -/
noncomputable def BfpR (X : Arr) : Arr →ₗ[ℝ] ℝ where
  toFun Y := Bfp X Y
  map_add' Y Y' := Bfp_add_right X Y Y'
  map_smul' c Y := Bfp_smul_right c X Y

theorem arr_decomp (W : Arr) : W = ∑ a, ∑ ρ, W a ρ • unitA a ρ := by
  funext b σ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitA]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single σ]
    · simp
    · intro ρ _ hρ; simp [Ne.symm hρ]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun ρ _ => ?_
    simp [Ne.symm ha]
  · simp

theorem Bfp_basis_left (W Y : Arr) : ∑ a, ∑ ρ, W a ρ * Bfp (unitA a ρ) Y = Bfp W Y := by
  conv_rhs => rw [arr_decomp W]
  change _ = BfpL Y _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem Bfp_basis_right (X W : Arr) : ∑ a, ∑ ρ, W a ρ * Bfp X (unitA a ρ) = Bfp X W := by
  conv_rhs => rw [arr_decomp W]
  change _ = BfpR X _
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- Symmetrization of an array of second derivatives in the component pair and in the two
derivative indices. -/
noncomputable def Ds (D : Fin 4 × Fin 4 → Fin 4 → Fin 4 → ℝ) (b : Fin 4 × Fin 4) (ρ σ : Fin 4) : ℝ :=
  (D b ρ σ + D b σ ρ + D (b.2, b.1) ρ σ + D (b.2, b.1) σ ρ) / 4

/-- The linearized Einstein tensor `G¹_{μν}`. -/
noncomputable def G1 (D : Fin 4 × Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  (1 / 2) * ((∑ r, η r * Ds D (r, ν) r μ) + (∑ r, η r * Ds D (r, μ) r ν) -
    (∑ r, η r * Ds D (μ, ν) r r) - (∑ a, η a * Ds D (a, a) μ ν) -
    (if μ = ν then η μ else 0) *
      ((∑ r, ∑ s, η r * η s * Ds D (r, s) r s) - ∑ r, ∑ a, η r * η a * Ds D (a, a) r r))

set_option maxHeartbeats 0 in
/-- **The Euler–Lagrange expression of the Fierz–Pauli form is the linearized Einstein
tensor.** -/
theorem fp_einstein_identity (D : Fin 4 × Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    -(∑ r, (Bfp (fun b σ => Ds D b r σ) (unitA (μ, ν) r) +
        Bfp (unitA (μ, ν) r) (fun b σ => Ds D b r σ))) = -2 * η μ * η ν * G1 D μ ν := by
  fin_cases μ <;> fin_cases ν <;>
  · simp only [Bfp, G1, symA, unitA, Ds, Fin.sum_univ_four, η]
    norm_num
    ring

end QEG.Unification.FP
