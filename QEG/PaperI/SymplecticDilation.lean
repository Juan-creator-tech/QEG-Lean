module

public import Mathlib

/-!
# Paper I, Proposition «Dilation covariance of the quantum kinematics»: `σ_λ^*Ω_red = λ²Ω_red`

On Cauchy data `(q, v)` of a mode field on the spatial slice `ℝ³` (`v = ∂_t q`), the reduced
symplectic form is `Ω((q₁, v₁), (q₂, v₂)) = ∫ (v₁ q₂ − v₂ q₁) d³x`. The carrier dilation
`(σ_λ h)(t, x) = h(t/λ, x/λ)` acts on Cauchy data by `(q, v) ↦ (q(·/λ), λ⁻¹ v(·/λ))`.

* `omega_dilation`: `Ω(σ_λ a, σ_λ b) = λ² Ω(a, b)`: the time derivative contributes `λ⁻¹` and
  `d³x` contributes `λ³` (degree two of the action). This is the first identity of the
  proposition; with the time-translation relation (`generator_of_flow`) it is the input `hΩ` of
  `dilation_covariance_frame`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The reduced symplectic form on Cauchy data. -/
noncomputable def omegaRed (a b : (E3 → ℝ) × (E3 → ℝ)) : ℝ :=
  ∫ x, (a.2 x * b.1 x - b.2 x * a.1 x)

/-- The carrier dilation on Cauchy data. -/
noncomputable def dilCauchy (lam : ℝ) (a : (E3 → ℝ) × (E3 → ℝ)) : (E3 → ℝ) × (E3 → ℝ) :=
  (fun x => a.1 (lam⁻¹ • x), fun x => lam⁻¹ * a.2 (lam⁻¹ • x))

/-- **`σ_λ^*Ω_red = λ²Ω_red`.** -/
theorem omega_dilation (lam : ℝ) (hl : 0 < lam) (a b : (E3 → ℝ) × (E3 → ℝ)) :
    omegaRed (dilCauchy lam a) (dilCauchy lam b) = lam ^ 2 * omegaRed a b := by
  simp only [omegaRed, dilCauchy]
  have e : (fun x : E3 => lam⁻¹ * a.2 (lam⁻¹ • x) * b.1 (lam⁻¹ • x) -
      lam⁻¹ * b.2 (lam⁻¹ • x) * a.1 (lam⁻¹ • x)) =
      fun x => lam⁻¹ * (fun y => a.2 y * b.1 y - b.2 y * a.1 y) (lam⁻¹ • x) := by
    funext x; ring
  rw [e, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y => a.2 y * b.1 y - b.2 y * a.1 y) hl.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

open Matrix in
/-- **From the field identity to the mode matrices** (`hΩ` of `dilation_covariance_frame`). If a
bilinear form `β` satisfies `β(Tx, Ty) = λ²β(x, y)` and `T e_j = Σ_i σ_{ij} e'_i`, then the Gram
matrices satisfy `σᵀ Γ(e') σ = λ² Γ(e)`. -/
theorem gram_dilation {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {ι : Type*} [Fintype ι]
    (β : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (T : Z →ₗ[ℝ] Z) (lam : ℝ)
    (hβ : ∀ x y, β (T x) (T y) = lam ^ 2 * β x y) (e e' : ι → Z) (σ : Matrix ι ι ℝ)
    (hT : ∀ j, T (e j) = ∑ i, σ i j • e' i) :
    σᵀ * Matrix.of (fun i j => β (e' i) (e' j)) * σ = lam ^ 2 • Matrix.of (fun i j => β (e i) (e j)) := by
  ext i j
  have := hβ (e i) (e j)
  rw [hT, hT] at this
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum] at this
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, ← this, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end QEG.PaperI
