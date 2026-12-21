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
