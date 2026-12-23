module

public import QEG.PaperI.IsotypicBlock
public import Mathlib.Analysis.Analytic.Order

/-!
# Supplement, Proposition «Matrix closure on an isotypic block» (l. 492): reduced determinant and count

For `H(z)` in `M_r(𝔻)`, `𝔻 = ℝ, ℂ, ℍ`, acting on `𝔻^r`, the reduced determinant is the determinant of `H(z)` as a real
linear map of `𝔻^r` (the realified determinant, a power of the reduced norm: the same zeros, with orders multiplied by
the constant `dim_ℝ 𝔻`, which changes no statement below). The form `𝕂_V = I_V ⊗ H(z)`, `H ∈ M_r(𝔻)`, is
`isotypic_commutant` for `𝔻 = ℝ` and the cited commutant of an isotypic block in general (`CITED.md`). Here `W` is any finite-dimensional real space (`𝔻^r` realified).

* `pole_iff_reduced_det`: a nonzero vector in the kernel exactly when the reduced determinant vanishes.
* `nullity_invertible_factor`: an invertible factor `Z` keeps the nullity (number of independent Cauchy data).
* `pole_order_invertible_factor`: for analytic determinants, an invertible factor keeps the order of each zero (pole
  multiplicity).
-/

@[expose] public section

namespace QEG.PaperI

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

/-- **The physical poles are the zeros of the reduced determinant.** -/
theorem pole_iff_reduced_det (H : W →ₗ[ℝ] W) : (∃ w, w ≠ 0 ∧ H w = 0) ↔ LinearMap.det H = 0 := by
  constructor
  · rintro ⟨w, hw, hH⟩
    by_contra hd
    have hu : IsUnit H := (LinearMap.isUnit_iff_isUnit_det H).2 (isUnit_iff_ne_zero.2 hd)
    have hk := (LinearMap.isUnit_iff_ker_eq_bot H).1 hu
    have : w ∈ LinearMap.ker H := hH
    rw [hk, Submodule.mem_bot] at this
    exact hw this
  · intro hd
    by_contra h
    push Not at h
    have hinj : Function.Injective H := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw; by_contra hw0; exact h w hw0 hw
    have hu : IsUnit H := by
      have := LinearMap.isUnit_iff_ker_eq_bot H |>.2 (LinearMap.ker_eq_bot.2 hinj)
      exact this
    exact ((LinearMap.isUnit_iff_isUnit_det H).1 hu).ne_zero hd

omit [FiniteDimensional ℝ W] in
/-- **An invertible factor keeps the number of independent Cauchy data.** -/
theorem nullity_invertible_factor (Z : W ≃ₗ[ℝ] W) (H : W →ₗ[ℝ] W) :
    Module.finrank ℝ (LinearMap.ker ((Z : W →ₗ[ℝ] W) ∘ₗ H)) = Module.finrank ℝ (LinearMap.ker H) := by
  rw [ker_invertible_factor]

/-- **An invertible factor keeps the pole multiplicity.** `dZ z = det Z(z)` and `dH z = det H(z)`, analytic at `z₀`,
with `det Z(z₀) ≠ 0`: the reduced determinant of `Z H` is `dZ · dH`, with the order of `dH` at `z₀`. -/
theorem pole_order_invertible_factor {dZ dH : ℂ → ℂ} {z₀ : ℂ} (hZ : AnalyticAt ℂ dZ z₀) (hH : AnalyticAt ℂ dH z₀)
    (hZ0 : dZ z₀ ≠ 0) : analyticOrderAt (dZ * dH) z₀ = analyticOrderAt dH z₀ := by
  rw [analyticOrderAt_mul hZ hH, analyticOrderAt_eq_zero.2 (Or.inr hZ0), zero_add]

omit [FiniteDimensional ℝ W] in
/-- The reduced determinant of a product is the product of the reduced determinants. -/
theorem reduced_det_mul (Z H : W →ₗ[ℝ] W) : LinearMap.det (Z ∘ₗ H) = LinearMap.det Z * LinearMap.det H :=
  LinearMap.det_comp Z H

end QEG.PaperI
