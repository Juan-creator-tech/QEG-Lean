module

public import QEG.PaperII.PhaseDivergence

@[expose] public section

/-!
# Gravity and electromagnetism: conservation of the current on a general metric

On a general metric, Maxwell's equations in density form read `∂_μ 𝔣^{μν} = 𝔧^ν`, with
`𝔣^{μν} = √(-G) f^{μν}` and `𝔧^ν = 4πα √(-G) j^ν`, and the covariant divergence of the
current is `∇_ν j^ν = (-G)^{-1/2} ∂_ν (√(-G) j^ν)`.

* `double_divergence_antisymm`: for a `C²` antisymmetric family `𝔣^{μν}`,
  `∑_ν ∑_μ ∂_ν ∂_μ 𝔣^{μν} = 0`;
* `current_density_conserved`: hence a current density that solves the density form of
  Maxwell's equations is conserved, `∑_ν ∂_ν 𝔧^ν = 0`, for every metric.
-/

namespace QEG.Unification

open QEG.PaperII

/-- The double divergence of an antisymmetric `C²` family vanishes. -/
theorem double_divergence_antisymm (F : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hF : ∀ μ ν, ContDiff ℝ 2 (F μ ν)) (hanti : ∀ μ ν, F μ ν = fun x => - F ν μ x)
    (x : Fin 4 → ℝ) :
    ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x = 0 := by
  have hswap : ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x = ∑ ν, ∑ μ, dd (dd (F ν μ) ν) μ x :=
    Finset.sum_comm
  have hcomm : ∀ μ ν, dd (dd (F μ ν) μ) ν x = dd (dd (F μ ν) ν) μ x :=
    fun μ ν => dd_comm (hF μ ν) x μ ν
  have hneg : ∀ μ ν, dd (dd (F ν μ) ν) μ x = - dd (dd (F μ ν) ν) μ x := by
    intro μ ν
    have hfun : F ν μ = fun y => - F μ ν y := hanti ν μ
    rw [hfun]
    have h1 : dd (fun y => - F μ ν y) ν = fun y => - dd (F μ ν) ν y := by
      funext y
      unfold dd
      rw [show (fun y => - F μ ν y) = -(F μ ν) from rfl, fderiv_neg]
      rfl
    rw [h1]
    have hd : Differentiable ℝ (dd (F μ ν) ν) := by
      unfold dd
      have := (hF μ ν).fderiv_right (m := 1) (by norm_num)
      exact fun y => ((this.differentiable (by norm_num)) y).clm_apply
        (differentiableAt_const _)
    unfold dd
    rw [show (fun y => - fderiv ℝ (F μ ν) y (Pi.single ν 1)) = -(fun y => fderiv ℝ (F μ ν) y
      (Pi.single ν 1)) from rfl, fderiv_neg]
    rfl
  have h : ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x = - ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x := by
    calc ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x = ∑ ν, ∑ μ, dd (dd (F ν μ) ν) μ x := hswap
      _ = ∑ ν, ∑ μ, - dd (dd (F μ ν) ν) μ x := by simp_rw [hneg]
      _ = ∑ ν, ∑ μ, - dd (dd (F μ ν) μ) ν x := by simp_rw [hcomm]
      _ = - ∑ ν, ∑ μ, dd (dd (F μ ν) μ) ν x := by simp [Finset.sum_neg_distrib]
  linarith

/-- **Conservation of the current on a general metric.** If the current density solves the
density form of Maxwell's equations, `∂_μ 𝔣^{μν} = 𝔧^ν`, with `𝔣` antisymmetric, then
`∑_ν ∂_ν 𝔧^ν = 0`. -/
theorem current_density_conserved (F : Fin 4 → Fin 4 → (Fin 4 → ℝ) → ℝ)
    (J : Fin 4 → (Fin 4 → ℝ) → ℝ)
    (hF : ∀ μ ν, ContDiff ℝ 2 (F μ ν)) (hanti : ∀ μ ν, F μ ν = fun x => - F ν μ x)
    (hmax : ∀ ν, J ν = fun x => ∑ μ, dd (F μ ν) μ x) (x : Fin 4 → ℝ) :
    ∑ ν, dd (J ν) ν x = 0 := by
  have hd : ∀ μ ν, Differentiable ℝ (dd (F μ ν) μ) := by
    intro μ ν
    unfold dd
    have := (hF μ ν).fderiv_right (m := 1) (by norm_num)
    exact fun y => ((this.differentiable (by norm_num)) y).clm_apply (differentiableAt_const _)
  have hsum : ∀ ν, dd (J ν) ν x = ∑ μ, dd (dd (F μ ν) μ) ν x := by
    intro ν
    rw [hmax ν]
    have hfun : (fun x => ∑ μ, dd (F μ ν) μ x) = ∑ μ, dd (F μ ν) μ := by
      funext y; simp
    unfold dd at *
    rw [hfun, fderiv_sum (fun μ _ => (hd μ ν x))]
    simp
  simp_rw [hsum]
  exact double_divergence_antisymm F hF hanti x

end QEG.Unification
