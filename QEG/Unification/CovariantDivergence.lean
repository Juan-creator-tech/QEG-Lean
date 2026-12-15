module

public import QEG.Unification.Jacobi
public import QEG.Unification.Christoffel
public import QEG.PaperII.PhaseDivergence

@[expose] public section

/-!
# The covariant divergence of an antisymmetric tensor

For a `C¹` Lorentzian metric field `G` (symmetric, `det G < 0`) with inverse `W`, and an
antisymmetric `C¹` field `F^{μν}`,
`∇_μ F^{μν} = ∂_μ F^{μν} + Γ^μ_{μλ} F^{λν} + Γ^ν_{μλ} F^{μλ}` satisfies
`√(-G) ∇_μ F^{μν} = ∂_μ (√(-G) F^{μν})` (`covariant_divergence_antisymm`).

So Maxwell's equations in density form, `∂_μ 𝔣^{μν} = 𝔧^ν`, are the covariant equations
`∇_μ f^{μν} = j^ν`, and the density form of current conservation is `∇_ν j^ν = 0`.
-/

namespace QEG.Unification

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- The derivative of an array-valued field is taken entry by entry. -/
theorem fderiv_arr {g : X → Fin 4 → Fin 4 → ℝ} {x : X}
    (hg : ∀ α β, DifferentiableAt ℝ (fun y => g y α β) x) (v : X) :
    fderiv ℝ g x v = fun α β => fderiv ℝ (fun y => g y α β) x v := by
  have h : HasFDerivAt g (ContinuousLinearMap.pi fun α =>
      ContinuousLinearMap.pi fun β => fderiv ℝ (fun y => g y α β) x) x := by
    rw [hasFDerivAt_pi]
    intro α
    rw [hasFDerivAt_pi]
    intro β
    exact (hg α β).hasFDerivAt
  rw [h.fderiv]
  rfl

/-- The inverse metric at a point. -/
noncomputable def invMet (g : X → Fin 4 → Fin 4 → ℝ) (x : X) : Fin 4 → Fin 4 → ℝ :=
  fun i j => ((Matrix.of (g x))⁻¹) i j

/-- The metric derivatives at a point, `dgAt l α β = ∂_l G_{αβ}`. -/
noncomputable def dgAt (g : X → Fin 4 → Fin 4 → ℝ) (x : X) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun l α β => dd (fun y => g y α β) l x

/-- The density factor `√(-det G)`. -/
noncomputable def sqrtDet (g : X → Fin 4 → Fin 4 → ℝ) (x : X) : ℝ := Real.sqrt (- detA (g x))

/-- Standing hypotheses on the metric field. -/
structure LorentzField (g : X → Fin 4 → Fin 4 → ℝ) : Prop where
  diff : ∀ α β, Differentiable ℝ (fun y => g y α β)
  symm : ∀ x α β, g x α β = g x β α
  neg : ∀ x, detA (g x) < 0

namespace LorentzField

variable {g : X → Fin 4 → Fin 4 → ℝ} (hg : LorentzField g)
include hg

theorem differentiable : Differentiable ℝ g := by
  intro x
  have h : HasFDerivAt g (ContinuousLinearMap.pi fun α =>
      ContinuousLinearMap.pi fun β => fderiv ℝ (fun y => g y α β) x) x := by
    rw [hasFDerivAt_pi]; intro α; rw [hasFDerivAt_pi]; intro β
    exact (hg.diff α β x).hasFDerivAt
  exact h.differentiableAt

theorem isUnit (x : X) : IsUnit (Matrix.of (g x)).det := by
  have := hg.neg x
  unfold detA at this
  exact isUnit_iff_ne_zero.mpr (ne_of_lt this)

theorem inv_symm (x : X) (i j : Fin 4) : invMet g x i j = invMet g x j i := by
  have hT : Matrix.transpose (Matrix.of (g x)) = Matrix.of (g x) := by
    ext a b; simp [Matrix.transpose_apply, hg.symm x b a]
  unfold invMet
  have := congrArg (fun M => M i j) (Matrix.transpose_nonsing_inv (Matrix.of (g x)))
  simp only [hT, Matrix.transpose_apply] at this
  exact this.symm

/-- **Jacobi along a coordinate.** `∂_l det G = det G · W^{μα} ∂_l G_{αμ}`. -/
theorem dd_det (x : X) (l : Fin 4) :
    dd (fun y => detA (g y)) l x
      = detA (g x) * ∑ μ, ∑ α, invMet g x μ α * dgAt g x l α μ := by
  unfold dd
  have hc : fderiv ℝ (fun y => detA (g y)) x = (fderiv ℝ detA (g x)).comp (fderiv ℝ g x) :=
    fderiv_comp (g := detA) x (differentiable_detA _) (hg.differentiable x)
  rw [hc, ContinuousLinearMap.comp_apply,
    fderiv_arr (fun α β => hg.diff α β x), fderiv_detA _ _ (hg.isUnit x)]
  congr 1

/-- `∂_l √(-det G) = √(-det G) Γ^μ_{μl}`. -/
theorem dd_sqrtDet (x : X) (l : Fin 4) :
    dd (sqrtDet g) l x = sqrtDet g x * ∑ μ, chris (invMet g x) (dgAt g x) μ μ l := by
  have hpos : 0 < - detA (g x) := by linarith [hg.neg x]
  have hdiffdet : DifferentiableAt ℝ (fun y => detA (g y)) x :=
    (differentiable_detA _).comp x (hg.differentiable x)
  have hsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (- detA (g x)))) (- detA (g x)) :=
    Real.hasDerivAt_sqrt (ne_of_gt hpos)
  have hcomp : fderiv ℝ (sqrtDet g) x
      = (1 / (2 * Real.sqrt (- detA (g x)))) • fderiv ℝ (fun y => - detA (g y)) x := by
    unfold sqrtDet
    exact (hsq.comp_hasFDerivAt x hdiffdet.neg.hasFDerivAt).fderiv
  have hneg : fderiv ℝ (fun y => - detA (g y)) x = - fderiv ℝ (fun y => detA (g y)) x :=
    fderiv_neg
  have hdd : dd (sqrtDet g) l x
      = (1 / (2 * Real.sqrt (- detA (g x)))) * (- dd (fun y => detA (g y)) l x) := by
    unfold dd
    rw [hcomp, hneg]
    rfl
  rw [hdd, hg.dd_det x l, christoffel_contract (invMet g x) (dgAt g x) (hg.inv_symm x)
    (fun l α β => by unfold dgAt; congr 1; funext y; exact hg.symm y α β) l]
  unfold sqrtDet
  have hs : Real.sqrt (- detA (g x)) ^ 2 = - detA (g x) := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (- detA (g x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  rw [hs]
  ring

/-- **Covariant divergence of an antisymmetric tensor.**
`√(-G) (∂_μ F^{μν} + Γ^μ_{μl} F^{lν} + Γ^ν_{μl} F^{μl}) = ∂_μ (√(-G) F^{μν})`. -/
theorem covariant_divergence_antisymm (F : Fin 4 → Fin 4 → X → ℝ)
    (hF : ∀ μ ν, Differentiable ℝ (F μ ν)) (hanti : ∀ μ ν x, F μ ν x = - F ν μ x)
    (ν : Fin 4) (x : X) :
    sqrtDet g x * ((∑ μ, dd (F μ ν) μ x)
        + (∑ μ, ∑ l, chris (invMet g x) (dgAt g x) μ μ l * F l ν x)
        + (∑ μ, ∑ l, chris (invMet g x) (dgAt g x) ν μ l * F μ l x))
      = ∑ μ, dd (fun y => sqrtDet g y * F μ ν y) μ x := by
  have hdg : ∀ l α β, dgAt g x l α β = dgAt g x l β α := fun l α β => by
    unfold dgAt; congr 1; funext y; exact hg.symm y α β
  rw [christoffel_antisymm_zero (invMet g x) (dgAt g x) hdg (fun μ l => F μ l x)
    (fun μ l => hanti μ l x) ν, add_zero]
  have hpos : 0 < - detA (g x) := by linarith [hg.neg x]
  have hsd : DifferentiableAt ℝ (sqrtDet g) x := by
    unfold sqrtDet
    exact ((differentiable_detA _).comp x (hg.differentiable x)).neg.sqrt (ne_of_gt hpos)
  have hprod : ∀ μ, dd (fun y => sqrtDet g y * F μ ν y) μ x
      = dd (sqrtDet g) μ x * F μ ν x + sqrtDet g x * dd (F μ ν) μ x := by
    intro μ
    unfold dd
    rw [fderiv_fun_mul hsd (hF μ ν x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hB : ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) μ μ l * F l ν x
      = ∑ l, (∑ μ, chris (invMet g x) (dgAt g x) μ μ l) * F l ν x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  rw [hB, Finset.sum_congr rfl (fun μ _ => hprod μ), Finset.sum_add_distrib, mul_add, add_comm]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => by rw [hg.dd_sqrtDet x l]; ring

end LorentzField

end QEG.Unification
