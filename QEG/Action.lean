module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Theorem 5.1: the history action, continuous version

The response is a one-form `𝓔 : C → C →L[ℝ] ℝ` on a chart of configurations, an
open convex subset of a real normed space (finite or infinite dimensional). Its
curvature `Ω(h, k) = D𝓔[h](k) - D𝓔[k](h)` is the response accumulated around an
infinitesimal rectangle; the zero circulation of primitive closed histories
(`circulation_zero`) makes it vanish. Then `𝓔 = D𝒮` for a scalar history action
`𝒮`, unique up to an additive constant. The existence is the Poincaré lemma for
closed 1-forms on convex sets, available in Mathlib
(`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`); this is the
Vainberg–Helmholtz construction of the paper.
-/

namespace QEG.Action

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- **Theorem 5.1 (history action).** A differentiable response one-form with
vanishing curvature on an open convex chart is the differential of a scalar
history action. -/
theorem history_action {s : Set C} (hconv : Convex ℝ s) (hopen : IsOpen s)
    (𝓔 : C → C →L[ℝ] ℝ) (hdiff : DifferentiableOn ℝ 𝓔 s)
    (hΩ : ∀ G ∈ s, ∀ h k, fderiv ℝ 𝓔 G h k = fderiv ℝ 𝓔 G k h) :
    ∃ 𝒮 : C → ℝ, ∀ G ∈ s, HasFDerivAt 𝒮 (𝓔 G) G :=
  hconv.exists_forall_hasFDerivAt_of_fderiv_symmetric hopen hdiff hΩ

/-- **Uniqueness up to a constant.** Two history actions with the same
differential on an open convex chart differ by a constant. -/
theorem history_action_unique {s : Set C} (hconv : Convex ℝ s) (hopen : IsOpen s)
    (𝓔 : C → C →L[ℝ] ℝ) (𝒮₁ 𝒮₂ : C → ℝ)
    (h₁ : ∀ G ∈ s, HasFDerivAt 𝒮₁ (𝓔 G) G) (h₂ : ∀ G ∈ s, HasFDerivAt 𝒮₂ (𝓔 G) G)
    {G₀ G : C} (hG₀ : G₀ ∈ s) (hG : G ∈ s) :
    𝒮₁ G - 𝒮₂ G = 𝒮₁ G₀ - 𝒮₂ G₀ := by
  have hd : ∀ x ∈ s, HasFDerivAt (fun y => 𝒮₁ y - 𝒮₂ y) (0 : C →L[ℝ] ℝ) x := by
    intro x hx
    have := (h₁ x hx).sub (h₂ x hx)
    rw [sub_self] at this
    exact this
  have hdiff : DifferentiableOn ℝ (fun y => 𝒮₁ y - 𝒮₂ y) s :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hzero : ∀ x ∈ s, fderivWithin ℝ (fun y => 𝒮₁ y - 𝒮₂ y) s x = 0 := by
    intro x hx
    rw [fderivWithin_eq_fderiv (hopen.uniqueDiffOn x hx) (hd x hx).differentiableAt]
    exact (hd x hx).fderiv
  exact hconv.is_const_of_fderivWithin_eq_zero hdiff hzero hG hG₀

end QEG.Action
