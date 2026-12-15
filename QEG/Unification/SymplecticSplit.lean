module

public import Mathlib

@[expose] public section

/-!
# Gravity and electromagnetism: one symplectic form for both sectors

Let `ω` be the carrier symplectic form and `ι₁ : W₁ → E` (tensor block), `ι₂ : W₂ → E`
(phase block) the inclusions of the two sectors, with no mixed pairing.

* `restrict_antisymm`: the restriction of an antisymmetric form to a block is antisymmetric.
* `symplectic_split`: on `ι₁ x₁ + ι₂ x₂` the carrier form is the sum of its two restrictions;
  each sector carries the pullback of the one carrier form.
* `restrict_nondegenerate`: if the two blocks span `E`, `ι₁` is injective and `ω` is
  nondegenerate, the restriction of `ω` to the first block is nondegenerate; the
  gravitational sector is a symplectic subspace of the carrier.
-/

namespace QEG.Unification

variable {E W₁ W₂ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup W₁] [Module ℝ W₁]
  [AddCommGroup W₂] [Module ℝ W₂]

theorem restrict_antisymm (ω : LinearMap.BilinForm ℝ E) (hω : ∀ x y, ω y x = -ω x y)
    (ι : W₁ →ₗ[ℝ] E) (x y : W₁) : ω.compl₁₂ ι ι y x = -ω.compl₁₂ ι ι x y := by
  simp only [LinearMap.compl₁₂_apply]
  exact hω _ _

theorem symplectic_split (ω : LinearMap.BilinForm ℝ E) (ι₁ : W₁ →ₗ[ℝ] E) (ι₂ : W₂ →ₗ[ℝ] E)
    (h12 : ∀ x y, ω (ι₁ x) (ι₂ y) = 0) (h21 : ∀ x y, ω (ι₂ y) (ι₁ x) = 0)
    (x₁ y₁ : W₁) (x₂ y₂ : W₂) :
    ω (ι₁ x₁ + ι₂ x₂) (ι₁ y₁ + ι₂ y₂) = ω.compl₁₂ ι₁ ι₁ x₁ y₁ + ω.compl₁₂ ι₂ ι₂ x₂ y₂ := by
  simp [map_add, LinearMap.add_apply, h12, h21]

theorem restrict_nondegenerate (ω : LinearMap.BilinForm ℝ E) (ι₁ : W₁ →ₗ[ℝ] E)
    (ι₂ : W₂ →ₗ[ℝ] E) (h12 : ∀ x y, ω (ι₁ x) (ι₂ y) = 0)
    (hspan : ∀ e : E, ∃ x y, e = ι₁ x + ι₂ y) (hinj : Function.Injective ι₁)
    (hnd : ∀ e : E, (∀ e', ω e e' = 0) → e = 0) :
    ∀ x : W₁, (∀ y, ω.compl₁₂ ι₁ ι₁ x y = 0) → x = 0 := by
  intro x hx
  have h0 : ι₁ x = 0 := by
    apply hnd
    intro e'
    obtain ⟨y, z, rfl⟩ := hspan e'
    have := hx y
    simp only [LinearMap.compl₁₂_apply] at this
    simp [map_add, this, h12]
  exact hinj (by simpa using h0)

end QEG.Unification
