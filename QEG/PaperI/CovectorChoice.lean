module

public import Mathlib

/-!
# Choices of presentation in the chain: a covector orthogonal to the history covector

The chain fixes a non-characteristic covector `ξ₀` orthogonal to the history covector `ds`. It is a
choice of presentation, not a datum: for a nondegenerate symmetric form on a space of dimension at least
two, every non-null `ds` has a non-null orthogonal covector (`exists_perp_nonnull`).
-/

@[expose] public section

namespace QEG.PaperI

/-- **A non-null vector has a non-null orthogonal vector**, for a nondegenerate symmetric bilinear form
on a space of dimension at least two. -/
theorem exists_perp_nonnull {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (hnd : B.Nondegenerate) (h2 : 2 ≤ Module.finrank ℝ V)
    {d : V} (hd : B d d ≠ 0) : ∃ ξ, B d ξ = 0 ∧ B ξ ξ ≠ 0 := by
  by_contra H
  push Not at H
  -- the orthogonal of `d`
  set p : V →ₗ[ℝ] V := LinearMap.id - ((B d d)⁻¹ • (LinearMap.smulRight (B d) d))
  have hp : ∀ v, B d (p v) = 0 := by
    intro v
    have e : B d (p v) = B d v - (B d d)⁻¹ * B d v * B d d := by
      simp [p, map_sub, map_smul, smul_eq_mul]; ring
    rw [e]; field_simp; ring
  -- every vector orthogonal to `d` is null, so the form vanishes on the orthogonal (polarization)
  have hnull : ∀ u v, B (p u) (p v) = 0 := by
    intro u v
    have h1 := H (p u) (hp u)
    have h2 := H (p v) (hp v)
    have h3 := H (p u + p v) (by rw [map_add, hp, hp, add_zero])
    have hsym : B (p v) (p u) = B (p u) (p v) := hs.eq _ _
    simp only [map_add, LinearMap.add_apply] at h3
    linarith
  -- hence `p v` is in the radical of `B`
  have hrad : ∀ v, p v = 0 := by
    intro v
    apply hnd.1 (p v)
    intro w
    have hw : w = p w + ((B d d)⁻¹ * B d w) • d := by simp [p, smul_smul]
    rw [hw, map_add, map_smul, hnull, smul_eq_mul]
    have : B (p v) d = 0 := by rw [hs.eq]; exact hp v
    simp [this]
  -- so every vector is a multiple of `d`, against the dimension
  have hspan : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ {d} := by
    intro v _
    have hv : v = ((B d d)⁻¹ * B d v) • d := by
      have := hrad v; simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
        LinearMap.smulRight_apply] at this
      rw [sub_eq_zero] at this; rw [smul_smul] at this; exact this
    rw [hv]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have := Submodule.finrank_mono hspan
  rw [finrank_top] at this
  have hd0 : d ≠ 0 := fun h0 => hd (by simp [h0])
  rw [finrank_span_singleton hd0] at this
  omega

end QEG.PaperI
