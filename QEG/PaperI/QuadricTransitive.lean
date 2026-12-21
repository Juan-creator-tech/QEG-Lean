module

public import QEG.PaperI.Bridge

/-!
# Paper I, Proposition «The analytic one-pole tangent is quadratic»: transitivity on the quadrics

* `quadric_transitive`: for a symmetric bilinear form `G` of any signature, two vectors with the
  same nonzero value `G(x, x) = G(y, y) ≠ 0` are exchanged by a `G`-isometry: the reflection along
  `x − y`, or minus the reflection along `x + y` (one of the two is non-null, since
  `G(x−y, x−y) + G(x+y, x+y) = 4G(x, x) ≠ 0`).
* `invariant_scalar_quadric`: hence a scalar of one covector invariant under the isometries of `G`
  is a function of `q_G(k)` on the non-null covectors: `φ(k) = Φ(q_G(k))`, `Φ(c) := φ(k_c)` for any
  `k_c` with `q_G(k_c) = c` (the indefinite version of `SchurPole.invariant_scalar_of_norm`).
-/

@[expose] public section

namespace QEG.PaperI

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The isometries of `G` act transitively on each non-null quadric.** -/
theorem quadric_transitive (G : LinearMap.BilinForm ℝ V) (hsymm : ∀ x y, G x y = G y x) (x y : V)
    (hxy : G x x = G y y) (hx : G x x ≠ 0) :
    ∃ U : V ≃ₗ[ℝ] V, G.compl₁₂ (U : V →ₗ[ℝ] V) (U : V →ₗ[ℝ] V) = G ∧ U x = y := by
  have hsum : G (x - y) (x - y) + G (x + y) (x + y) = 4 * G x x := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]
    rw [hsymm y x]; linarith
  by_cases hm : G (x - y) (x - y) = 0
  · -- reflect along `x + y`, then negate
    have hp : G (x + y) (x + y) ≠ 0 := by
      intro h0; rw [hm, h0] at hsum; exact hx (by linarith)
    set U := gReflEquiv G hp (x + y) rfl
    refine ⟨U.trans (LinearEquiv.neg ℝ), ?_, ?_⟩
    · have hU := gRefl_isometry G hsymm hp (x + y) rfl
      ext a b
      have := congrArg (fun F : LinearMap.BilinForm ℝ V => F a b) hU
      simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe] at this ⊢
      simp only [LinearEquiv.trans_apply, LinearEquiv.coe_neg, Pi.neg_apply, id_eq, map_neg,
        LinearMap.neg_apply, neg_neg]
      exact this
    · have hk : G x (x + y) = G (x + y) (x + y) / 2 := by
        simp only [map_add, LinearMap.add_apply]; rw [hsymm x y]; linarith
      simp only [LinearEquiv.trans_apply, LinearEquiv.coe_neg, U, gReflEquiv,
        LinearEquiv.coe_ofInvolutive, gRefl_apply, hk]
      rw [show 2 / G (x + y) (x + y) * (G (x + y) (x + y) / 2) = 1 by field_simp]
      simp
  · set U := gReflEquiv G hm (x - y) rfl
    refine ⟨U, gRefl_isometry G hsymm hm (x - y) rfl, ?_⟩
    have hk : G x (x - y) = G (x - y) (x - y) / 2 := by
      simp only [map_sub, LinearMap.sub_apply]; rw [hsymm x y]; linarith
    simp only [U, gReflEquiv, LinearEquiv.coe_ofInvolutive, gRefl_apply, hk]
    rw [show 2 / G (x - y) (x - y) * (G (x - y) (x - y) / 2) = 1 by field_simp]
    simp

/-- **An isometry-invariant scalar is a function of the quadratic form on non-null vectors.** -/
theorem invariant_scalar_quadric {Y : Type*} (G : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, G x y = G y x) (φ : V → Y)
    (hφ : ∀ U : V ≃ₗ[ℝ] V, G.compl₁₂ (U : V →ₗ[ℝ] V) (U : V →ₗ[ℝ] V) = G → ∀ k, φ (U k) = φ k) :
    ∃ Φ : ℝ → Y, ∀ k, G k k ≠ 0 → φ k = Φ (G k k) := by
  classical
  refine ⟨fun c => if h : ∃ k, G k k = c ∧ c ≠ 0 then φ h.choose else φ 0, fun k hk => ?_⟩
  have hex : ∃ k', G k' k' = G k k ∧ G k k ≠ 0 := ⟨k, rfl, hk⟩
  simp only [dif_pos hex]
  obtain ⟨U, hU, hUk⟩ := quadric_transitive G hsymm k hex.choose hex.choose_spec.1.symm hk
  rw [← hUk, hφ U hU]

end QEG.PaperI
