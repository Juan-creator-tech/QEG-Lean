module

public import Mathlib

/-!
# Paper I, Lemma «The physical quotient is a manifold»: descent to the leaf space in a Frobenius chart

In a Frobenius chart of the radical (`radical_integrable`, Frobenius cited) the coordinates split as
`(x, y) ∈ ℝ^k × ℝ^m`, the leaves are `y = const` and the radical at every point is `ℝ^k × {0}`.

* `leaf_descent`: if `G` is invariant along the leaves (`∂_x G = 0`, the hypothesis `L_X G = 0` for
  the coordinate fields of the radical) and its radical is `ℝ^k × {0}` at every point, then `G` is
  basic: there is a field `Ḡ` on the local leaf space `ℝ^m` with
  `G_{(x,y)}((a, b), (a', b')) = Ḡ_y(b, b')`, and `Ḡ_y` is nondegenerate.
-/

@[expose] public section

namespace QEG.PaperI

variable {k m : ℕ}

local notation "Ek" => EuclideanSpace ℝ (Fin k)
local notation "Em" => EuclideanSpace ℝ (Fin m)

/-- **Descent of a leaf-invariant form with radical along the leaves.** -/
theorem leaf_descent (G : Ek × Em → (Ek × Em) → (Ek × Em) → ℝ)
    (hbil : ∀ p, ∀ u v w : Ek × Em, ∀ c : ℝ, G p (u + c • v) w = G p u w + c * G p v w)
    (hsymm : ∀ p u v, G p u v = G p v u)
    (hdiff : ∀ u v, Differentiable ℝ fun p => G p u v)
    (hinv : ∀ u v p (a : Ek), fderiv ℝ (fun p => G p u v) p (a, 0) = 0)
    (hrad : ∀ p (v : Ek × Em), (∀ w, G p v w = 0) ↔ v.2 = 0) :
    ∃ Gb : Em → Em → Em → ℝ,
      (∀ x y a b a' b', G (x, y) (a, b) (a', b') = Gb y b b') ∧
      ∀ y b, (∀ b', Gb y b b' = 0) → b = 0 := by
  -- `G` does not depend on the leaf coordinate
  have hconst : ∀ u v (x x' : Ek) (y : Em), G (x, y) u v = G (x', y) u v := by
    intro u v x x' y
    set f : Ek → ℝ := fun z => G (z, y) u v
    have hf : ∀ z, HasFDerivAt f (0 : Ek →L[ℝ] ℝ) z := by
      intro z
      have hd := ((hdiff u v) (z, y)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z y)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun (a : Ek) => ?_)
      rw [ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, hinv]
    exact is_const_of_fderiv_eq_zero (fun z => (hf z).differentiableAt)
      (fun z => (hf z).fderiv) x x'
  -- `G` only sees the transverse components
  have hleaf : ∀ p (a : Ek) (w : Ek × Em), G p (a, 0) w = 0 := fun p a w =>
    (hrad p (a, 0)).mpr rfl w
  have hsplit : ∀ p a b a' b', G p (a, b) (a', b') = G p (0, b) (0, b') := by
    intro p a b a' b'
    have e1 : ((a, b) : Ek × Em) = (0, b) + (1 : ℝ) • (a, 0) := by ext <;> simp
    have e2 : ((a', b') : Ek × Em) = (0, b') + (1 : ℝ) • (a', 0) := by ext <;> simp
    rw [e1, hbil, hleaf, mul_zero, add_zero, hsymm, e2, hbil, hleaf, mul_zero, add_zero, hsymm]
  refine ⟨fun y b b' => G (0, y) (0, b) (0, b'), fun x y a b a' b' => ?_, fun y b hb => ?_⟩
  · rw [hsplit, hconst _ _ x 0 y]
  · have : ∀ w : Ek × Em, G (0, y) (0, b) w = 0 := by
      intro w
      rw [show w = (w.1, w.2) from rfl, hsplit]
      exact hb w.2
    exact (hrad (0, y) (0, b)).mp this
