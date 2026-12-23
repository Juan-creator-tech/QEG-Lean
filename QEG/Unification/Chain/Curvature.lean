module

public import QEG.Unification.Chain.JointAction

/-!
# The curvature jets of a metric field

**Starting point**: the presentation `jpt G a` of `JointAction`. For a symmetric nondegenerate metric field the lowered curvature is an algebraic
curvature tensor (`lowR_algCurv`), its contraction with `G⁻¹` is the scalar curvature of `G` (`Con_lowR`), and the first jet of the connection is
antisymmetric (`jF_antisymm`). These are the premises of `joint_form`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperII QEG.Connection QEG.Unification.Grading

local notation "X" => (Fin 4 → ℝ)

variable {N : ℕ}

theorem christoffel_comm (G : X → M4) (hs : ∀ y, (G y)ᵀ = G y) (y : X) (ρ μ ν : Fin 4) : christoffel G y ρ μ ν = christoffel G y ρ ν μ := by
  unfold christoffel
  have h : (fun y => G y μ ν) = fun y => G y ν μ := funext fun y => (congrFun (congrFun (hs y) μ) ν).symm
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h, add_comm (pd (fun y => G y σ ν) μ y)]

theorem lowR_algCurv {G : X → M4} (hG : ∀ i j, ContDiff ℝ 2 fun y => G y i j) (hs : ∀ y, (G y)ᵀ = G y) (hd : ∀ y, (G y).det ≠ 0) (x : X) :
    AlgCurv (cur4 (lowR G x)) where
  anti₁ a b c d := lowered_riemann_antisymm G hG hs hd (fun ρ μ ν => differentiable_christoffel G hG hd ρ μ ν) x b a c d
  anti₂ a b c d := by
    show ∑ e, G x a e * riemann G x e b c d = -∑ e, G x a e * riemann G x e b d c
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have : riemann G x e b c d = -riemann G x e b d c := by
      unfold riemann
      rw [neg_add, ← Finset.sum_neg_distrib, neg_sub]
      congr 1
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]; ring
  bianchi a b c d := by
    show ∑ e, G x a e * riemann G x e b c d + ∑ e, G x a e * riemann G x e c d b + ∑ e, G x a e * riemann G x e d b c = 0
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    have hc : ∀ i j, (fun y => christoffel G y e i j) = fun y => christoffel G y e j i := fun i j => funext fun y => christoffel_comm G hs y e i j
    have hc' : ∀ l i j, christoffel G x l i j = christoffel G x l j i := fun l i j => christoffel_comm G hs x l i j
    have : riemann G x e b c d + riemann G x e c d b + riemann G x e d b c = 0 := by
      unfold riemann
      rw [hc d b, hc c b, hc d c]
      have h1 : ∀ p q r s t u : ℝ, p + q + r = 0 → s + t + u = 0 → (p + s) + (q + t) + (r + u) = 0 := fun p q r s t u h1 h2 => by linarith
      refine h1 _ _ _ _ _ _ (by ring) ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [hc' l d b, hc' l c b, hc' l d c]; ring
    linear_combination G x a e * this

/-- **The contraction of the lowered curvature is the scalar curvature.** -/
theorem Con_lowR (G : X → M4) (x : X) (hs : (G x)ᵀ = G x) (hd : (G x).det ≠ 0) : Con (G x)⁻¹ (lowR G x) = QEG.Connection.scalar G x := by
  have hu : IsUnit (G x).det := hd.isUnit
  have hsi : ∀ a c, (G x)⁻¹ a c = (G x)⁻¹ c a := fun a c => by
    have h : ((G x)⁻¹)ᵀ = (G x)⁻¹ := by rw [Matrix.transpose_nonsing_inv, hs]
    exact congrFun (congrFun h c) a
  have h1 : ∀ c e, ∑ a, (G x)⁻¹ a c * G x a e = if c = e then 1 else 0 := fun c e => by
    have := congrFun (congrFun (Matrix.nonsing_inv_mul _ hu) c) e
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun a _ => by rw [hsi]
  unfold Con QEG.Connection.scalar ricci
  show ∑ a, ∑ b, ∑ c, ∑ d, (G x)⁻¹ a c * (G x)⁻¹ b d * ∑ e, G x a e * riemann G x e b c d = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ a, ∑ c, ∑ d, (G x)⁻¹ a c * (G x)⁻¹ b d * ∑ e, G x a e * riemann G x e b c d
      = ∑ d, ∑ c, ∑ e, (∑ a, (G x)⁻¹ a c * G x a e) * ((G x)⁻¹ b d * riemann G x e b c d) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [h1]
        simp

theorem jF_jpt (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : jF (jpt N G a x).jets = fun I => curv a (I 0) (I 1) x := rfl
theorem jR_jpt (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : jR (jpt N G a x).jets = lowR G x := rfl

theorem jF_antisymm (G : X → M4) (a : Fin 4 → X → ℝ) (x : X) : (cur2 (jF (jpt N G a x).jets))ᵀ = -cur2 (jF (jpt N G a x).jets) := by
  ext i j
  show curv a j i x = -curv a i j x
  unfold curv; ring

end QEG.Unification.Chain
