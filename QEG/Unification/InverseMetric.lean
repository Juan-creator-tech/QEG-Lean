module

public import QEG.Unification.CovariantDivergence

@[expose] public section

/-!
# The inverse metric field: differentiability and derivative

For a `C¹` Lorentzian metric field, the inverse metric `W = G⁻¹` is differentiable
(Cramer's rule: its entries are determinants divided by `det G ≠ 0`), and
`∂_l W^{ij} = - W^{ia} ∂_l G_{ab} W^{bj}`.
-/

namespace QEG.Unification

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

namespace LorentzField

variable {g : X → Fin 4 → Fin 4 → ℝ} (hg : LorentzField g)
include hg

theorem invMet_eq (y : X) (i j : Fin 4) :
    invMet g y i j = (detA (g y))⁻¹ *
      detA (fun a b => if a = j then (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b else g y a b) := by
  unfold invMet detA
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  have hu := hg.isUnit y
  rw [Ring.inverse_eq_inv']
  congr 2
  ext a b
  by_cases h : a = j
  · subst h; simp [Matrix.updateRow_self]
  · simp [h]

theorem differentiable_invMet (i j : Fin 4) : Differentiable ℝ (fun y => invMet g y i j) := by
  have hfun : (fun y => invMet g y i j) = fun y => (detA (g y))⁻¹ *
      detA (fun a b => if a = j then (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b else g y a b) :=
    funext fun y => hg.invMet_eq y i j
  rw [hfun]
  intro x
  have hdet : DifferentiableAt ℝ (fun y => detA (g y)) x :=
    (differentiable_detA _).comp x (hg.differentiable x)
  have hne : detA (g x) ≠ 0 := ne_of_lt (hg.neg x)
  have harr : DifferentiableAt ℝ
      (fun y => (fun a b => if a = j then (Pi.single i (1 : ℝ) : Fin 4 → ℝ) b else g y a b)) x := by
    rw [differentiableAt_pi]; intro a; rw [differentiableAt_pi]; intro b
    by_cases h : a = j
    · simp only [h, ite_true]; exact differentiableAt_const _
    · simp only [h, ite_false]; exact hg.diff a b x
  exact (hdet.inv hne).mul ((differentiable_detA _).comp x harr)

theorem inv_mul (y : X) (i j : Fin 4) :
    ∑ b, invMet g y i b * g y b j = if i = j then 1 else 0 := by
  have := congrArg (fun M => M i j) (Matrix.nonsing_inv_mul (Matrix.of (g y)) (hg.isUnit y))
  simpa [Matrix.mul_apply, invMet, Matrix.one_apply] using this

theorem mul_inv (y : X) (i j : Fin 4) :
    ∑ b, g y i b * invMet g y b j = if i = j then 1 else 0 := by
  have := congrArg (fun M => M i j) (Matrix.mul_nonsing_inv (Matrix.of (g y)) (hg.isUnit y))
  simpa [Matrix.mul_apply, invMet, Matrix.one_apply] using this

/-- **Derivative of the inverse metric.** `∂_l W^{ik} = - W^{ib} ∂_l G_{bj} W^{jk}`. -/
theorem dd_invMet (x : X) (l i k : Fin 4) :
    dd (fun y => invMet g y i k) l x
      = - ∑ b, ∑ j, invMet g x i b * dgAt g x l b j * invMet g x j k := by
  -- differentiate `∑_b W^{ib} G_{bj} = δ_ij`
  have hW := hg.differentiable_invMet
  have hd : ∀ j, ∑ b, (dd (fun y => invMet g y i b) l x * g x b j
      + invMet g x i b * dgAt g x l b j) = 0 := by
    intro j
    have hconst : (fun y => ∑ b, invMet g y i b * g y b j) = fun _ => if i = j then 1 else 0 :=
      funext fun y => hg.inv_mul y i j
    have h0 : dd (fun y => ∑ b, invMet g y i b * g y b j) l x = 0 := by
      rw [hconst]; unfold dd; simp
    rw [← h0]
    unfold dd dgAt dd
    rw [show (fun y => ∑ b, invMet g y i b * g y b j)
        = ∑ b, (fun y => invMet g y i b * g y b j) by funext y; simp,
      fderiv_sum (fun b _ => (show DifferentiableAt ℝ (fun y => invMet g y i b * g y b j) x from
        (hW i b x).mul (hg.diff b j x)))]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [fderiv_fun_mul (hW i b x) (hg.diff b j x)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  -- contract with `W^{jk}` and use `G W = 1`
  have hsum : ∑ j, (∑ b, (dd (fun y => invMet g y i b) l x * g x b j
      + invMet g x i b * dgAt g x l b j)) * invMet g x j k = 0 := by
    simp [hd]
  have hsplit : ∑ j, (∑ b, (dd (fun y => invMet g y i b) l x * g x b j
      + invMet g x i b * dgAt g x l b j)) * invMet g x j k
      = dd (fun y => invMet g y i k) l x
        + ∑ b, ∑ j, invMet g x i b * dgAt g x l b j * invMet g x j k := by
    have h1 : ∑ j, ∑ b, dd (fun y => invMet g y i b) l x * g x b j * invMet g x j k
        = dd (fun y => invMet g y i k) l x := by
      rw [Finset.sum_comm]
      have : ∀ b, ∑ j, dd (fun y => invMet g y i b) l x * g x b j * invMet g x j k
          = dd (fun y => invMet g y i b) l x * (if b = k then 1 else 0) := fun b => by
        rw [← hg.mul_inv x b k, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    rw [h1]
    congr 1
    rw [Finset.sum_comm]
  linarith [hsum, hsplit]

end LorentzField

end QEG.Unification
