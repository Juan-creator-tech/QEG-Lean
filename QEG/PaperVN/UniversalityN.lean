module

public import Mathlib
public import QEG.PaperV.Partials7

/-!
# Flow into the quantum–Einstein universality class (Paper V, Theorem 14.17 and Corollary 14.18)

Two pieces of the theorem that are not already in other modules:

* `contraction_factor`: the contraction factor of the Einstein-universality derivation,
  `ρ_b = max{b⁻², η_b/(1-η_b)}`, satisfies `0 ≤ ρ_b < 1` as soon as `b > 1` and `0 ≤ η_b < 1/2` (the mixing clause);
  this is what makes the irrelevant remainder of item (iv) contract (`QEG.Unification.Chain.flow_part`,
  `remainder_composition`).
* `tt_basis_independent`, `tt_exactly_two`: the retained tensor block transverse to a direction is spanned by exactly
  two independent polarizations `e⁺`, `e^×` (`QEG.PaperV.Partials.tt_two_dim`), on which the rotations about the
  direction act with angle `2θ` (`tt_helicity_two`): the two massless helicity-two modes of item (ii).
-/

@[expose] public section

namespace QEG.PaperVN.Universality

open QEG.PaperV.Partials Matrix

/-- **The contraction factor is below one** (Def. 14.15 (ix)): for a block factor `b > 1` and mixing ratio
`0 ≤ η < 1/2`, `ρ_b = max{b⁻², η/(1-η)}` lies in `[0, 1)`. -/
theorem contraction_factor {b η : ℝ} (hb : 1 < b) (_hη0 : 0 ≤ η) (hη : η < 1 / 2) :
    0 ≤ max (b⁻¹ ^ 2) (η / (1 - η)) ∧ max (b⁻¹ ^ 2) (η / (1 - η)) < 1 := by
  have h1 : 0 < 1 - η := by linarith
  refine ⟨le_max_of_le_left (sq_nonneg _), max_lt ?_ ?_⟩
  · have hb0 : 0 < b⁻¹ := inv_pos.mpr (by linarith)
    have hb1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    nlinarith
  · rw [div_lt_one h1]; linarith

/-- **The two polarizations are independent**: `α e⁺ + β e^× = 0` forces `α = β = 0`. -/
theorem tt_basis_independent (α β : ℝ) (h : α • ePlus + β • eCross = 0) : α = 0 ∧ β = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have hs : (0 : ℝ) < √2 := by positivity
  simp only [ePlus, eCross, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons] at h00 h01
  have e1 : α * (1 / √2) = 0 := by linarith
  have e2 : β * (1 / √2) = 0 := by linarith
  have hi : (1 / √2 : ℝ) ≠ 0 := by positivity
  exact ⟨(mul_eq_zero.mp e1).resolve_right hi, (mul_eq_zero.mp e2).resolve_right hi⟩

/-- **Exactly two helicity-two modes** (Thm 14.17 (ii)): every symmetric traceless strain transverse to `e₃` is a
unique combination of the two independent polarizations, and the rotation by `θ` about `e₃` turns `e⁺` by `2θ`. -/
theorem tt_exactly_two (S : Matrix (Fin 3) (Fin 3) ℝ) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : S *ᵥ ![0, 0, 1] = 0) :
    (∃ α β : ℝ, S = α • ePlus + β • eCross ∧
      ∀ α' β' : ℝ, S = α' • ePlus + β' • eCross → α' = α ∧ β' = β) ∧
    ∀ θ : ℝ, rot3 θ * ePlus * (rot3 θ)ᵀ = Real.cos (2 * θ) • ePlus + Real.sin (2 * θ) • eCross := by
  refine ⟨⟨√2 * S 0 0, √2 * S 0 1, tt_two_dim S hs ht hn, fun α' β' h' => ?_⟩, tt_helicity_two⟩
  have h2 := tt_two_dim S hs ht hn
  have h0 : (α' - √2 * S 0 0) • ePlus + (β' - √2 * S 0 1) • eCross = 0 := by
    have e : (α' - √2 * S 0 0) • ePlus + (β' - √2 * S 0 1) • eCross =
        (α' • ePlus + β' • eCross) - ((√2 * S 0 0) • ePlus + (√2 * S 0 1) • eCross) := by
      rw [sub_smul, sub_smul]; abel
    rw [e, ← h', ← h2, sub_self]
  obtain ⟨ha, hb⟩ := tt_basis_independent _ _ h0
  exact ⟨by linarith, by linarith⟩

end QEG.PaperVN.Universality
