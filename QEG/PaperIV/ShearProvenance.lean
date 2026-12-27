module

public import Mathlib

/-!
# Long Paper II, Proposition 15.2: the isotropic shear block is massless

An unmarked `O(3)`-invariant algebraic quadratic term on the traceless carrier is `½m_S² tr S²`
(invariant forms on an irreducible block are scalar: Schur, CITED). If it vanishes on the TT plane
of a propagation direction, it vanishes: a nonzero symmetric `S` has `tr S² > 0`.
`tt_element` exhibits a nonzero traceless TT element for the direction `e₃`.
-/

@[expose] public section

namespace QEG.PaperIV

open Matrix

/-- `tr(S²) > 0` for a nonzero symmetric real matrix. -/
theorem trace_sq_pos {n : Type*} [Fintype n] (S : Matrix n n ℝ) (hS : Sᵀ = S) (h0 : S ≠ 0) :
    0 < (S * S).trace := by
  have e : (S * S).trace = ∑ i, ∑ j, S i j ^ 2 := by
    simp only [trace, diag, mul_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have : S j i = S i j := by rw [← transpose_apply S i j, hS]
    simp only [this]; ring
  rw [e]
  obtain ⟨i, j, hij⟩ : ∃ i j, S i j ≠ 0 := by
    by_contra h; push Not at h; exact h0 (Matrix.ext h)
  have : 0 < ∑ j, S i j ^ 2 :=
    lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun j => S i j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun i => ∑ j, S i j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- **Long II Prop. 15.2**: if the invariant mass form `½m tr S²` vanishes on a nonzero symmetric
TT element, then `m = 0`. -/
theorem shear_massless (m : ℝ) (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) (h0 : S ≠ 0)
    (hTT : m / 2 * (S * S).trace = 0) : m = 0 := by
  have := trace_sq_pos S hS h0
  rcases mul_eq_zero.1 hTT with h | h
  · linarith
  · linarith

/-- A nonzero TT element for the direction `e₃`: `diag(1, −1, 0)`, symmetric, traceless,
annihilating `e₃`. -/
theorem tt_element :
    let S : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, -1, 0]
    Sᵀ = S ∧ S.trace = 0 ∧ S *ᵥ ![0, 0, 1] = 0 ∧ S ≠ 0 := by
  intro S
  refine ⟨by simp [S], by simp [S, trace, Fin.sum_univ_three], ?_, ?_⟩
  · ext i; fin_cases i <;> simp [S, mulVec, dotProduct, Fin.sum_univ_three]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [S] at this

end QEG.PaperIV
