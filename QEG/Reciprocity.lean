module

public import QEG.Generation

@[expose] public section

/-!
# QEG, Paper I, Theorem 5.1: closed returns make the response reciprocal

* `circulation_zero`: the response accumulated around a primitive closed history
  vanishes. It is odd under reversal (additivity of the accumulated response), and
  by the principle of generation it is even under reversal (no record of the sense
  of traversal exists, so reversal is an automorphism of the recorded data of the
  return, Prop. 3.6, and a physical quantity is invariant, Prop. 3.3).
* `history_action`: if the accumulated response is additive along histories and
  vanishes on closed ones, it is the difference of a scalar history action,
  unique up to an additive constant.
-/

namespace QEG

/-! ## Zero circulation -/

/-- **Theorem 5.1, zero circulation.** Let `rev` be the reversal of closed
histories, an automorphism of the recorded data of the return (Prop. 3.6), and
`A` the accumulated response, odd under reversal. If `A` is physical, it vanishes. -/
theorem circulation_zero {Γ : Type*} (S : Stage (Equiv.Perm Γ)) (rev : Equiv.Perm Γ)
    (hrev : rev ∈ S.Aut) (A : Γ → ℝ)
    (hodd : ∀ γ, A (rev γ) = -A γ)
    (hphys : InvariantFun S A) (γ : Γ) : A γ = 0 := by
  have h1 : A (rev • γ) = A γ := hphys rev hrev γ
  have h2 : A (rev • γ) = A (rev γ) := rfl
  rw [h2, hodd] at h1
  linarith

/-! ## The history action -/

/-- The response accumulated along a polygonal history `x₀ → x₁ → ⋯ → xₙ`, with
`a x y` the response of an elementary step. -/
def accumulated {C : Type*} (a : C → C → ℝ) : List C → ℝ
  | x :: y :: rest => a x y + accumulated a (y :: rest)
  | _ => 0

/-- **Theorem 5.1, history action.** If the elementary response is odd under
reversal of a step and every closed history has zero accumulated response, the
response is the difference of a scalar history action `𝒮`. -/
theorem history_action {C : Type*} (a : C → C → ℝ)
    (hodd : ∀ x y, a y x = -a x y)
    (hclosed : ∀ l : List C, l.head? = l.getLast? → accumulated a l = 0) (x₀ : C) :
    ∃ 𝒮 : C → ℝ, ∀ x y, a x y = 𝒮 y - 𝒮 x := by
  refine ⟨fun y => a x₀ y, fun x y => ?_⟩
  have h := hclosed [x₀, x, y, x₀] (by simp)
  simp only [accumulated] at h
  have := hodd x₀ y
  linarith

/-- Zero circulation makes the accumulated response depend only on the end
points: it equals `𝒮 (last) - 𝒮 (first)` along every history. -/
theorem accumulated_eq {C : Type*} (a : C → C → ℝ) (𝒮 : C → ℝ)
    (h𝒮 : ∀ x y, a x y = 𝒮 y - 𝒮 x) (x : C) (l : List C) :
    accumulated a (x :: l) = 𝒮 ((x :: l).getLast (by simp)) - 𝒮 x := by
  induction l generalizing x with
  | nil => simp [accumulated]
  | cons y rest ih =>
    simp only [accumulated]
    rw [ih y, h𝒮]
    simp [List.getLast_cons]

/-- **Uniqueness up to a constant.** -/
theorem history_action_unique {C : Type*} (𝒮₁ 𝒮₂ : C → ℝ)
    (h : ∀ x y, 𝒮₁ y - 𝒮₁ x = 𝒮₂ y - 𝒮₂ x) (x₀ : C) :
    ∀ y, 𝒮₁ y = 𝒮₂ y + (𝒮₁ x₀ - 𝒮₂ x₀) := by
  intro y
  have := h x₀ y
  linarith

end QEG
