module

public import QEG.PaperI.Quotient

/-!
# Paper I, Proposition «Covariant symplectic structure of the carrier action»

For a quadratic density with one derivative on each factor,
`ℒ = ½ Σ C^{μν}_{ab} ∂_μh^a ∂_νh^b` with `C^{μν}_{ab} = C^{νμ}_{ba}`, the first variation is
`⟨𝕂h, δh⟩ + ∂_μΘ^μ(h; δh)` with `Θ^μ(h; δh) = Σ C^{μν}_{ab} ∂_νh^b δh^a`, and the symplectic current
`ω^μ = Θ^μ(h₁; h₂) − Θ^μ(h₂; h₁)` has divergence `h₂·𝕂h₁ − h₁·𝕂h₂` (`symplectic_current_div`), hence
is conserved on solutions (`symplectic_current_closed`). Its degeneracy directions are the
linearized relabellings and the reduced space is the TT Cauchy space (Lee–Wald 1990; the on-shell
parametrization by a relabelling and a TT tensor is `kernel_parametrization`).
-/

@[expose] public section

namespace QEG.PaperI.Symplectic

variable {D m : ℕ}

/-- The Euler operator `𝕂h = −Σ C^{μν}_{ab} ∂_μ∂_νh^b`, from second derivatives `dd`. -/
def euler (C : Fin D → Fin D → Fin m → Fin m → ℝ) (dd : Fin D → Fin D → Fin m → ℝ) (a : Fin m) :
    ℝ :=
  -∑ μ, ∑ ν, ∑ b, C μ ν a b * dd μ ν b

/-- The divergence of `Θ^μ(h₁; h₂) − Θ^μ(h₂; h₁)` expanded by the Leibniz rule, from the values,
first and second derivatives of `h₁, h₂` at a point. -/
def divCurrent (C : Fin D → Fin D → Fin m → Fin m → ℝ) (v₁ v₂ : Fin m → ℝ)
    (d₁ d₂ : Fin D → Fin m → ℝ) (dd₁ dd₂ : Fin D → Fin D → Fin m → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ a, ∑ b,
    (C μ ν a b * (dd₁ μ ν b * v₂ a + d₁ ν b * d₂ μ a) -
      C μ ν a b * (dd₂ μ ν b * v₁ a + d₂ ν b * d₁ μ a))

/-- **The divergence of the symplectic current is `h₂·𝕂h₁ − h₁·𝕂h₂`.** -/
theorem symplectic_current_div (C : Fin D → Fin D → Fin m → Fin m → ℝ)
    (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) (v₁ v₂ : Fin m → ℝ) (d₁ d₂ : Fin D → Fin m → ℝ)
    (dd₁ dd₂ : Fin D → Fin D → Fin m → ℝ) :
    divCurrent C v₁ v₂ d₁ d₂ dd₁ dd₂ =
      ∑ a, v₁ a * euler C dd₂ a - ∑ a, v₂ a * euler C dd₁ a := by
  -- the gradient–gradient terms cancel by the symmetry of `C`
  have hcross : ∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (d₁ ν b * d₂ μ a) =
      ∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (d₂ ν b * d₁ μ a) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hC]; ring
  have reorder : ∀ (dd : Fin D → Fin D → Fin m → ℝ) (v : Fin m → ℝ),
      ∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (dd μ ν b * v a) =
        ∑ a, v a * ∑ μ, ∑ ν, ∑ b, C μ ν a b * dd μ ν b := by
    intro dd v
    calc ∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (dd μ ν b * v a)
        = ∑ μ, ∑ a, ∑ ν, ∑ b, C μ ν a b * (dd μ ν b * v a) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ a, ∑ μ, ∑ ν, ∑ b, C μ ν a b * (dd μ ν b * v a) := Finset.sum_comm
      _ = ∑ a, v a * ∑ μ, ∑ ν, ∑ b, C μ ν a b * dd μ ν b := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun b _ => ?_
          ring
  have split : divCurrent C v₁ v₂ d₁ d₂ dd₁ dd₂ =
      (∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (dd₁ μ ν b * v₂ a)) +
        (∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (d₁ ν b * d₂ μ a)) -
        (∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (dd₂ μ ν b * v₁ a)) -
        (∑ μ, ∑ ν, ∑ a, ∑ b, C μ ν a b * (d₂ ν b * d₁ μ a)) := by
    simp only [divCurrent, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [split, hcross, reorder dd₁ v₂, reorder dd₂ v₁]
  simp only [euler, mul_neg, Finset.sum_neg_distrib]
  ring

/-- **The symplectic current is conserved on solutions.** -/
theorem symplectic_current_closed (C : Fin D → Fin D → Fin m → Fin m → ℝ)
    (hC : ∀ μ ν a b, C μ ν a b = C ν μ b a) (v₁ v₂ : Fin m → ℝ) (d₁ d₂ : Fin D → Fin m → ℝ)
    (dd₁ dd₂ : Fin D → Fin D → Fin m → ℝ) (h₁ : ∀ a, euler C dd₁ a = 0)
    (h₂ : ∀ a, euler C dd₂ a = 0) : divCurrent C v₁ v₂ d₁ d₂ dd₁ dd₂ = 0 := by
  rw [symplectic_current_div C hC]
  simp [h₁, h₂]

end QEG.PaperI.Symplectic
