module

public import Mathlib

@[expose] public section

/-!
# The metric part of the divergence of the phase stress

At a point, with `S = √(-G)`, inverse metric `W` (symmetric), metric derivative
`D_{ab} = ∂_ν G_{ab}` (symmetric) and field `F_{ab}` (antisymmetric), the derivatives
`∂_ν S = S · ½ W^{μα} D_{αμ}` and `∂_ν W^{ik} = - W^{ib} D_{bj} W^{jk}` give, for
`Q = S W^{αρ} W^{βσ} F_{ρσ} F_{αβ}`,

`-(1/4) ∂_ν Q |_{metric} = ½ S D_{αβ} Θ^{αβ}`,
`Θ^{αβ} = f^{αρ} f^β{}_ρ - ¼ W^{αβ} f_{ρσ} f^{ρσ}`

(`stress_metric_part`): the metric derivatives that the divergence of the stress density
produces are exactly the Christoffel term of its covariant divergence.
-/

namespace QEG.Unification

variable (S : ℝ) (W D F : Fin 4 → Fin 4 → ℝ)

/-- Raised field `f^{αβ}`. -/
noncomputable def fupA (α β : Fin 4) : ℝ := ∑ ρ, ∑ σ, W α ρ * W β σ * F ρ σ

/-- `f_{αβ} f^{αβ}`. -/
noncomputable def fsqA : ℝ := ∑ α, ∑ β, fupA W F α β * F α β

/-- `Θ^{αβ}`. -/
noncomputable def ThetaA (α β : Fin 4) : ℝ :=
  ∑ ρ, fupA W F α ρ * (∑ κ, W β κ * F κ ρ) - (1 / 4) * W α β * fsqA W F

/-- `∂_ν S`. -/
noncomputable def dSA : ℝ := S * ((1 / 2) * ∑ μ, ∑ α, W μ α * D α μ)

/-- `∂_ν W^{ik}`. -/
noncomputable def dWA (i k : Fin 4) : ℝ := - ∑ b, ∑ j, W i b * D b j * W j k

/-- The metric part of `∂_ν Q`. -/
noncomputable def metricPart : ℝ :=
  ∑ α, ∑ β, ∑ ρ, ∑ σ, (dSA S W D * W α ρ * W β σ + S * dWA W D α ρ * W β σ
    + S * W α ρ * dWA W D β σ) * F ρ σ * F α β

theorem P_eq_T (hW : ∀ i j, W i j = W j i) (j b : Fin 4) :
    (∑ α, ∑ β, ∑ ρ, ∑ σ, W α b * W j ρ * W β σ * F ρ σ * F α β) =
      ∑ ρ, fupA W F j ρ * (∑ κ, W b κ * F κ ρ) := by
  have h : ∀ κ, W b κ = W κ b := fun κ => hW b κ
  simp only [fupA, h]
  simp only [Fin.sum_univ_four]
  ring

theorem stress_metric_part (hW : ∀ i j, W i j = W j i) (hD : ∀ i j, D i j = D j i)
    (hF : ∀ i j, F i j = - F j i) :
    -(1 / 4) * metricPart S W D F = (1 / 2) * S * ∑ α, ∑ β, D α β * ThetaA W F α β := by
  -- split the three terms
  set A1 := ∑ α, ∑ β, ∑ ρ, ∑ σ, dSA S W D * W α ρ * W β σ * F ρ σ * F α β with hA1
  set A2 := ∑ α, ∑ β, ∑ ρ, ∑ σ, S * dWA W D α ρ * W β σ * F ρ σ * F α β with hA2
  set A3 := ∑ α, ∑ β, ∑ ρ, ∑ σ, S * W α ρ * dWA W D β σ * F ρ σ * F α β with hA3
  have hM : metricPart S W D F = A1 + A2 + A3 := by
    simp only [metricPart, A1, A2, A3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  -- A1 = dS · fsq
  have h1 : A1 = dSA S W D * fsqA W F := by
    simp only [A1, fsqA, fupA, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  -- A3 = A2 by exchanging (α, ρ) with (β, σ)
  have h3 : A3 = A2 := by
    simp only [A2, A3]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [hF σ ρ, hF β α]
    ring
  -- A2 = -S ∑ D_{bj} T_{jb}
  have pull : ∀ G : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      ∑ α, ∑ β, ∑ ρ, ∑ σ, ∑ b, ∑ j, G α β ρ σ b j =
        ∑ b, ∑ j, ∑ α, ∑ β, ∑ ρ, ∑ σ, G α β ρ σ b j := by
    intro G
    have step : ∀ H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
        ∑ α, ∑ β, ∑ ρ, ∑ σ, ∑ b, H α β ρ σ b = ∑ b, ∑ α, ∑ β, ∑ ρ, ∑ σ, H α β ρ σ b := by
      intro H
      calc _ = ∑ α, ∑ β, ∑ ρ, ∑ b, ∑ σ, H α β ρ σ b :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
        _ = ∑ α, ∑ β, ∑ b, ∑ ρ, ∑ σ, H α β ρ σ b :=
            Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
        _ = ∑ α, ∑ b, ∑ β, ∑ ρ, ∑ σ, H α β ρ σ b :=
            Finset.sum_congr rfl fun α _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [step (fun α β ρ σ b => ∑ j, G α β ρ σ b j)]
    exact Finset.sum_congr rfl fun b _ => step (fun α β ρ σ j => G α β ρ σ b j)
  have h2' : A2 = - S * ∑ b, ∑ j, D b j *
      (∑ α, ∑ β, ∑ ρ, ∑ σ, W α b * W j ρ * W β σ * F ρ σ * F α β) := by
    have hexp : A2 = ∑ α, ∑ β, ∑ ρ, ∑ σ, ∑ b, ∑ j,
        (- S * (D b j * (W α b * W j ρ * W β σ * F ρ σ * F α β))) := by
      simp only [A2, dWA]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, mul_neg, Finset.sum_neg_distrib]
      congr 1
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp, pull]
    simp only [Finset.mul_sum]
  have h2 : A2 = - S * ∑ b, ∑ j, D b j * ∑ ρ, fupA W F j ρ * (∑ κ, W b κ * F κ ρ) := by
    rw [h2']
    congr 1
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by
      rw [P_eq_T W F hW j b]
  -- the right-hand side
  have hR : ∑ α, ∑ β, D α β * ThetaA W F α β =
      (∑ b, ∑ j, D b j * ∑ ρ, fupA W F j ρ * (∑ κ, W b κ * F κ ρ))
        - (1 / 4) * (∑ μ, ∑ α, W μ α * D α μ) * fsqA W F := by
    simp only [ThetaA, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by rw [hD]
    · simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by rw [hD]; ring
  rw [hM, h3, h1, h2, hR]
  unfold dSA
  ring

end QEG.Unification
