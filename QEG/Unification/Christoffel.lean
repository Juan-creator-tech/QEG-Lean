module

public import Mathlib

@[expose] public section

/-!
# Christoffel symbols: symmetry, contraction, and the antisymmetric divergence

At a point, `W^{να}` is the inverse metric and `dg λ α β = ∂_λ G_{αβ}`, symmetric in `α β`.
The Christoffel symbols are `Γ^ν_{μλ} = ½ W^{να} (∂_μ G_{αλ} + ∂_λ G_{αμ} - ∂_α G_{μλ})`.

* `christoffel_symm`: `Γ^ν_{μλ} = Γ^ν_{λμ}`;
* `christoffel_contract`: `Γ^μ_{μλ} = ½ W^{μα} ∂_λ G_{αμ}`, half the trace of `G⁻¹ ∂_λ G`;
* `christoffel_antisymm_zero`: `Γ^ν_{μλ} F^{μλ} = 0` for antisymmetric `F`.
-/

namespace QEG.Unification

/-- The Christoffel symbols at a point. -/
noncomputable def chris (W : Fin 4 → Fin 4 → ℝ) (dg : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ν μ l : Fin 4) : ℝ :=
  (1 / 2) * ∑ α, W ν α * (dg μ α l + dg l α μ - dg α μ l)

theorem christoffel_symm (W : Fin 4 → Fin 4 → ℝ) (dg : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hdg : ∀ l α β, dg l α β = dg l β α) (ν μ l : Fin 4) :
    chris W dg ν μ l = chris W dg ν l μ := by
  unfold chris
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hdg α μ l]
  ring

theorem christoffel_contract (W : Fin 4 → Fin 4 → ℝ) (dg : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hW : ∀ μ α, W μ α = W α μ) (_hdg : ∀ l α β, dg l α β = dg l β α) (l : Fin 4) :
    ∑ μ, chris W dg μ μ l = (1 / 2) * ∑ μ, ∑ α, W μ α * dg l α μ := by
  unfold chris
  rw [← Finset.mul_sum]
  congr 1
  have hcancel : ∑ μ, ∑ α, W μ α * (dg μ α l - dg α μ l) = 0 := by
    have hswap : ∑ μ, ∑ α, W μ α * dg α μ l = ∑ μ, ∑ α, W μ α * dg μ α l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ => by rw [hW]
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have : ∀ μ α, W μ α * (dg μ α l + dg l α μ - dg α μ l)
      = W μ α * dg l α μ + W μ α * (dg μ α l - dg α μ l) := fun μ α => by ring
  simp only [this, Finset.sum_add_distrib, hcancel, add_zero]

theorem christoffel_antisymm_zero (W : Fin 4 → Fin 4 → ℝ) (dg : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hdg : ∀ l α β, dg l α β = dg l β α) (F : Fin 4 → Fin 4 → ℝ)
    (hF : ∀ μ l, F μ l = - F l μ) (ν : Fin 4) :
    ∑ μ, ∑ l, chris W dg ν μ l * F μ l = 0 := by
  have h : ∑ μ, ∑ l, chris W dg ν μ l * F μ l = - ∑ μ, ∑ l, chris W dg ν μ l * F μ l := by
    calc ∑ μ, ∑ l, chris W dg ν μ l * F μ l = ∑ l, ∑ μ, chris W dg ν μ l * F μ l :=
          Finset.sum_comm
      _ = ∑ l, ∑ μ, - (chris W dg ν l μ * F l μ) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun μ _ => by
            rw [christoffel_symm W dg hdg ν μ l, hF]; ring
      _ = _ := by simp [Finset.sum_neg_distrib]
  linarith

end QEG.Unification
