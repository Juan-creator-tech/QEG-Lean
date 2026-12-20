module

public import QEG.Unification.PhaseStressCurved

/-!
# Covariant divergence of the phase stress (Theorem 6.1 (ii))

`Θ^{αβ}` is symmetric; raising the second index of the mixed stress density gives `S Θ^{μκ}`
(`raise_Td`); the Christoffel term `Γ^λ_{μν} 𝔗^μ{}_λ` equals `½ S ∂_ν G_{αβ} Θ^{αβ}`
(`christoffel_stress`); hence `∇_μ 𝔗^μ{}_ν = ∂_μ 𝔗^μ{}_ν - Γ^λ_{μν} 𝔗^μ{}_λ` is the force density
`(∂_μ 𝔣^{μρ}) f_{νρ}` on every Lorentzian metric (`stress_covariant_divergence`).
-/

@[expose] public section

namespace QEG.Unification

open QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- `Θ^{αβ}` is symmetric for a symmetric inverse metric. -/
theorem ThetaA_symm (W F : Fin 4 → Fin 4 → ℝ) (hW : ∀ i j, W i j = W j i) (α β : Fin 4) :
    ThetaA W F α β = ThetaA W F β α := by
  unfold ThetaA fupA fsqA
  rw [hW α β]
  congr 1
  fin_cases α <;> fin_cases β <;>
    simp only [Fin.sum_univ_four, hW 1 0, hW 2 0, hW 3 0, hW 2 1, hW 3 1, hW 3 2] <;> ring

section Field

variable {g : X → Fin 4 → Fin 4 → ℝ} (hg : LorentzField g) {a : Fin 4 → X → ℝ}
  (ha : ∀ ν, ContDiff ℝ 2 (a ν))

include hg in
theorem dgAt_symm (x : X) (l α β : Fin 4) : dgAt g x l α β = dgAt g x l β α := by
  unfold dgAt
  have : (fun y => g y α β) = fun y => g y β α := funext fun y => hg.symm y α β
  rw [this]

include hg in
/-- Raising the second index of the mixed stress density gives `S Θ^{μκ}`. -/
theorem raise_Td (x : X) (μ κ : Fin 4) :
    ∑ l, invMet g x κ l * Td g a μ l x =
      sqrtDet g x * ThetaA (invMet g x) (fun i j => curv a i j x) μ κ := by
  have hsym : ∀ i j, invMet g x i j = invMet g x j i := hg.inv_symm x
  have hfd : ∀ μ ρ, fd g a μ ρ x =
      sqrtDet g x * fupA (invMet g x) (fun i j => curv a i j x) μ ρ := fun _ _ => rfl
  have hQ : Qd g a x = sqrtDet g x * fsqA (invMet g x) (fun i j => curv a i j x) := by
    unfold Qd fsqA
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hfd]; ring
  have h1 : ∑ l, invMet g x κ l * ∑ ρ, fd g a μ ρ x * curv a l ρ x =
      sqrtDet g x * ∑ ρ, fupA (invMet g x) (fun i j => curv a i j x) μ ρ *
        ∑ k, invMet g x κ k * curv a k ρ x := by
    simp only [hfd, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 : ∑ l, invMet g x κ l * ((1 / 4) * (if μ = l then (1 : ℝ) else 0) * Qd g a x) =
      (1 / 4) * invMet g x κ μ * Qd g a x := by
    rw [Finset.sum_eq_single μ (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
    simp only [if_true]; ring
  unfold Td
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, hQ, hsym κ μ]
  unfold ThetaA
  ring

include hg in
/-- The Christoffel term of the covariant divergence of the mixed stress density:
`Γ^λ_{μν} 𝔗^μ{}_λ = ½ S ∂_ν G_{αβ} Θ^{αβ}`. -/
theorem christoffel_stress (x : X) (ν : Fin 4) :
    ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x =
      (1 / 2) * sqrtDet g x * ∑ α, ∑ β, dgAt g x ν α β *
        ThetaA (invMet g x) (fun i j => curv a i j x) α β := by
  have hsym : ∀ i j, invMet g x i j = invMet g x j i := hg.inv_symm x
  have hΘs : ∀ i j, ThetaA (invMet g x) (fun i j => curv a i j x) i j =
      ThetaA (invMet g x) (fun i j => curv a i j x) j i := fun i j => ThetaA_symm _ _ hsym i j
  have step : ∀ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x =
      (1 / 2) * ∑ κ, (dgAt g x μ κ ν + dgAt g x ν κ μ - dgAt g x κ μ ν) *
        (sqrtDet g x * ThetaA (invMet g x) (fun i j => curv a i j x) μ κ) := by
    intro μ
    simp only [← raise_Td hg x μ]
    unfold chris
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hsym l κ]; ring
  have c13 : ∑ μ, ∑ κ, dgAt g x μ κ ν *
        (sqrtDet g x * ThetaA (invMet g x) (fun i j => curv a i j x) μ κ) =
      ∑ μ, ∑ κ, dgAt g x κ μ ν *
        (sqrtDet g x * ThetaA (invMet g x) (fun i j => curv a i j x) μ κ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hΘs]
  have c2 : ∑ μ, ∑ κ, dgAt g x ν κ μ *
        (sqrtDet g x * ThetaA (invMet g x) (fun i j => curv a i j x) μ κ) =
      sqrtDet g x * ∑ α, ∑ β, dgAt g x ν α β *
        ThetaA (invMet g x) (fun i j => curv a i j x) α β := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hΘs i j]; ring
  have key : ∑ μ, ∑ κ, (dgAt g x μ κ ν + dgAt g x ν κ μ - dgAt g x κ μ ν) *
        (sqrtDet g x * ThetaA (invMet g x) (fun i j => curv a i j x) μ κ) =
      sqrtDet g x * ∑ α, ∑ β, dgAt g x ν α β *
        ThetaA (invMet g x) (fun i j => curv a i j x) α β := by
    simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [c13, c2]; ring
  rw [Finset.sum_congr rfl fun μ _ => step μ, ← Finset.mul_sum, key]
  ring

include hg ha in
/-- **Covariant divergence of the phase stress**: on every Lorentzian metric,
`∇_μ 𝔗^μ{}_ν = ∂_μ 𝔗^μ{}_ν - Γ^λ_{μν} 𝔗^μ{}_λ = (∂_μ 𝔣^{μρ}) f_{νρ}`. -/
theorem stress_covariant_divergence (x : X) (ν : Fin 4) :
    ∑ μ, dd (Td g a μ ν) μ x - ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x =
      ∑ ρ, (∑ μ, dd (fd g a μ ρ) μ x) * curv a ν ρ x := by
  rw [stress_divergence hg ha x ν, christoffel_stress hg x ν]
  ring

end Field

end QEG.Unification
