module

public import QEG.PaperI.EHCarrier

/-!
# Paper I, consistency: the density on a transverse polarization

At the comparison `diag(1, −1, −1, −1)`, for the derivatives `m_μ ε` with `m = (a, b, 0, 0)` and `ε = diag(0, 0, 1, −1)`,
`𝓛 = −(a² − b²)/2`.
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.TT FieldBlock.RetWitness Block

theorem G₁_sqrt : Real.sqrt |G₁.det| = 1 := by
  have : G₁.det = -1 := by
    rw [G₁, det_diagonal, Fintype.prod_sum_type]; simp [Fin.prod_univ_two, sg]
  rw [this]; simp

theorem G₁_inv : G₁⁻¹ = G₁ := by
  refine inv_eq_right_inv ?_
  rw [G₁, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
  simp only [sg]; split_ifs <;> norm_num

/-- the polarization -/
def ep : Matrix (Idx 2) (Idx 2) ℝ := epsM 0 1

theorem ep_apply (i j : Idx 2) : ep i j = if i = j then (if i = .inr 0 then 1 else if i = .inr 1 then -1 else 0) else 0 := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [ep, epsM, eps]

/-- the connection of the polarization -/
theorem Ga_ep (a b : ℝ) (ρ μ ν : Idx 2) : Ga G₁ (fun μ => kv a b μ • ep) ρ μ ν =
    1 / 2 * (sg 1 ρ * (kv a b μ * ep ρ ν + kv a b ν * ep ρ μ - kv a b ρ * ep μ ν)) := by
  rw [Ga, G₁_inv]
  congr 1
  rw [Finset.sum_eq_single ρ]
  · simp [G₁]
  · intro σ _ h; simp [G₁, diagonal_apply, Ne.symm h]
  · simp

theorem Wd_G₁ (σ ν : Idx 2) : Wd G₁ σ ν = if σ = ν then sg 1 σ else 0 := by
  rw [Wd, G₁_sqrt, one_mul, G₁_inv, G₁, diagonal_apply]

theorem dWd_ep (t : ℝ) (σ ν : Idx 2) : dWd G₁ (t • ep) σ ν = -(t * ep σ ν) := by
  rw [dWd_smul, dWd, G₁_sqrt, G₁_inv]
  have h1 : trace (G₁ * ep) = 0 := by
    simp [Matrix.trace, G₁, diagonal_mul, ep_apply, sg, Fintype.sum_sum_type, Fin.sum_univ_two]
  have h2 : (G₁ * ep * G₁) σ ν = ep σ ν := by
    rw [G₁, mul_diagonal, diagonal_mul, ep_apply]
    rcases σ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;> simp [sg]
  rw [h1, h2]; ring

set_option maxHeartbeats 3200000 in
/-- **The density of a transverse polarization.** -/
theorem Ld_ep (a b : ℝ) : Ld G₁ (fun μ => kv a b μ • ep) = -((a ^ 2 - b ^ 2) / 2) := by
  have hG : ∀ ρ μ ν, Ga G₁ (fun μ => kv a b μ • ep) ρ μ ν = _ := Ga_ep a b
  unfold Ld
  simp only [hG, Wd_G₁, dWd_ep]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, ep_apply, sg, kv]
  simp
  ring

end QEG.PaperI.EH
