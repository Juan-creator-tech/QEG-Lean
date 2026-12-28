module

public import Mathlib

/-!
# The colour coupling read by the continuum field (Paper IV, Cor 11.9 and the two propositions after it)

Mathlib-only.
* `step_time`: a heat kernel of per-axis variance `2t` has variance `ℓ²` exactly at `t₀ = ℓ²/2`.
* `axis_fraction`, `diagonal_fraction`: from the isotropic fourth moment of a traceless shear,
  `𝔼[S'ᵢⱼS'ₖₗ] = (‖S‖²/10)(δᵢₖδⱼₗ + δᵢₗδⱼₖ − ⅔δᵢⱼδₖₗ)` (Schur, cited), one frame axis carries
  `2/15` and the three diagonal shears `2/5`.
* `module_reading`: for a unit colour state `ψ`, `𝔼[(ψ†S'ψ)²] = (1 + 3|ψᵀψ|²)/30 · ‖S‖²`.
* `c1_formula`: `½·⅖ − n_f·½·(2/15) = (3 − n_f)/15`.
* `return_series`: the resolvent `1 + c₁a Σ (a/π)ⁿ = 1 + c₁a/(1 − a/π)` for `|a/π| < 1`.
* `coupling_five`, `coupling_colour`: `α_* R₅(a₀) ∈ (0.158062, 0.158063)` and `α_* R₀(a₀) ∈ (0.160793, 0.160795)`
  with `α_* = 1/(2π)`, `a₀ = 1/(2π²)`.
-/

@[expose] public section

namespace QEG.PaperIV.ColourN

open Real

/-- **Resolution step**: the per-axis variance `2t` of the heat kernel equals the cell variance
`ℓ²` exactly at `t₀ = ℓ²/2`. -/
theorem step_time (ℓ t : ℝ) : 2 * t = ℓ ^ 2 ↔ t = ℓ ^ 2 / 2 := by
  constructor <;> intro h <;> linarith

/-- The isotropic fourth-moment tensor of a traceless shear, in units of `‖S‖²`. -/
noncomputable def mom (i j k l : Fin 3) : ℝ :=
  (1 / 10) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
    (if i = l then 1 else 0) * (if j = k then 1 else 0) -
    2 / 3 * (if i = j then 1 else 0) * (if k = l then 1 else 0))

/-- **One frame axis carries `2/15`**: `𝔼[S'ᵢᵢ²] = 2/15 ‖S‖²`. -/
theorem axis_fraction (i : Fin 3) : mom i i i i = 2 / 15 := by
  simp [mom]; norm_num

/-- **The three diagonal shears carry `2/5`**. -/
theorem diagonal_fraction : ∑ i : Fin 3, mom i i i i = 2 / 5 := by
  simp [Fin.sum_univ_three, axis_fraction]; norm_num

/-- **Reading of a unit colour state**: with the fourth moment `mom`,
`Σ ψ̄ᵢψⱼψ̄ₖψₗ 𝔼[S'ᵢⱼS'ₖₗ] = (1 + 3|ψᵀψ|²)/30` for `|ψ|² = 1`. -/
theorem module_reading (ψ : Fin 3 → ℂ) (hψ : ∑ i, Complex.normSq (ψ i) = 1) :
    (∑ i, ∑ j, ∑ k, ∑ l, (starRingEnd ℂ (ψ i)) * ψ j * (starRingEnd ℂ (ψ k)) * ψ l * (mom i j k l : ℂ))
      = ((1 + 3 * Complex.normSq (∑ i, ψ i ^ 2)) / 30 : ℝ) := by
  have key : ∀ i j k l : Fin 3, (mom i j k l : ℂ) =
      (1 / 10 : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) +
        (if i = l then 1 else 0) * (if j = k then 1 else 0) -
        2 / 3 * (if i = j then 1 else 0) * (if k = l then 1 else 0)) := by
    intro i j k l; simp only [mom]; push_cast; split_ifs <;> simp
  simp only [key]
  have h1 : (∑ i, (starRingEnd ℂ (ψ i)) * ψ i) = 1 := by
    have : ∀ i, (starRingEnd ℂ (ψ i)) * ψ i = (Complex.normSq (ψ i) : ℂ) := by
      intro i; rw [mul_comm, Complex.mul_conj]
    simp only [this]; exact_mod_cast hψ
  have h2 : Complex.normSq (∑ i, ψ i ^ 2) =
      (∑ i, (starRingEnd ℂ (ψ i)) ^ 2) * (∑ i, ψ i ^ 2) := by
    rw [Complex.normSq_eq_conj_mul_self]; simp [map_sum, map_pow]
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, h2]
  simp only [Fin.sum_univ_three] at h1 ⊢
  simp only [Fin.isValue, mul_ite, mul_one, mul_zero]
  simp
  linear_combination ((1:ℂ)/30) * (starRingEnd ℂ (ψ 0) * ψ 0 + starRingEnd ℂ (ψ 1) * ψ 1 +
    starRingEnd ℂ (ψ 2) * ψ 2 + 1) * h1

/-- **The stored fraction** `c₁(n_f) = ½·⅖ − n_f·½·(2/15) = (3 − n_f)/15`. -/
theorem c1_formula (nf : ℝ) : 1 / 2 * (2 / 5) - nf * (1 / 2 * (2 / 15)) = (3 - nf) / 15 := by ring

/-- **The return series** `1 + c₁a Σ (a/π)ⁿ = 1 + c₁a/(1 − a/π)` for `0 ≤ a < π`. -/
theorem return_series {a c : ℝ} (h0 : 0 ≤ a) (h1 : a < π) :
    HasSum (fun n : ℕ => c * a * (a / π) ^ n) (c * a / (1 - a / π)) := by
  have hr : ‖a / π‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 pi_pos.le), div_lt_one pi_pos]; exact h1
  have := (hasSum_geometric_of_norm_lt_one hr).mul_left (c * a)
  simpa [div_eq_mul_inv] using this

/-- `α_* R(a₀) = 1/(2π) + c/(2(2π³ − 1))` with `α_* = 1/(2π)`, `a₀ = 1/(2π²)`. -/
theorem split (c : ℝ) : 1/(2*π) * (1 + c * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) =
    1/(2*π) + c / (2 * (2 * π ^ 3 - 1)) := by
  have hp : 0 < π := pi_pos
  have h3 : 27 < π ^ 3 := by
    have := pow_lt_pow_left₀ pi_gt_three (by norm_num) (show (3:ℕ) ≠ 0 by norm_num)
    norm_num at this; linarith
  have : 2 * π ^ 3 - 1 ≠ 0 := by linarith
  have h1 : 1 - (1/(2*π^2))/π = (2 * π ^ 3 - 1) / (2 * π ^ 3) := by field_simp
  rw [h1]; field_simp

/-- Window lemma for `α_* R_{n_f}(a₀)` from the six-decimal bounds of `π`. -/
theorem win (c lo hi : ℝ)
    (h : ∀ x y : ℝ, 1 / (2 * 3.141593) < x → x < 1 / (2 * 3.141592) →
      1 / (2 * (2 * 3.141593 ^ 3 - 1)) < y → y < 1 / (2 * (2 * 3.141592 ^ 3 - 1)) →
      lo < x + c * y ∧ x + c * y < hi) :
    lo < 1/(2*π) * (1 + c * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) ∧
    1/(2*π) * (1 + c * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) < hi := by
  rw [split]
  have h1 := pi_gt_d6; have h2 := pi_lt_d6
  have c1 := pow_lt_pow_left₀ h1 (by norm_num) (show (3:ℕ) ≠ 0 by norm_num)
  have c2 := pow_lt_pow_left₀ h2 (by positivity) (show (3:ℕ) ≠ 0 by norm_num)
  have e : c / (2 * (2 * π ^ 3 - 1)) = c * (1 / (2 * (2 * π ^ 3 - 1))) := by ring
  rw [e]
  apply h
  · exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · apply one_div_lt_one_div_of_lt (by nlinarith) (by linarith)
  · apply one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- **Five active modules**: `α_s(μ_*) ∈ (0.158062, 0.158063)` (`c₁(5) = −2/15`). -/
theorem coupling_five : 0.158062 < 1/(2*π) * (1 + (-2/15) * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) ∧
    1/(2*π) * (1 + (-2/15) * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) < 0.158063 :=
  win _ _ _ (fun x y a b c d => by norm_num at a b c d ⊢; constructor <;> linarith)
/-- **Colour alone**: `α_s(μ_*) ∈ (0.160793, 0.160795)` (`c₁(0) = 1/5`). -/
theorem coupling_colour : 0.160793 < 1/(2*π) * (1 + (1/5) * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) ∧
    1/(2*π) * (1 + (1/5) * (1/(2*π^2)) / (1 - (1/(2*π^2))/π)) < 0.160795 :=
  win _ _ _ (fun x y a b c d => by norm_num at a b c d ⊢; constructor <;> linarith)

end QEG.PaperIV.ColourN
