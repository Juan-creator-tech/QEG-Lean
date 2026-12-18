module

public import Mathlib
public import QEG.PaperIV.Numerics
public import QEG.PaperIV.Isotropy

/-!
# Paper V: certified values and shared infrastructure

Applications to Paper V of the infrastructure of Paper IV (`QEG.PaperIV.Isotropy`,
`QEG.PaperIV.Numerics`).

* Planck spectrum on the QEG Maxwell state: `planck_nu_sigma` with `QEG.PaperIV.mode_count`,
  `QEG.PaperIV.hemisphere_flux`, `QEG.PaperIV.stefan_boltzmann` and
  `QEG.PaperIV.wien_constant`.
* Packing entropy `S_pack = log(1 + √5)`: `log_one_add_sqrt5`.
* SI representative of the causal cell (localized actions) and the cosmological
  vacuum-density and packing checks: `localized_actions`, `localized_actions_substrate`,
  `rho_vac_value`.
* Shear Hessian and cosmological curvature (deviation of `16πGc`): `b_lambda_value`.
* Exact Walsh diagonalization, quadratic character gap: `character_gap`, `walsh_shells`.
-/

@[expose] public section

open Real Finset Matrix

namespace QEG.PaperV

/-- The packing entropy `S_pack = log(1 + √5)` to ten decimals. -/
theorem log_one_add_sqrt5 :
    1.1743590056 < Real.log (1 + √5) ∧ Real.log (1 + √5) < 1.1743590057 := by
  have hs1 : (2.23606797749 : ℝ) < √5 := by
    rw [show (2.23606797749 : ℝ) = √(2.23606797749 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : √5 < (2.2360679775 : ℝ) := by
    rw [show (2.2360679775 : ℝ) = √(2.2360679775 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 + √5 := by positivity
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos]
    have e : exp 1.1743590056 = exp 0.5871795028 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hy : |(0.5871795028 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (QEG.PaperIV.exp_enclosure hy 14 (by norm_num)).2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5871795028)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e]
    have h2 := pow_le_pow_left₀ (exp_pos _).le h 2
    norm_num at h2 ⊢
    linarith
  · rw [Real.log_lt_iff_lt_exp hpos]
    have e : exp 1.1743590057 = exp 0.58717950285 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hy : |(0.58717950285 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (QEG.PaperIV.exp_enclosure hy 14 (by norm_num)).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.58717950285)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e]
    have h2 := pow_le_pow_left₀ (by norm_num) h 2
    norm_num at h2 ⊢
    linarith


/-- Quadratic character gap: if `λ ≥ 0` bounds the comparison form `A` from below and every
nonzero character weight is `≥ 1`, the fast Hessian `⊕_σ |σ| A` is bounded below by `λ`. -/
theorem character_gap {ι n : Type*} [Fintype ι] [Fintype n] (A : Matrix n n ℝ) (s : ι → ℝ)
    (hs : ∀ σ, 1 ≤ s σ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hA : ∀ v : n → ℝ, lam * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (x : ι → n → ℝ) :
    lam * ∑ σ, x σ ⬝ᵥ x σ ≤ ∑ σ, s σ * (x σ ⬝ᵥ (A *ᵥ x σ)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 := hA (x σ)
  have h0 : 0 ≤ x σ ⬝ᵥ (A *ᵥ x σ) := le_trans (mul_nonneg hlam (by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)) h1
  nlinarith [hs σ]

/-- Walsh shells of the cube: the nonzero characters of `{0,1}³` number seven, with shell
multiplicities `(3, 3, 1)` for `|σ| = 1, 2, 3`; the fast subspace of the ten-component carrier
has dimension `7 × 10 = 70`. -/
theorem walsh_shells :
    (Finset.univ.filter fun σ : Fin 3 → Bool => σ ≠ fun _ => false).card = 7 ∧
    (Finset.univ.filter fun σ : Fin 3 → Bool => (Finset.univ.filter fun i => σ i).card = 1).card = 3 ∧
    (Finset.univ.filter fun σ : Fin 3 → Bool => (Finset.univ.filter fun i => σ i).card = 2).card = 3 ∧
    (Finset.univ.filter fun σ : Fin 3 → Bool => (Finset.univ.filter fun i => σ i).card = 3).card = 1 ∧
    7 * 10 = 70 := by
  refine ⟨by decide, by decide, by decide, by decide, rfl⟩

/-- Planck spectrum per unit frequency: `u_ν = 2π u_ω` at `ω = 2πν` gives `8π h ν³/c³` with
`h = 2πħ`; the emitted flux `j = c u/4` gives `σ = π² k⁴/(60 ħ³ c²)`. -/
theorem planck_nu_sigma {ħ c k T ν : ℝ} (hħ : ħ ≠ 0) (hc : c ≠ 0) :
    2 * π * (ħ * (2 * π * ν) ^ 3 / (π ^ 2 * c ^ 3)) = 8 * π * (2 * π * ħ) * ν ^ 3 / c ^ 3 ∧
    c / 4 * (π ^ 2 * k ^ 4 / (15 * ħ ^ 3 * c ^ 3) * T ^ 4) = π ^ 2 * k ^ 4 / (60 * ħ ^ 3 * c ^ 2) * T ^ 4 := by
  have := pi_pos.ne'
  constructor <;> field_simp <;> ring

/-- Cosmological curvature coefficient: `b_Λ = 16πGc = 1.00576445…` (CODATA 2022 `G`), a
deviation `5.7·10⁻³` from the primitive value `1`. -/
theorem b_lambda_value :
    1.0057644524 < 16 * π * 6.67430e-11 * 299792458 ∧
    16 * π * 6.67430e-11 * 299792458 < 1.0057644525 ∧
    5.7e-3 < 16 * π * 6.67430e-11 * 299792458 - 1 ∧ 16 * π * 6.67430e-11 * 299792458 - 1 < 5.8e-3 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Direct vacuum-density coordinate `ρ = E_*/(2π L³)` with `E_* = 1/c` (in `L_ref = 1 m`). -/
theorem rho_vac_value :
    5.308837458e-10 < (1 / 299792458 : ℝ) / (2 * π) ∧ (1 / 299792458 : ℝ) / (2 * π) < 5.308837459e-10 := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith


section Window
variable {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036)
include h1 h2

/-- The localized action coordinates `ħ_loc = ħ_bulk/S_pack` and `ħ_ch = ħ_loc/(1 - 7α²)`, with
`ħ_bulk = 1/c⁴` in the representative `L_ref = 1 m`, and the packing value `S_pack(1 - 7α²)`
compared with the cosmological coordinate. -/
theorem localized_actions :
    let c : ℝ := 299792458
    let a := 1 / A
    (1.0541837216e-34 < 1 / c ^ 4 / Real.log (1 + √5) ∧
      1 / c ^ 4 / Real.log (1 + √5) < 1.0541837218e-34) ∧
    (1.0545768252e-34 < 1 / c ^ 4 / Real.log (1 + √5) / (1 - 7 * a ^ 2) ∧
      1 / c ^ 4 / Real.log (1 + √5) / (1 - 7 * a ^ 2) < 1.0545768254e-34) ∧
    (1.173921 < Real.log (1 + √5) * (1 - 7 * a ^ 2) ∧
      Real.log (1 + √5) * (1 - 7 * a ^ 2) < 1.173922) := by
  intro c a
  obtain ⟨l1, l2⟩ := log_one_add_sqrt5
  set S := Real.log (1 + √5)
  have hA : 0 < A := by linarith
  have ha1 : 1 / 137.036 ≤ a := by simp only [a]; rw [div_le_div_iff₀ (by norm_num) hA]; linarith
  have ha2 : a ≤ 1 / 137.035998 := by simp only [a]; rw [div_le_div_iff₀ hA (by norm_num)]; linarith
  have hq1 : 1 - 7 * (1 / 137.035998 : ℝ) ^ 2 ≤ 1 - 7 * a ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) ha2 2; linarith
  have hq2 : 1 - 7 * a ^ 2 ≤ 1 - 7 * (1 / 137.036 : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) ha1 2; linarith
  have hS : 0 < S := by linarith
  have hq : 0 < 1 - 7 * a ^ 2 := by nlinarith
  have hc : (1 / c ^ 4 : ℝ) = 1 / 299792458 ^ 4 := rfl
  rw [hc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hS]; nlinarith
  · rw [div_lt_iff₀ hS]; nlinarith
  · rw [lt_div_iff₀ hq, lt_div_iff₀ hS]; nlinarith [mul_le_mul l2.le hq2 hq.le (by norm_num)]
  · rw [div_lt_iff₀ hq, div_lt_iff₀ hS]; nlinarith [mul_le_mul l1.le hq1 (by norm_num) hS.le]
  · nlinarith [mul_le_mul l1.le hq1 (by norm_num) hS.le]
  · nlinarith [mul_le_mul l2.le hq2 hq.le (by norm_num)]

end Window

/-- The localized action coordinates at the substrate value of `α`. -/
theorem localized_actions_substrate :
    let c : ℝ := 299792458
    let a := 1 / QEG.PaperIV.alphaInvRet
    (1.0541837216e-34 < 1 / c ^ 4 / Real.log (1 + √5) ∧
      1 / c ^ 4 / Real.log (1 + √5) < 1.0541837218e-34) ∧
    (1.0545768252e-34 < 1 / c ^ 4 / Real.log (1 + √5) / (1 - 7 * a ^ 2) ∧
      1 / c ^ 4 / Real.log (1 + √5) / (1 - 7 * a ^ 2) < 1.0545768254e-34) ∧
    (1.173921 < Real.log (1 + √5) * (1 - 7 * a ^ 2) ∧
      Real.log (1 + √5) * (1 - 7 * a ^ 2) < 1.173922) :=
  localized_actions QEG.PaperIV.alphaInvRet_window.1 QEG.PaperIV.alphaInvRet_window.2

end QEG.PaperV
