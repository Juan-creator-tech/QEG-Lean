module

public import Mathlib

/-!
# Quantum gravity, tanda 10: the shell factors of the block step (Paper V chain)

The second-order quartic flow of the fixed-connectivity carrier is governed by the
two-propagator shell factors
`𝒥_ab(μ_a, μ_b) = (1/32) Σ_{σ ≠ 0} 1 / (ω_a ω_b (ω_a + ω_b))`, `ω_{a,σ} = √(|σ| + μ_a)`,
(the block-level bubble `(1/256)Σ` = squared Haar overlap `1/64` times the two-propagator `1/4`, times the
engineering factor `8` of a quartic coordinate: `ξ' = ξ̄/√2`, `H' = 2H_eff`; audit finding of 31/12/2026)
where `σ` runs over the nonzero characters of the cube group `(ℤ/2)³` and `|σ|` is the number
of nontrivial factors (the eigenvalue of the cube Laplacian on `σ`). This file derives:

* `shell_le_majorant`: `𝒥_ab ≤ 𝔍₁ = 7/64` for nonnegative masses;
* `shell_trace_decay`: `𝒥_ab ≤ 7 / (64 (1+μ)^{3/2})` when both masses are at least `μ`;
* `shell_massless`: the massless value
  `𝒥(0,0) = (3/2 + 3/(4√2) + 1/(6√3)) / 32`;
* `engineering_factor`: the engineering factor `2^{4-2r}` of a local monomial with `r ≥ 3`
  fields-and-derivatives is at most `1/4`, the asymptotic transverse contraction factor.
-/

@[expose] public section

namespace QEG.N.Gravity.Shell

open Finset Real

/-- The weight `|σ|` of a cube character: the number of nontrivial factors. -/
def wt (σ : Fin 3 → Bool) : ℕ := (univ.filter fun i => σ i = true).card

/-- The harmonic frequency of a fast mode of character `σ` and mass `μ`. -/
noncomputable def freq (μ : ℝ) (σ : Fin 3 → Bool) : ℝ := Real.sqrt (wt σ + μ)

/-- One term of the shell sum. -/
noncomputable def term (μa μb : ℝ) (σ : Fin 3 → Bool) : ℝ :=
  1 / (freq μa σ * freq μb σ * (freq μa σ + freq μb σ))

/-- The two-propagator shell factor. -/
noncomputable def shell (μa μb : ℝ) : ℝ :=
  (1 / ((32 : ℕ) : ℝ)) * ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false), term μa μb σ

theorem wt_pos {σ : Fin 3 → Bool} (h : σ ≠ fun _ => false) : 1 ≤ wt σ := by
  unfold wt
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro hall; apply h; funext i
  simpa using hall (mem_univ i)

theorem card_nonzero :
    (univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false)).card = 7 := by decide

/-- A frequency of a nonzero character with mass at least `μ ≥ 0` is at least `√(1+μ)`. -/
theorem freq_ge {μ m : ℝ} (_hμ : 0 ≤ μ) (hm : μ ≤ m) {σ : Fin 3 → Bool}
    (h : σ ≠ fun _ => false) : Real.sqrt (1 + μ) ≤ freq m σ := by
  unfold freq
  apply Real.sqrt_le_sqrt
  have : (1 : ℝ) ≤ wt σ := by exact_mod_cast wt_pos h
  linarith

/-- Each term with both masses at least `μ ≥ 0` is at most `1 / (2 (1+μ)^{3/2})`. -/
theorem term_le {μ μa μb : ℝ} (hμ : 0 ≤ μ) (ha : μ ≤ μa) (hb : μ ≤ μb)
    {σ : Fin 3 → Bool} (h : σ ≠ fun _ => false) :
    term μa μb σ ≤ 1 / (2 * Real.sqrt (1 + μ) ^ 3) := by
  have s0 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 (by linarith)
  have fa := freq_ge hμ ha h
  have fb := freq_ge hμ hb h
  unfold term
  apply one_div_le_one_div_of_le (by have := s0; positivity)
  have h1 : Real.sqrt (1 + μ) * Real.sqrt (1 + μ) ≤ freq μa σ * freq μb σ :=
    mul_le_mul fa fb s0.le (s0.le.trans fa)
  have h2 : 2 * Real.sqrt (1 + μ) ≤ freq μa σ + freq μb σ := by linarith
  calc 2 * Real.sqrt (1 + μ) ^ 3
      = (Real.sqrt (1 + μ) * Real.sqrt (1 + μ)) * (2 * Real.sqrt (1 + μ)) := by ring
    _ ≤ (freq μa σ * freq μb σ) * (freq μa σ + freq μb σ) :=
        mul_le_mul h1 h2 (by positivity) (by nlinarith [s0.le.trans fa, s0.le.trans fb])

/-- **Decay of the shell factor with the mass.** -/
theorem shell_trace_decay {μ μa μb : ℝ} (hμ : 0 ≤ μ) (ha : μ ≤ μa) (hb : μ ≤ μb) :
    shell μa μb ≤ 7 / (64 * Real.sqrt (1 + μ) ^ 3) := by
  unfold shell
  push_cast
  have hs : ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false), term μa μb σ
      ≤ ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false),
          1 / (2 * Real.sqrt (1 + μ) ^ 3) :=
    sum_le_sum fun σ hσ => term_le hμ ha hb (mem_filter.1 hσ).2
  rw [sum_const, card_nonzero, nsmul_eq_mul] at hs
  have s0 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 (by linarith)
  calc 1 / 32 * _ ≤ 1 / 32 * ((7 : ℕ) * (1 / (2 * Real.sqrt (1 + μ) ^ 3))) := by
        gcongr
    _ = 7 / (64 * Real.sqrt (1 + μ) ^ 3) := by field_simp; ring

/-- **The massless majorant** `𝒥_ab ≤ 7/64`. -/
theorem shell_le_majorant {μa μb : ℝ} (ha : 0 ≤ μa) (hb : 0 ≤ μb) :
    shell μa μb ≤ 7 / 64 := by
  have := shell_trace_decay (le_refl 0) ha hb
  simpa using this

/-- Number of characters of each weight. -/
theorem weights :
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 1)).card = 3 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 2)).card = 3 ∧
    (univ.filter (fun σ : Fin 3 → Bool => wt σ = 3)).card = 1 := by decide

/-- **The massless shell factor.** -/
theorem shell_massless :
    shell 0 0 = (3 / 2 + 3 / (2 * Real.sqrt 2 ^ 3) + 1 / (2 * Real.sqrt 3 ^ 3)) / 32 := by
  have hterm : ∀ σ : Fin 3 → Bool, term 0 0 σ = 1 / (2 * Real.sqrt (wt σ) ^ 3) := by
    intro σ; unfold term freq; simp only [add_zero]; ring
  have layer : ∀ k : ℕ, ∑ σ ∈ univ.filter (fun σ : Fin 3 → Bool => wt σ = k),
      1 / (2 * Real.sqrt (wt σ) ^ 3)
      = (univ.filter (fun σ : Fin 3 → Bool => wt σ = k)).card * (1 / (2 * Real.sqrt k ^ 3)) := by
    intro k
    rw [sum_congr rfl (g := fun _ => 1 / (2 * Real.sqrt k ^ 3)) (fun σ hσ => by
      rw [(mem_filter.1 hσ).2]), sum_const, nsmul_eq_mul]
  unfold shell
  push_cast
  simp_rw [hterm]
  rw [show (univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false)) =
      (univ.filter (fun σ : Fin 3 → Bool => wt σ = 1)) ∪
      (univ.filter (fun σ : Fin 3 → Bool => wt σ = 2)) ∪
      (univ.filter (fun σ : Fin 3 → Bool => wt σ = 3)) by decide]
  rw [sum_union (by decide), sum_union (by decide), layer 1, layer 2, layer 3,
    weights.1, weights.2.1, weights.2.2]
  push_cast
  rw [Real.sqrt_one]
  ring

/-- **The engineering factor of an irrelevant monomial.** -/
theorem engineering_factor (r : ℕ) (hr : 3 ≤ r) : (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * r) ≤ 1 / 4 := by
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ (6 : ℕ) ≤ 2 ^ (2 * r) := pow_le_pow_right₀ (by norm_num) (by omega)
  norm_num at this ⊢
  linarith

/-- **The quartic ratio of the source branch.** The source quartics are
`u₀ = (9γ₄, 6γ₄, γ₄)`; their largest-to-smallest ratio is `R₀ = 9`. -/
theorem source_ratio (γ : ℝ) (hγ : 0 < γ) :
    max (9 * γ) (max (6 * γ) γ) / min (9 * γ) (min (6 * γ) γ) = 9 ∧
    max (9 * γ) (max (6 * γ) γ) = 9 * γ := by
  have h1 : max (6 * γ) γ = 6 * γ := max_eq_left (by linarith)
  have h2 : max (9 * γ) (6 * γ) = 9 * γ := max_eq_left (by linarith)
  have h3 : min (6 * γ) γ = γ := min_eq_right (by linarith)
  have h4 : min (9 * γ) γ = γ := min_eq_right (by linarith)
  rw [h1, h2, h3, h4]
  exact ⟨by field_simp, rfl⟩

end QEG.N.Gravity.Shell
