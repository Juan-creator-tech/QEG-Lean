module

public import Mathlib

/-!
# Paper I, Corollary «Exact orbit–character matching»

* `full_turn_two_modes`, `full_turn_one_mode`: on the spectrum `ħ(n₁ + n₂ + 1)` of the frequency
  action of the two-helicity block (Weyl quantization of `H_A/ω_A`, the oscillator spectrum), the
  full turn `exp(−2πi Ĥ/(ħω))` is the identity; on one helicity plane (spectrum `ħ(n + ½)`) it is
  `−1`.
* `descends_iff`: `χ_ħ(A) = exp(iA/ħ)` is single-valued on the action circle `𝔸/(2π J ℤ)` iff
  `J/ħ ∈ ℤ`.
* `faithful_iff`: on that circle `χ_ħ` is faithful iff `J = ħ` (for `J, ħ > 0`), which is the
  least eigenvalue `ħ(0 + 0 + 1)` of the frequency action.
-/

@[expose] public section

namespace QEG.PaperI.Matching

open Complex Real

theorem full_turn_two_modes (n₁ n₂ : ℕ) :
    exp (-(2 * π * I) * ((n₁ + n₂ + 1 : ℕ) : ℂ)) = 1 := by
  rw [show -(2 * π * I) * ((n₁ + n₂ + 1 : ℕ) : ℂ) = ((-(n₁ + n₂ + 1 : ℕ) : ℤ) : ℂ) * (2 * π * I) by
    push_cast; ring]
  exact exp_int_mul_two_pi_mul_I _

theorem full_turn_one_mode (n : ℕ) : exp (-(2 * π * I) * ((n : ℂ) + 1 / 2)) = -1 := by
  rw [show -(2 * π * I) * ((n : ℂ) + 1 / 2) = ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) + π * I by
    push_cast; ring, Complex.exp_add, exp_int_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]

/-- **Single-valuedness on the action circle.** -/
theorem descends_iff (ħ J : ℝ) (hħ : ħ ≠ 0) :
    (∀ A : ℝ, exp (I * ((A + 2 * Real.pi * J) / ħ : ℝ)) = exp (I * (A / ħ : ℝ))) ↔
      ∃ n : ℤ, J / ħ = n := by
  constructor
  · intro h
    have h0 := h 0
    rw [zero_add, zero_div, ofReal_zero, mul_zero, Complex.exp_zero] at h0
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h0
    refine ⟨n, ?_⟩
    have : ((2 * Real.pi * J / ħ : ℝ) : ℂ) = (n : ℂ) * 2 * π := by
      have h2 := congrArg (fun z => z / I) hn
      rw [mul_div_cancel_left₀ _ I_ne_zero] at h2
      rw [h2]; field_simp
    have h3 : 2 * Real.pi * J / ħ = n * 2 * Real.pi := by exact_mod_cast this
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at h3 ⊢
    nlinarith [Real.pi_pos]
  · rintro ⟨n, hn⟩ A
    have hJ : J = n * ħ := by field_simp at hn; linarith
    rw [hJ, show ((A + 2 * Real.pi * (n * ħ)) / ħ : ℝ) = A / ħ + n * (2 * Real.pi) by
      field_simp, ofReal_add, mul_add, Complex.exp_add]
    rw [show I * ((n * (2 * Real.pi) : ℝ) : ℂ) = (n : ℂ) * (2 * π * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I, mul_one]

/-- **Faithfulness on the action circle selects `J = ħ`.** The kernel of `A ↦ exp(iA/ħ)` is
`2πħℤ`; it is the period lattice `2πJℤ` of the circle exactly when `J = ħ` (`J, ħ > 0`). -/
theorem faithful_iff (ħ J : ℝ) (hħ : 0 < ħ) (hJ : 0 < J) :
    (∀ A : ℝ, exp (I * (A / ħ : ℝ)) = 1 ↔ ∃ n : ℤ, A = n * (2 * Real.pi * J)) ↔ J = ħ := by
  have hker : ∀ A : ℝ, exp (I * (A / ħ : ℝ)) = 1 ↔ ∃ n : ℤ, A = n * (2 * Real.pi * ħ) := by
    intro A
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h2 : ((A / ħ : ℝ) : ℂ) = (n : ℂ) * 2 * π := by
        have := congrArg (fun z => z / I) hn
        rw [mul_div_cancel_left₀ _ I_ne_zero] at this
        rw [this]; field_simp
      have h3 : A / ħ = n * 2 * Real.pi := by exact_mod_cast h2
      field_simp at h3; linarith
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      push_cast; field_simp
  constructor
  · intro h
    -- `2πħ` is in the kernel, hence a multiple of `2πJ`; and `2πJ` is in the kernel
    obtain ⟨n, hn⟩ := (h (2 * Real.pi * ħ)).mp ((hker _).mpr ⟨1, by ring⟩)
    obtain ⟨k, hk⟩ := (hker (2 * Real.pi * J)).mp ((h _).mpr ⟨1, by ring⟩)
    have hπ : 0 < 2 * Real.pi := by positivity
    have e1 : ħ = n * J := by
      have := hn; field_simp at this; nlinarith [hπ]
    have e2 : J = k * ħ := by
      have := hk; field_simp at this; nlinarith [hπ]
    have hnk : (n : ℝ) * k = 1 := by
      have h' := e1
      rw [e2] at h'
      have : ((n : ℝ) * k - 1) * ħ = 0 := by linear_combination -h'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hħ.ne')
    have hn1 : n = 1 ∨ n = -1 := by
      have : n * k = 1 := by exact_mod_cast hnk
      exact Int.eq_one_or_neg_one_of_mul_eq_one this
    rcases hn1 with rfl | rfl
    · simpa using e1.symm
    · have : ħ = -J := by simpa using e1
      linarith
  · rintro rfl A; exact hker A

end QEG.PaperI.Matching
