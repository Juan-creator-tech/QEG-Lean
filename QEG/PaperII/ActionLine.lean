module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 4: the action line, the central element and metrological covariance

* `descent_iff`: the central character `A ↦ exp(i A/ħ)` descends to the action circle of a
  closed orbit of action `J` exactly when `J/ħ` is an integer.
* `faithful_iff`: on the circle `ℝ/(2πJ ℤ)` with `J = n ħ`, `n ≥ 1`, the character is
  faithful exactly when `n = 1`, i.e. `J = ħ`.
* `least_orbit`: the least element of the frequency spectrum `ħ (k + 1)` is `ħ`.
* `char_faithful_iff`: a character `x ↦ exp(2π i n x / A)` of `ℝ/Aℤ` is faithful exactly
  when `n = ±1` (the primitive faithful character of a derived circle).
* `reparam_ratio`: the admissible reparametrizations rescale each action-valued quantity
  and the central element by the same factor, so every degree-zero ratio is invariant.
-/

namespace QEG.PaperII

open Complex Real

/-- **Descent of the central character.** -/
theorem descent_iff (J ħ : ℝ) (hħ : ħ ≠ 0) :
    Complex.exp (2 * π * I * ((J / ħ : ℝ) : ℂ)) = 1 ↔ ∃ n : ℤ, J = n * ħ := by
  rw [Complex.exp_eq_one_iff]
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((J / ħ : ℝ) : ℂ) = (n : ℂ) := by
      have := hn
      rw [mul_comm (n : ℂ)] at this
      exact mul_left_cancel₀ hπ this
    have h2 : J / ħ = (n : ℝ) := by exact_mod_cast h1
    field_simp at h2; linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [show ((n : ℝ) * ħ / ħ) = (n : ℝ) by field_simp]
    push_cast; ring

/-- **The fundamental orbit.** On the circle `ℝ/(2π J ℤ)` with `J = n ħ` (`n ≥ 1`), the
central character `A ↦ exp(iA/ħ)` has trivial kernel exactly when `n = 1`. -/
theorem faithful_iff (ħ : ℝ) (hħ : 0 < ħ) (n : ℕ) (hn : 1 ≤ n) :
    (∀ A : ℝ, Complex.exp (I * ((A / ħ : ℝ) : ℂ)) = 1 →
        ∃ m : ℤ, A = m * (2 * π * (n * ħ))) ↔ n = 1 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (2 * π * ħ) (by
      rw [show ((2 * π * ħ / ħ : ℝ) : ℂ) = 2 * π by push_cast; field_simp]
      rw [show I * (2 * π : ℂ) = 2 * π * I by ring]; exact Complex.exp_two_pi_mul_I)
    have hpos : 0 < 2 * π * ħ := by positivity
    have h1 : (1 : ℝ) = m * n := by
      have : 2 * π * ħ * 1 = 2 * π * ħ * (m * n) := by
        rw [mul_one]; nth_rewrite 1 [hm]; ring
      exact mul_left_cancel₀ hpos.ne' this
    have hmn : (m : ℤ) * n = 1 := by exact_mod_cast h1.symm
    have : (n : ℤ) ∣ 1 := ⟨m, by rw [← hmn]; ring⟩
    have h2 := Int.eq_one_of_dvd_one (by positivity) this
    exact_mod_cast h2
  · rintro rfl A hA
    rw [Complex.exp_eq_one_iff] at hA
    obtain ⟨k, hk⟩ := hA
    refine ⟨k, ?_⟩
    have hc : ((A / ħ : ℝ) : ℂ) = ((k * (2 * π) : ℝ) : ℂ) := by
      have : I * ((A / ħ : ℝ) : ℂ) = I * ((k * (2 * π) : ℝ) : ℂ) := by
        rw [hk]; push_cast; ring
      exact mul_left_cancel₀ Complex.I_ne_zero this
    have hr : A / ħ = k * (2 * π) := by exact_mod_cast hc
    field_simp at hr; push_cast; linarith

/-- **The least orbit action.** The frequency action has spectrum `ħ (k + 1)`; its least
element is `ħ`. -/
theorem least_orbit (ħ : ℝ) (hħ : 0 < ħ) :
    IsLeast {J : ℝ | ∃ k : ℕ, J = ħ * (k + 1)} ħ := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro J ⟨k, rfl⟩
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- **Primitive faithful character of a derived circle.** The character
`x ↦ exp(2π i n x / A)` of the circle `ℝ/Aℤ` (its kernel in `ℝ` contains `Aℤ`) is
faithful, i.e. its kernel in `ℝ` is exactly `Aℤ`, if and only if `n = ±1`. -/
theorem char_faithful_iff (A : ℝ) (hA : 0 < A) (n : ℤ) :
    (∀ x : ℝ, Complex.exp (2 * π * I * ((n * x / A : ℝ) : ℂ)) = 1 → ∃ m : ℤ, x = m * A) ↔
      n = 1 ∨ n = -1 := by
  constructor
  · intro h
    by_cases hn0 : n = 0
    · exfalso
      obtain ⟨m, hm⟩ := h (A / 2) (by simp [hn0])
      have h2 : (1 : ℝ) = 2 * m := by
        have := hm; field_simp at this; linarith
      have : (1 : ℤ) = 2 * m := by exact_mod_cast h2
      omega
    · obtain ⟨m, hm⟩ := h (A / n) (by
        rw [show ((n * (A / n) / A : ℝ) : ℂ) = 1 by
          push_cast; field_simp]
        simpa using Complex.exp_two_pi_mul_I)
      have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
      have h1 : (1 : ℝ) = m * n := by
        have : A / n = m * A := hm
        field_simp at this; nlinarith [this]
      have : m * n = 1 := by exact_mod_cast h1.symm
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' this with ⟨_, h⟩ | ⟨_, h⟩
      · left; exact h
      · right; exact h
  · intro hn x hx
    rw [Complex.exp_eq_one_iff] at hx
    obtain ⟨k, hk⟩ := hx
    have hc : ((n * x / A : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      apply mul_left_cancel₀ hπ; rw [hk]; push_cast; ring
    have hr : n * x / A = k := by exact_mod_cast hc
    rcases hn with rfl | rfl
    · refine ⟨k, ?_⟩; field_simp at hr; push_cast at hr; linarith
    · refine ⟨-k, ?_⟩; field_simp at hr; push_cast at hr ⊢; linarith

/-- **Metrological covariance.** Under an admissible reparametrization a field and its
dual source rescale by inverse factors and every action-valued quantity rescales as the
central element, so their pairing measured in the central element is invariant. -/
theorem reparam_ratio (a σ ħ J A : ℝ) (ha : a ≠ 0) (hσ : σ ≠ 0) (hħ : ħ ≠ 0) :
    (σ * a⁻¹ * J) * (a * A) / (σ * ħ) = J * A / ħ := by
  field_simp

/-- A passive change `L' = λ L` of the reference coordinate rescales every quantity of
degree two (the central element, orbit actions, the history action) by `λ²`; their
ratios are invariant. -/
theorem action_chart_covariance (l ħ S : ℝ) (hl : l ≠ 0) (hħ : ħ ≠ 0) :
    (l ^ 2 * S) / (l ^ 2 * ħ) = S / ħ := by
  field_simp

end QEG.PaperII
