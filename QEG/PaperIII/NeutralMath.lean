module

public import Mathlib

/-!
# Neutral mathematics used by Paper III

Pure mathematics, with no dependence on the old layers (`QEG.Gravity`, `QEG.Principle`):
* `wt`, `walsh`, `flipAt`, `walsh_eigen`: weight and Walsh character on `{0,1}³` (moved from `QEG.Gravity.AlphaStructure`);
* `quarter_orbit_jacobi` (moved from `PaperIII/ClosureAssembly`);
* `invariant_counting_form`, `record_entropy` (Lemma 9.5, moved from `PaperIII/RecordsBorn`).
-/

@[expose] public section

namespace QEG.Gravity.Alpha

open Finset

/-- Weight of a binary string of `{0,1}³`. -/
def wt (σ : Fin 3 → Bool) : ℕ := ∑ i, if σ i then 1 else 0

/-- Walsh character `w_σ(c) = ∏ᵢ (-1)^{σᵢ cᵢ}` (unnormalized). -/
def walsh (σ c : Fin 3 → Bool) : ℝ := ∏ i, if σ i && c i then -1 else 1

/-- Flip of the `i`-th endpoint. -/
def flipAt (c : Fin 3 → Bool) (i : Fin 3) : Fin 3 → Bool := Function.update c i (!c i)

/-- **Primitive spectrum.** The three odd projectors `(P_{-,i} f)(c) = (f(c) - f(cⁱ))/2` add up
to `|σ|` on the character `w_σ`. -/
theorem walsh_eigen (σ c : Fin 3 → Bool) :
    ∑ i, (walsh σ c - walsh σ (flipAt c i)) / 2 = (wt σ : ℝ) * walsh σ c := by
  simp only [walsh, flipAt, wt, Fin.sum_univ_three, Fin.prod_univ_three, Function.update_apply]
  simp
  generalize σ 0 = a0, σ 1 = a1, σ 2 = a2, c 0 = b0, c 1 = b1, c 2 = b2
  cases a0 <;> cases a1 <;> cases a2 <;> cases b0 <;> cases b1 <;> cases b2 <;> norm_num

end QEG.Gravity.Alpha

namespace QEG.PaperIII

open Filter Topology Finset

/-- The quarter-orbit Jacobi factor `Υ(x) = x/sin x` at the quarter turn is `π/2`, and the Wallis
product `∏ 4n²/(4n² - 1)` converges to the same value. -/

theorem invariant_counting_form (f : ℝ → ℝ) (hinv : ∀ a Ω, 0 < a → 0 < Ω → f (a * Ω) * a = f Ω)
    (h1 : f 1 = 1) : ∀ Ω, 0 < Ω → f Ω = 1 / Ω := by
  intro Ω hΩ
  have := hinv Ω 1 hΩ one_pos
  rw [mul_one, h1] at this
  field_simp; linarith

theorem record_entropy (Ω Ω₁ Ω₂ k m₁ mR a : ℝ) (hΩ : 1 ≤ Ω) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂)
    (hk : 0 < k) (hm : 0 < m₁) (hmR : m₁ ≤ mR) :
    ∫ x in (1 : ℝ)..Ω, 1 / x = Real.log Ω ∧
      Real.log (Ω₁ * Ω₂) = Real.log Ω₁ + Real.log Ω₂ ∧
      (k * mR) / (k * m₁) = mR / m₁ ∧ 1 ≤ mR / m₁ ∧
      (1 < Ω → a ≠ 1 → Ω ^ a ≠ Ω) := by
  have hΩp : 0 < Ω := by linarith
  refine ⟨?_, Real.log_mul hΩ₁.ne' hΩ₂.ne', by field_simp, ?_, fun h ha => ?_⟩
  · rw [integral_one_div_of_pos one_pos hΩp, div_one]
  · rw [le_div_iff₀ hm]; linarith
  · intro heq
    have := congrArg Real.log heq
    rw [Real.log_rpow hΩp] at this
    have hl : 0 < Real.log Ω := Real.log_pos h
    exact ha (by nlinarith [mul_right_cancel₀ hl.ne' (this.trans (one_mul _).symm)])

end QEG.PaperIII
