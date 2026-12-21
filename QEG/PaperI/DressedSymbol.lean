module

public import QEG.PaperI.PoleContent

/-!
# Paper I, Theorem «Minimal spectral closure» and Proposition «Two canonical gradings», dressed
symbols

An analytic symbol `Φ = P·U` with `P` polynomial and `U` an invertible (nowhere-vanishing) dressing
has the zeros of `P`, with the same multiplicities: the pole content of `Φ` is that of `P`, so the
grading of `Φ` is that of `P` (`dressed_zeros`). If `P` is primitive unmarked, `P = a(z − z₁)` and
`Φ = a(z − z₁)U` (`dressed_minimal_closure`): the case `Φ = z₁F` with `F` analytic and invertible.
-/

@[expose] public section

namespace QEG.PaperI.PoleContent

open Polynomial

/-- **A nowhere-vanishing dressing does not move the zeros.** -/
theorem dressed_zeros (P : ℝ[X]) (U : ℝ → ℝ) (hU : ∀ z, U z ≠ 0) (z : ℝ) :
    P.eval z * U z = 0 ↔ P.IsRoot z := by
  rw [mul_eq_zero, IsRoot.def]
  exact ⟨fun h => h.resolve_right (hU z), Or.inl⟩

/-- **Minimal spectral closure for a dressed symbol.** -/
theorem dressed_minimal_closure (hODE : Cited.ConstantCoefficientDimension) {P : Sym}
    (hP : (genGrading hODE).PrimitiveUnmarked P) (U : ℝ → ℝ) (hU : ∀ z, U z ≠ 0) :
    ∃ a z₁ : ℝ, a ≠ 0 ∧ (∀ z, P.1.eval z * U z = a * (z - z₁) * U z) ∧
      ∀ z, P.1.eval z * U z = 0 ↔ z = z₁ := by
  obtain ⟨-, a, z₁, ha, hPe⟩ := minimal_spectral_closure_general hODE hP
  refine ⟨a, z₁, ha, fun z => by rw [hPe]; simp, fun z => ?_⟩
  rw [dressed_zeros P.1 U hU z, IsRoot.def, hPe]
  simp [ha, sub_eq_zero]

end QEG.PaperI.PoleContent
