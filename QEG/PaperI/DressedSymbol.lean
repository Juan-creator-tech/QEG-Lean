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

theorem eval_analyticAt (P : ℝ[X]) (z : ℝ) : AnalyticAt ℝ (fun x => P.eval x) z := by
  have := (analyticAt_id (𝕜 := ℝ) (z := z)).aeval_polynomial P
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this

/-- **The multiplicity of a zero of a polynomial symbol is its analytic order.** -/
theorem poly_order (P : ℝ[X]) (hP : P ≠ 0) (z : ℝ) :
    analyticOrderAt (fun x => P.eval x) z = (P.rootMultiplicity z : ℕ∞) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z
  have hQz : Q.eval z ≠ 0 := by
    intro h; apply hQ; exact dvd_iff_isRoot.mpr h
  rw [(eval_analyticAt P z).analyticOrderAt_eq_natCast]
  refine ⟨fun x => Q.eval x, eval_analyticAt Q z, hQz, Filter.Eventually.of_forall fun x => ?_⟩
  conv_lhs => rw [hPQ]
  simp [smul_eq_mul]

/-- **Proposition «The two canonical gradings», (ii), on analytic germs.** For a dressed symbol
`P·U` with `U` an analytic unit (analytic and nowhere zero), the multiplicity of every zero is that
of `P`; for a level-`n` candidate `∏_{j=1}^n (z − z_j) U(z)` the total multiplicity of its zeros is
`n`, so its spectral grade is `n`. -/
theorem dressed_grade (zs : Multiset ℝ) (U : ℝ → ℝ) (hUa : ∀ z, AnalyticAt ℝ U z)
    (hU : ∀ z, U z ≠ 0) :
    (∀ z, analyticOrderAt (fun x => (zs.map fun a => X - C a).prod.eval x * U x) z =
      ((zs.map fun a => X - C a).prod.rootMultiplicity z : ℕ∞)) ∧
    ∑ z ∈ zs.toFinset, (zs.map fun a => X - C a).prod.rootMultiplicity z = Multiset.card zs := by
  set P := (zs.map fun a => X - C a).prod
  have hP : P ≠ 0 := by
    simp only [P]
    exact (Polynomial.monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).ne_zero
  refine ⟨fun z => ?_, ?_⟩
  · have h := QEG.PaperI.spectral_grade_unit (eval_analyticAt P z) (hUa z) (hU z)
    rw [← poly_order P hP z]
    exact h
  · have hroots : P.roots = zs := Polynomial.roots_multiset_prod_X_sub_C zs
    calc ∑ z ∈ zs.toFinset, P.rootMultiplicity z = ∑ z ∈ zs.toFinset, zs.count z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Polynomial.count_roots, hroots]
      _ = Multiset.card zs := Multiset.toFinset_sum_count_eq zs

end QEG.PaperI.PoleContent
