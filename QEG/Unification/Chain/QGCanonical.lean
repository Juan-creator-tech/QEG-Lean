module

public import QEG.Unification.Chain.GradeTwo
public import QEG.Unification.Chain.Selection
public import QEG.Gravity.IterationPaper

/-!
# Quantum gravity from one carrier: the canonical trajectory starts at zero

**Starting points**: `grade_two` (`GradeTwo`: from the postulate, the response of the carrier is linear in the jets of grade
two and quadratic in those of grade one; no other monomial survives), `canonical_trajectory` (`Gravity/IterationPaper`).

The irrelevant couplings of a step are read from the response by a linear coordinate map that vanishes on the
Einstein–Hilbert and Maxwell operators, the forms linear in the grade-two jets plus quadratic in the grade-one jets
(definition of the irrelevant coordinates, Eq. `rdef`).

* `irrelevant_initial_zero`: the irrelevant couplings of the primitive response vanish, `r⋆₀ = 0`.
* `canonical_from_carrier` (Theorem «Canonical trajectory»): the trajectory with these initial couplings obeys
  `‖r⋆ₙ‖ ≤ (4/3) sup γ⋆` and every presentation `‖rₙ − r⋆ₙ‖ ≤ 4⁻ⁿ‖r₀‖ + (4/3) sup(γ + γ⋆)`; `r⋆₀ = 0` is derived.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.FPGeneral

variable {N : ℕ}

/-- the operators with no more derivatives than the Einstein–Hilbert and Maxwell actions -/
def GradeTwoForm (ψ : Jets N → ℝ) : Prop :=
  ∃ (L : Jets N →L[ℝ] ℝ) (Q : Jets N →L[ℝ] Jets N →L[ℝ] ℝ), ∀ j, ψ j = L (P2 j) + 1 / 2 * Q (P1 j) (P1 j)

/-- **The irrelevant couplings of the primitive response vanish** (`r⋆₀ = 0`): a response of refinement character `t²`,
twice differentiable at the vacuum, is a grade-two form (`grade_two`), on which the irrelevant coordinates vanish. -/
theorem irrelevant_initial_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (c : (Jets N → ℝ) →ₗ[ℝ] V)
    (hc : ∀ ψ, GradeTwoForm ψ → c ψ = 0) {φ : Jets N → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (h : ∀ t, 0 < t → ∀ j, φ (wt t j) = t ^ 2 * φ j) : c φ = 0 :=
  hc φ ⟨fderiv ℝ φ 0, fderiv ℝ (fderiv ℝ φ) 0, fun j => grade_two hφ h j⟩

/-- **Canonical trajectory** (Theorem 7.4), with `r⋆₀ = 0` derived from the carrier: the trajectory of the irrelevant
couplings with initial value read from the primitive response and sources `g⋆ₙ` obeys the bound (i), and every
admissible presentation obeys (ii). -/
theorem canonical_from_carrier {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : (Jets N → ℝ) →ₗ[ℝ] V) (hc : ∀ ψ, GradeTwoForm ψ → c ψ = 0) {φ : Jets N → ℝ} (hφ : ContDiffAt ℝ 2 φ 0)
    (hφt : ∀ t, 0 < t → ∀ j, φ (wt t j) = t ^ 2 * φ j)
    (J : V →L[ℝ] V) (hJ : ‖J‖ ≤ 1 / 4) (r rs g gs : ℕ → V) (γ γs : ℕ → ℝ)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hrs : ∀ n, rs (n + 1) = J (rs n) + gs n) (hrs0 : rs 0 = c φ)
    (hg : ∀ n, ‖g n‖ ≤ γ n) (hgs : ∀ n, ‖gs n‖ ≤ γs n) (Ms M : ℝ) (hMs : ∀ j, γs j ≤ Ms) (hM : ∀ j, γ j + γs j ≤ M)
    (n : ℕ) :
    rs 0 = 0 ∧ ‖rs n‖ ≤ 4 / 3 * Ms ∧ ‖r n - rs n‖ ≤ ‖r 0‖ / 4 ^ n + 4 / 3 * M := by
  have h0 : rs 0 = 0 := by rw [hrs0]; exact irrelevant_initial_zero c hc hφ hφt
  exact ⟨h0, QEG.Gravity.IterationPaper.canonical_trajectory J hJ r rs g gs γ γs hr hrs h0 hg hgs Ms M hMs hM n⟩

/-- **The canonical trajectory of the carrier starts at zero**, from the postulate: the response read on the jets at a
metric `g` (`det g ≠ 0`) of a joint carrier is regular (`JointCarrier.regular`) and of character `t²`
(`JointCarrier.refine_sq`), so its irrelevant couplings vanish. -/
theorem carrier_irrelevant_zero {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}
    {𝒲 : World} {R : PrimitiveRealization hODE M n} {e : Idx n ≃ Fin 4}
    (J : JointCarrier 𝒲 R.toFlatRealization e) (h𝒲 : 𝒲.SingleSubstrate) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {g : M4} (hg : g.det ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (c : (Jets J.N → ℝ) →ₗ[ℝ] V) (hc : ∀ ψ, GradeTwoForm ψ → c ψ = 0) :
    c (fun j => J.𝓛 ⟨g, 0, 0, j⟩) = 0 :=
  irrelevant_initial_zero c hc (J.regular h𝒲 hFFT hU hg) fun t ht j => by
    have := J.refine_sq h𝒲 hFFT hU t ht ⟨g, 0, 0, j⟩
    simpa [JPt.refine] using this

end QEG.Unification.Chain
