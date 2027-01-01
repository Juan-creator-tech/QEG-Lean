module

public import QEG.PaperVN.MixingHessN
public import QEG.PaperVN.IrrelevantN
public import QEG.PaperV.Admissibility
public import QEG.PaperVN.WindowDigitsN

/-!
# Inner Hessian admissibility region (Paper V, Supplement, Thm S3.8)

* `admissibility_region`: from the bound of Prop. S3.7 (`eta_hess`), `R² < (1 − νb₋)/(3νλC_*²)` gives
  `η_{2,Hess} < 1/2`, and `R² ≤ 2(1 − νb₋)/(9νλC_*²)` gives `η_{2,Hess} ≤ 1/3` and contraction factor `≤ 1/2`
  (`PaperV.Admissibility.admissibility`);
* `vacuum_verdict`: at the homogeneous vacuum the quartic along `q₋ = tw` has no odd powers of `t` (exchange parity
  `q₋ ↦ −q₋`), so every quadratic `P₂–Q₂` element vanishes, `η₂⁽²⁾ = 0`, and `ρ₂⁽²⁾ = 1/4` is the degree-six
  engineering factor (`engF_values`);
* `carrier_region`: at the carrier point (`νλ = γ₄`, `C_* = 3`, `b₋ = 0`) the region is `R² < 1/(27γ₄)`,
  `1/(27γ₄) ∈ [7.0848, 7.0849]·10⁹³`.
-/

@[expose] public section

namespace QEG.PaperVN.AdmissibilityRegion

open QEG.PaperVN.MixingHess

theorem admissibility_region {N f ν lam Cs R bm : ℝ} (hν : 0 < ν) (hl : 0 < lam) (hC : 0 < Cs)
    (hN0 : 0 ≤ N) (hN : N ≤ 3 / 2 * ν * lam * Cs ^ 2 * R ^ 2) (hfl : 1 - ν * bm ≤ f) (hpos : 0 < 1 - ν * bm) :
    (R ^ 2 < (1 - ν * bm) / (3 * ν * lam * Cs ^ 2) → N / f < 1 / 2) ∧
      (R ^ 2 ≤ 2 * (1 - ν * bm) / (9 * ν * lam * Cs ^ 2) → N / f ≤ 1 / 3 ∧ N / f / (1 - N / f) ≤ 1 / 2) := by
  have hη := eta_hess hN0 hN hfl hpos
  have hf : 0 < f := lt_of_lt_of_le hpos hfl
  obtain ⟨h1, h2⟩ := QEG.PaperV.Admissibility.admissibility hν hl hC hpos hη
  exact ⟨h1, fun hR => h2 hR (div_nonneg hN0 hf.le)⟩

/-- **Exchange parity at the homogeneous vacuum** and the degree-six factor. -/
theorem vacuum_verdict {n : Type*} [Fintype n] (ν lam : ℝ) (C u w : n → ℝ) (t : ℝ) :
    quartic ν lam C u (t • w) = quartic ν lam C u ((-t) • w) ∧
      QEG.PaperVN.Irrelevant.engF (3, 0) = 1 / 4 := by
  refine ⟨by rw [quartic_line, quartic_line]; ring, QEG.PaperVN.Irrelevant.engF_values.2.2.2.2⟩

/-- **The carrier region** `R² < 1/(27γ₄) ≈ 7.08·10⁹³`. -/
theorem carrier_region : 7.0848e93 ≤ 1 / (27 * QEG.N.Principle.gammaQEG) ∧
    1 / (27 * QEG.N.Principle.gammaQEG) ≤ 7.0849e93 := by
  obtain ⟨g1, g2⟩ := QEG.PaperVN.WindowDigits.gamma_fine
  have hg : 0 < QEG.N.Principle.gammaQEG := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

end QEG.PaperVN.AdmissibilityRegion
