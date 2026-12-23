module

public import QEG.PaperI.SmallCompletions2

/-!
# Paper I, Proposition «Finite-jet representative»: the difference of two representatives (l. 2031)

Two finite-jet densities representing the same Euler operator on a chart differ by a total divergence: on a convex
(star-shaped) chart this is the exactness of the variational bicomplex, cited as `Cited.EqualVariationDivergence`
(Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Thm 4.7; Anderson, *The Variational
Bicomplex*). On a chart that is not star-shaped the difference adds the locally variationally constant pieces of the
de Rham cohomology of the chart, as the text says; the statement below is the star-shaped chart of the jets.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace E]

/-- **Exactness of the variational bicomplex** (cited): two smooth densities of finite jet order on a finite-dimensional space, with the same first
variation (Haar measure) under every variation with compact support in a bounded convex open chart differ there by the total divergence of a
smooth finite-jet vector density. -/
def Cited.EqualVariationDivergence (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace E] (μ : Measure E) : Prop :=
  FiniteDimensional ℝ E → FiniteDimensional ℝ F → BorelSpace E → μ.IsAddHaarMeasure →
  ∀ (r : ℕ) (Ω : Set E) (𝓔 : (E → F) → (E → F) → ℝ)
    (L L' : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ),
    IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L') →
    (∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      tsupport h ⊆ Ω → HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0) →
    (∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      tsupport h ⊆ Ω → HasDerivAt (fun t : ℝ => ∫ y in Ω, L' y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0) →
    ∃ (s : ℕ) (P : E → ((i : Fin (s + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → E),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry P) ∧
      ∀ G : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ∀ y ∈ Ω,
        L y (jet r G y) - L' y (jet r G y) = LinearMap.trace ℝ E (fderiv ℝ (fun z => P z (jet s G z)) y)

/-- **Two representatives of one Euler operator differ by a horizontal divergence** on a convex chart (l. 2031-2040):
the representatives of `representative_unique`, of the same jet order, satisfy the hypotheses of the cited exactness;
the difference of their regional actions is unchanged by every variation (`representative_unique`). -/
theorem representative_difference [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (hV : Cited.EqualVariationDivergence E F μ) (r : ℕ) (Ω : Set E)
    (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) (𝓔 : (E → F) → (E → F) → ℝ)
    (L L' : E → ((i : Fin (r + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → ℝ)
    (hLs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L))
    (hLs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry L'))
    (hL : ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      tsupport h ⊆ Ω → HasDerivAt (fun t : ℝ => ∫ y in Ω, L y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0)
    (hL' : ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      tsupport h ⊆ Ω → HasDerivAt (fun t : ℝ => ∫ y in Ω, L' y (jet r (G + t • h) y) ∂μ) (𝓔 G h) 0) :
    (∃ (s : ℕ) (P : E → ((i : Fin (s + 1)) → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F) → E),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry P) ∧
      ∀ G : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ∀ y ∈ Ω,
        L y (jet r G y) - L' y (jet r G y) = LinearMap.trace ℝ E (fderiv ℝ (fun z => P z (jet s G z)) y)) ∧
    ∀ G h : E → F, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h →
      tsupport h ⊆ Ω →
      (∫ y in Ω, L y (jet r (G + h) y) ∂μ) - ∫ y in Ω, L' y (jet r (G + h) y) ∂μ =
        (∫ y in Ω, L y (jet r G y) ∂μ) - ∫ y in Ω, L' y (jet r G y) ∂μ :=
  ⟨hV inferInstance inferInstance inferInstance inferInstance r Ω 𝓔 L L' hΩ hc hb hLs hLs' hL hL', fun G h hG hh hcs hs =>
    representative_unique μ r r Ω 𝓔 L L' hL hL' G h hG hh hcs hs⟩

end QEG.PaperI
