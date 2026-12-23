module

public import QEG.PaperI.EHInvariant

/-!
# Paper I, Corollary «Carrier relabelling naturality» (l. 1966), the region form

`𝒮[φ*G; φ⁻¹(Ω)] = 𝒮[G; Ω]`: the density `√|det G| R(G)` pulls back as a density under a
relabelling (naturality of the curvature, cited, and `det(φ*G) = (det Dφ)² det G`), and the change of variables
moves the region (`region_form_natural`, for any natural density; `region_natural` for the Einstein–Hilbert
density of the consistency witness, nonvacuity). The proof of the text: «the region form follows from naturality of the density».
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.Connection MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Region form of relabelling naturality** (l. 1966): for a natural density, `d₁ = |det Dφ| · (d₂ ∘ φ)` with
`d₁` the density of `φ*G` and `d₂` that of `G`, the integral over `φ⁻¹(Ω)` of the first is that over `Ω` of the
second. Naturality of the density is the supposition of the statement («the region form follows from naturality of
the density»); the representative is fixed up to a divergence (`representative_difference`), and the natural one
gives the exact region form. -/
theorem region_form_natural {φ : (ι → ℝ) → (ι → ℝ)} (hs : Differentiable ℝ φ) {ψ : (ι → ℝ) → (ι → ℝ)}
    (hφψ : ∀ y, φ (ψ y) = y) (hψφ : ∀ x, ψ (φ x) = x) (d₁ d₂ : (ι → ℝ) → ℝ)
    (hnat : ∀ x, d₁ x = |(fderiv ℝ φ x).det| * d₂ (φ x)) (Ω : Set (ι → ℝ)) (hΩ : MeasurableSet Ω) :
    ∫ x in φ ⁻¹' Ω, d₁ x = ∫ y in Ω, d₂ y := by
  have hmeas : MeasurableSet (φ ⁻¹' Ω) := hs.continuous.measurable hΩ
  have himg : φ '' (φ ⁻¹' Ω) = Ω := Set.image_preimage_eq Ω fun y => ⟨ψ y, hφψ y⟩
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ι → ℝ)) hmeas
    (fun x _ => (hs x).hasFDerivAt.hasFDerivWithinAt) (Function.LeftInverse.injective hψφ).injOn d₂
  rw [himg] at hcv
  rw [hcv]
  exact setIntegral_congr_fun hmeas fun x _ => by rw [hnat x, smul_eq_mul]

/-- **Nonvacuity: the density `√|det G| R(G)` is natural**, so the region form holds for it. -/
theorem region_natural (hCN : Cited.CurvatureNatural) {G₁ G₂ : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (ι → ℝ)}
    (h1 : MetricField G₁) (h2 : MetricField G₂) (hφ : IsoMap G₁ G₂ φ) (Ω : Set (ι → ℝ)) (hΩ : MeasurableSet Ω) :
    ∫ x in φ ⁻¹' Ω, Real.sqrt |(G₁ x).det| * QEG.Connection.scalar G₁ x =
      ∫ y in Ω, Real.sqrt |(G₂ y).det| * QEG.Connection.scalar G₂ y := by
  obtain ⟨hs, ⟨ψ, -, hφψ, hψφ⟩, hiso⟩ := id hφ
  refine region_form_natural (hs.differentiable (by simp)) hφψ hψφ _ _ (fun x => ?_) Ω hΩ
  have hR := (hCN ι G₁ G₂ φ h1 h2 hφ x).2
  have hdet : (G₁ x).det = (jac φ x).det ^ 2 * (G₂ (φ x)).det := by
    rw [← hiso x, det_mul, det_mul, det_transpose]; ring
  have hj : (fderiv ℝ φ x).det = (jac φ x).det := by
    rw [jac, LinearMap.det_toMatrix']
  rw [hdet, hR, hj, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  ring

end QEG.PaperI.EH
