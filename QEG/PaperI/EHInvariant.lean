module

public import QEG.PaperI.EHDensity
public import QEG.PaperI.FlatFromModel

/-!
# Paper I, consistency: the action is invariant under the diffeomorphisms

For smooth fields of comparisons that are constant outside a compact set, `∫ 𝓛(G, ∂G) = ∫ √|G| R` (the divergence has
compact support), and by the naturality of the curvature (cited) and the change of variables the integral is the same
for two isometric fields.

* `integral_pd_zero`, `integral_Ld`;
* `action_natural`: `∫ 𝓛(G₁, ∂G₁) = ∫ 𝓛(G₂, ∂G₂)` when `G₁ = φ^*G₂`.
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.Connection MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- a smooth field of comparisons, constant outside a compact set -/
def ConstOff (G : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∃ (K : Set (ι → ℝ)) (G₀ : Matrix ι ι ℝ), IsCompact K ∧ ∀ x ∉ K, G x = G₀

theorem dG_off {G : (ι → ℝ) → Matrix ι ι ℝ} {K : Set (ι → ℝ)} {G₀ : Matrix ι ι ℝ} (hK : IsCompact K)
    (h : ∀ x ∉ K, G x = G₀) {x : ι → ℝ} (hx : x ∉ K) (μ : ι) : dG G x μ = 0 := by
  ext a b
  have h1 : (fun y => G y a b) =ᶠ[nhds x] fun _ => G₀ a b :=
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => by simp only [h y hy]
  simp only [dG, Matrix.of_apply, pd, h1.fderiv_eq]; simp

theorem Ga_zero (H : Matrix ι ι ℝ) (P : ι → Matrix ι ι ℝ) (hP : ∀ μ, P μ = 0) (ρ μ ν : ι) : Ga H P ρ μ ν = 0 := by
  simp [Ga, hP]

theorem Ld_zero (H : Matrix ι ι ℝ) (P : ι → Matrix ι ι ℝ) (hP : ∀ μ, P μ = 0) : Ld H P = 0 := by
  simp [Ld, Ga_zero H P hP]

/-- the integral of a derivative of a compactly supported function is zero -/
theorem integral_pd_zero {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (μ : ι) :
    ∫ x, pd f μ x = 0 := by
  have hf' : Continuous fun x => pd f μ x := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc' : HasCompactSupport fun x => pd f μ x := (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single μ 1)) rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (𝕜 := ℝ) (f := fun _ : ι → ℝ => (1 : ℝ)) (g := f)
    (v := Pi.single μ 1) (by simp) (by simp only [one_mul]; exact hf'.integrable_of_hasCompactSupport hc')
    (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa [pd] using h

variable {G : (ι → ℝ) → Matrix ι ι ℝ}

theorem cd_dG {k : WithTop ℕ∞} (hG : ∀ a b, ContDiff ℝ (k + 1) fun y => G y a b) (μ a b : ι) :
    ContDiff ℝ k fun y => dG G y μ a b :=
  ((hG a b).fderiv_right le_rfl).clm_apply contDiff_const

theorem cd_christoffel {k : WithTop ℕ∞} (hG : ∀ a b, ContDiff ℝ (k + 1) fun y => G y a b) (hd : ∀ y, (G y).det ≠ 0) (ρ μ ν : ι) :
    ContDiff ℝ k fun y => christoffel G y ρ μ ν := contDiff_iff_contDiffAt.2 fun x =>
  cd_Ga (fun a b => ((hG a b).of_le le_self_add).contDiffAt) (hd x) (fun μ a b => (cd_dG hG μ a b).contDiffAt) ρ μ ν

/-- **`∫ 𝓛(G, ∂G) = ∫ √|G| R`** for a comparison constant outside a compact set. -/
theorem integral_Ld (hG : MetricField G) (hK : ConstOff G) :
    ∫ x, Ld (G x) (dG G x) = ∫ x, Real.sqrt |(G x).det| * QEG.Connection.scalar G x := by
  obtain ⟨K, G₀, hKc, hoff⟩ := hK
  have h2 : ∀ a b, ContDiff ℝ (1 + 1) fun y => G y a b := fun a b => (hG.1 a b).of_le (by
    rw [one_add_one_eq_two]; exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have h1 : ∀ a b, ContDiff ℝ 1 fun y => G y a b := fun a b => (h2 a b).of_le le_self_add
  have hV : ∀ ρ, ContDiff ℝ 1 (Vd G ρ) := fun ρ => ContDiff.sum fun σ _ => ContDiff.sum fun ν _ =>
    ((contDiff_iff_contDiffAt.2 fun x => cd_Wd (fun a b => (h1 a b).contDiffAt) (hG.2.2 x) σ ν).mul (cd_christoffel h2 hG.2.2 ρ ν σ)).sub
      ((contDiff_iff_contDiffAt.2 fun x => cd_Wd (fun a b => (h1 a b).contDiffAt) (hG.2.2 x) σ ρ).mul (cd_christoffel h2 hG.2.2 ν ν σ))
  have hVc : ∀ ρ, HasCompactSupport (Vd G ρ) := fun ρ => HasCompactSupport.intro hKc fun x hx => by
    simp [Vd, christoffel_eq, Ga_zero _ _ (dG_off hKc hoff hx)]
  have hL : Integrable fun x => Ld (G x) (dG G x) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.intro hKc fun x hx => Ld_zero _ _ (dG_off hKc hoff hx))
    exact (contDiff_iff_contDiffAt.2 fun x => cd_Ld (k := 1) (fun a b => (h1 a b).contDiffAt) (hG.2.2 x)
      fun μ a b => (cd_dG h2 μ a b).contDiffAt).continuous
  have hP : ∀ ρ, Integrable fun x => pd (Vd G ρ) ρ x := fun ρ =>
    (((hV ρ).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (((hVc ρ).fderiv (𝕜 := ℝ)).comp_left (g := fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single ρ 1)) rfl)
  have e : ∀ x, Real.sqrt |(G x).det| * QEG.Connection.scalar G x = Ld (G x) (dG G x) + ∑ ρ, pd (Vd G ρ) ρ x :=
    scalar_density G (fun a b => by have := h2 a b; rwa [one_add_one_eq_two] at this) hG.2.2
  simp only [e]
  rw [integral_add hL (integrable_finsetSum _ fun ρ _ => hP ρ), integral_finsetSum _ fun ρ _ => hP ρ,
    Finset.sum_eq_zero fun ρ _ => integral_pd_zero (hV ρ) (hVc ρ) ρ, add_zero]

/-- **The action takes the same value on isometric comparisons.** -/
theorem action_natural (hCN : Cited.CurvatureNatural) {G₁ G₂ : (ι → ℝ) → Matrix ι ι ℝ} {φ : (ι → ℝ) → (ι → ℝ)}
    (h1 : MetricField G₁) (h2 : MetricField G₂) (hφ : IsoMap G₁ G₂ φ) (hK₁ : ConstOff G₁) (hK₂ : ConstOff G₂) :
    ∫ x, Ld (G₁ x) (dG G₁ x) = ∫ x, Ld (G₂ x) (dG G₂ x) := by
  rw [integral_Ld h1 hK₁, integral_Ld h2 hK₂]
  obtain ⟨hs, ⟨ψ, -, hφψ, hψφ⟩, hiso⟩ := id hφ
  have hdiff : Differentiable ℝ φ := hs.differentiable (by simp)
  have himg : φ '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact Set.range_eq_univ.2 fun y => ⟨ψ y, hφψ y⟩
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ι → ℝ)) MeasurableSet.univ
    (fun x _ => (hdiff x).hasFDerivAt.hasFDerivWithinAt) (Function.LeftInverse.injective hψφ).injOn
    fun x => Real.sqrt |(G₂ x).det| * QEG.Connection.scalar G₂ x
  rw [himg, Measure.restrict_univ] at hcv
  rw [hcv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hR := (hCN ι G₁ G₂ φ h1 h2 hφ x).2
  have hdet : (G₁ x).det = (jac φ x).det ^ 2 * (G₂ (φ x)).det := by
    rw [← hiso x, det_mul, det_mul, det_transpose]; ring
  have hj : (fderiv ℝ φ x).det = (jac φ x).det := by
    rw [jac, LinearMap.det_toMatrix']
  show Real.sqrt |(G₁ x).det| * QEG.Connection.scalar G₁ x = |(fderiv ℝ φ x).det| • (_ * _)
  rw [hdet, hR, hj, abs_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, smul_eq_mul]
  ring

end QEG.PaperI.EH
