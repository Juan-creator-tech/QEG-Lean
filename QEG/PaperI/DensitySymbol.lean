module

public import QEG.PaperI.SymbolHermitian

/-!
# Paper I: the symbol of the density form of the Hessian

A constant-coefficient two-derivative density `∫ Σ c_{μνpq} ∂_μh_p ∂_νg_q` (the local,
translation-invariant, scale-free form of the Hessian on the flat carrier) has the symbol
`𝕂(k)_{pq} = 4π² Σ c_{μνpq} k_μ k_ν`, continuous and polynomially bounded (`density_hasSymbol`,
by Plancherel for Schwartz functions, Mathlib, and the Fourier transform of a derivative). The
sesquilinear extension of the real density is the complex density (`cplx_realDens`). Composed with
`tensor_pole_model'`, the tensor pole follows from the model and the density form of the Hessian
(`FlatRealization.tensor_pole_density`), with no symbol-level input.
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ContDiff
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann
namespace QEG.PaperI.Density
variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **Plancherel** for scalar test functions (Mathlib, Schwartz functions). -/
theorem plancherel_scalar {u v : (W n) → ℂ} (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) :
    ∫ ξ, star (𝓕 u ξ) * 𝓕 v ξ = ∫ x, star (u x) * v x := by
  have := SchwartzMap.integral_inner_fourier_fourier (hcu.toSchwartzMap hu) (hcv.toSchwartzMap hv)
  have eu : ⇑(hcu.toSchwartzMap hu) = u := rfl
  have ev : ⇑(hcv.toSchwartzMap hv) = v := rfl
  simp only [SchwartzMap.fourier_coe, eu, ev, inner, RCLike.inner_apply] at this
  simpa [mul_comm] using this

/-- The derivative of a field along the `μ`-th coordinate. -/
noncomputable def dfield {m : ℕ} (h : (W n) → Fin m → ℂ) (μ : Idx n) : (W n) → Fin m → ℂ :=
  fun x => fderiv ℝ h x (EuclideanSpace.single μ 1)

theorem dfield_test {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (μ : Idx n) :
    dfield h μ ∈ Test (W n) m := by
  obtain ⟨hs, hc⟩ := hh
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ h) :=
    hs.fderiv_right (by exact_mod_cast le_top)
  refine ⟨hd.clm_apply contDiff_const, ?_⟩
  refine HasCompactSupport.mono (hc.fderiv (𝕜 := ℝ)) fun x hx => ?_
  intro h0; apply hx; simp [dfield, h0]

theorem fourier_dfield {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (μ : Idx n)
    (k : W n) : 𝓕 (dfield h μ) k = (2 * Real.pi * Complex.I * (k μ : ℂ)) • 𝓕 h k := by
  unfold dfield
  rw [Symbol.fourier_dir_deriv h (hh.1.of_le (by exact_mod_cast le_top)) hh.2]
  simp [EuclideanSpace.inner_single_left]

theorem comp_test {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (p : Fin m) :
    ContDiff ℝ ∞ (fun x => h x p) ∧ HasCompactSupport (fun x => h x p) :=
  ⟨contDiff_pi.1 hh.1 p, hh.2.comp_left (g := fun v : Fin m → ℂ => v p) rfl⟩

theorem integrable_fourier_prod {u v : (W n) → ℂ} (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v) :
    Integrable (fun ξ => star (𝓕 u ξ) * 𝓕 v ξ) := by
  have hSv := (hcv.toSchwartzMap hv)
  have hint : Integrable (𝓕 v) := by
    have := (𝓕 (hcv.toSchwartzMap hv)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have hcont : Continuous (𝓕 u) := by
    have := (𝓕 (hcu.toSchwartzMap hu)).continuous
    rwa [SchwartzMap.fourier_coe] at this
  refine hint.bdd_mul (c := ∫ x, ‖u x‖) (hcont.star).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [norm_star]; exact Real.norm_fourier_le_integral_norm u ξ

theorem integrable_prod {u v : (W n) → ℂ} (hu : ContDiff ℝ ∞ u) (hcu : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) : Integrable (fun x => star (u x) * v x) :=
  (hu.continuous.star.mul hv.continuous).integrable_of_hasCompactSupport
    ((hcu.comp_left (g := star) (star_zero _)).mul_right)

/-- A constant-coefficient two-derivative sesquilinear density form. -/
noncomputable def densityForm {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ)
    (h g : (W n) → Fin m → ℂ) : ℂ :=
  ∫ x, ∑ μ, ∑ ν, ∑ p, ∑ q, (c μ ν p q : ℂ) * (star (dfield h μ x p) * dfield g ν x q)

/-- Its symbol: `𝕂(k)_{pq} = 4π² Σ c_{μνpq} k_μ k_ν`. -/
noncomputable def densitySym {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) (k : W n) :
    Matrix (Fin m) (Fin m) ℂ :=
  fun p q => ((4 * Real.pi ^ 2 * ∑ μ, ∑ ν, c μ ν p q * k μ * k ν : ℝ) : ℂ)

theorem sum4_reorder {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ b, F a b c d := by
    intro a
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- **The symbol of a constant-coefficient density form** (Plancherel and the Fourier transform of
a derivative). -/
theorem density_hasSymbol {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) :
    HasSymbol (densityForm c) (densitySym c) := by
  intro h hh g hg
  have fc : ∀ {f : (W n) → Fin m → ℂ}, f ∈ Test (W n) m → ∀ μ p ξ,
      𝓕 (fun x => dfield f μ x p) ξ = (2 * Real.pi * Complex.I * (ξ μ : ℂ)) * 𝓕 f ξ p := by
    intro f hf μ p ξ
    rw [Hann.fourier_component _ (test_integrable (dfield_test hf μ)), fourier_dfield hf μ ξ]
    rfl
  have hct := fun {f : (W n) → Fin m → ℂ} (hf : f ∈ Test (W n) m) μ p => comp_test (dfield_test hf μ) p
  -- the field side
  have hx : densityForm c h g = ∑ μ, ∑ ν, ∑ p, ∑ q, (c μ ν p q : ℂ) *
      ∫ x, star (dfield h μ x p) * dfield g ν x q := by
    unfold densityForm
    rw [integral_finsetSum _ fun μ _ => ?_]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [integral_finsetSum _ fun ν _ => ?_]
      · refine Finset.sum_congr rfl fun ν _ => ?_
        rw [integral_finsetSum _ fun p _ => ?_]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [integral_finsetSum _ fun q _ => ?_]
          · exact Finset.sum_congr rfl fun q _ => integral_const_mul _ _
          · exact (integrable_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1).const_mul _
        · exact integrable_finsetSum _ fun q _ =>
            (integrable_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1).const_mul _
      · exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ =>
            (integrable_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1).const_mul _
    · exact integrable_finsetSum _ fun ν _ => integrable_finsetSum _ fun p _ =>
        integrable_finsetSum _ fun q _ =>
          (integrable_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1).const_mul _
  -- the Fourier side
  have hint : ∀ μ ν p q, Integrable (fun ξ => (c μ ν p q : ℂ) *
      (star (𝓕 (fun x => dfield h μ x p) ξ) * 𝓕 (fun x => dfield g ν x q) ξ)) := fun μ ν p q =>
    (integrable_fourier_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1 (hct hg ν q).2).const_mul _
  have key : ∀ ξ, pair (𝓕 h ξ) (densitySym c ξ *ᵥ 𝓕 g ξ) = ∑ μ, ∑ ν, ∑ p, ∑ q, (c μ ν p q : ℂ) *
      (star (𝓕 (fun x => dfield h μ x p) ξ) * 𝓕 (fun x => dfield g ν x q) ξ) := by
    intro ξ
    simp_rw [fc hh, fc hg]
    rw [sum4_reorder]
    unfold pair densitySym
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [star_mul', Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]; ring
  unfold formOf
  simp_rw [key]
  rw [hx]
  rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => integrable_finsetSum _
    fun p _ => integrable_finsetSum _ fun q _ => hint μ ν p q]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [integral_finsetSum _ fun ν _ => integrable_finsetSum _
    fun p _ => integrable_finsetSum _ fun q _ => hint μ ν p q]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint μ ν p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => hint μ ν p q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, plancherel_scalar (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1 (hct hg ν q).2]

theorem densitySym_continuous {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) :
    Continuous (densitySym c) := by
  have hc : ∀ p q, Continuous fun k : W n => (4 * Real.pi ^ 2 * ∑ μ, ∑ ν, c μ ν p q * k μ * k ν : ℝ) :=
    fun p q => by fun_prop
  exact continuous_pi fun p => continuous_pi fun q => Complex.continuous_ofReal.comp (hc p q)

/-- **The form of a density symbol converges**: its integrand is a finite sum of products of Fourier
transforms of test fields. -/
theorem densitySym_tame {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) : Tame (densitySym c) := by
  intro h hh g hg
  have fc : ∀ {f : (W n) → Fin m → ℂ}, f ∈ Test (W n) m → ∀ μ p ξ,
      𝓕 (fun x => dfield f μ x p) ξ = (2 * Real.pi * Complex.I * (ξ μ : ℂ)) * 𝓕 f ξ p := by
    intro f hf μ p ξ
    rw [Hann.fourier_component _ (test_integrable (dfield_test hf μ)), fourier_dfield hf μ ξ]
    rfl
  have hct := fun {f : (W n) → Fin m → ℂ} (hf : f ∈ Test (W n) m) μ p => comp_test (dfield_test hf μ) p
  have hint : ∀ μ ν p q, Integrable (fun ξ => (c μ ν p q : ℂ) *
      (star (𝓕 (fun x => dfield h μ x p) ξ) * 𝓕 (fun x => dfield g ν x q) ξ)) := fun μ ν p q =>
    (integrable_fourier_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1 (hct hg ν q).2).const_mul _
  have key : ∀ ξ, pair (𝓕 h ξ) (densitySym c ξ *ᵥ 𝓕 g ξ) = ∑ μ, ∑ ν, ∑ p, ∑ q, (c μ ν p q : ℂ) *
      (star (𝓕 (fun x => dfield h μ x p) ξ) * 𝓕 (fun x => dfield g ν x q) ξ) := by
    intro ξ
    simp_rw [fc hh, fc hg]
    rw [sum4_reorder]
    unfold pair densitySym
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [star_mul', Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]; ring
  simp_rw [key]
  exact integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => integrable_finsetSum _
    fun p _ => integrable_finsetSum _ fun q _ => hint μ ν p q

theorem dfield_Rf {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (μ : Idx n) (x : W n) :
    dfield (Rf h) μ x = reC m (dfield h μ x) := by
  have hd : DifferentiableAt ℝ h x := (hh.1.differentiable (by simp)).differentiableAt
  unfold dfield Rf
  have hf : fderiv ℝ (fun y => reC m (h y)) x = (reC m).comp (fderiv ℝ h x) :=
    ((reC m).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hf]; rfl

theorem dfield_If {m : ℕ} {h : (W n) → Fin m → ℂ} (hh : h ∈ Test (W n) m) (μ : Idx n) (x : W n) :
    dfield (If h) μ x = imC m (dfield h μ x) := by
  have hd : DifferentiableAt ℝ h x := (hh.1.differentiable (by simp)).differentiableAt
  unfold dfield If
  have hf : fderiv ℝ (fun y => imC m (h y)) x = (imC m).comp (fderiv ℝ h x) :=
    ((imC m).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [hf]; rfl

/-- The real density integrand. -/
noncomputable def dens {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) (h g : (W n) → Fin m → ℂ)
    (x : W n) : ℂ :=
  ∑ μ, ∑ ν, ∑ p, ∑ q, (c μ ν p q : ℂ) * (star (dfield h μ x p) * dfield g ν x q)

theorem dens_integrable {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) {h g : (W n) → Fin m → ℂ}
    (hh : h ∈ Test (W n) m) (hg : g ∈ Test (W n) m) : Integrable (dens c h g) := by
  have hct := fun {f : (W n) → Fin m → ℂ} (hf : f ∈ Test (W n) m) μ p => comp_test (dfield_test hf μ) p
  unfold dens
  exact integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => integrable_finsetSum _
    fun p _ => integrable_finsetSum _ fun q _ =>
      (integrable_prod (hct hh μ p).1 (hct hh μ p).2 (hct hg ν q).1).const_mul _

/-- **The sesquilinear extension of the real density is the complex density.** -/
theorem dens_split {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) {h g : (W n) → Fin m → ℂ}
    (hh : h ∈ Test (W n) m) (hg : g ∈ Test (W n) m) (x : W n) :
    dens c h g x = ((dens c (Rf h) (Rf g) x).re + (dens c (If h) (If g) x).re : ℝ) +
      Complex.I * ((dens c (Rf h) (If g) x).re - (dens c (If h) (Rf g) x).re : ℝ) := by
  unfold dens
  simp only [dfield_Rf hh, dfield_Rf hg, dfield_If hh, dfield_If hg, reC_apply, imC_apply]
  simp only [Complex.re_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl
    fun p _ => Finset.sum_congr rfl fun q _ => ?_
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The real density form on real fields. -/
noncomputable def realDens {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ)
    (h g : (W n) → Fin m → ℂ) : ℝ := ∫ x, (dens c h g x).re

theorem cplx_realDens {m : ℕ} (c : Idx n → Idx n → Fin m → Fin m → ℝ) {h g : (W n) → Fin m → ℂ}
    (hh : h ∈ Test (W n) m) (hg : g ∈ Test (W n) m) :
    cplx (realDens c) h g = densityForm c h g := by
  obtain ⟨a, ha⟩ : ∃ a : (W n) → ℝ, a = fun x => (dens c (Rf h) (Rf g) x).re := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (W n) → ℝ, b = fun x => (dens c (If h) (If g) x).re := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : (W n) → ℝ, d = fun x => (dens c (Rf h) (If g) x).re := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (W n) → ℝ, f = fun x => (dens c (If h) (Rf g) x).re := ⟨_, rfl⟩
  have i1 : Integrable a := by rw [ha]; exact (dens_integrable c (Rf_test hh) (Rf_test hg)).re
  have i2 : Integrable b := by rw [hb]; exact (dens_integrable c (If_test hh) (If_test hg)).re
  have i3 : Integrable d := by rw [hd]; exact (dens_integrable c (Rf_test hh) (If_test hg)).re
  have i4 : Integrable f := by rw [hf]; exact (dens_integrable c (If_test hh) (Rf_test hg)).re
  have hsplit : ∀ x, dens c h g x = ((a x + b x : ℝ) : ℂ) + Complex.I * ((d x - f x : ℝ) : ℂ) := by
    intro x; rw [ha, hb, hd, hf]; exact dens_split c hh hg x
  have e : densityForm c h g = ∫ x, dens c h g x := rfl
  have j1 : Integrable fun x => ((a x + b x : ℝ) : ℂ) := (i1.add i2).ofReal
  have j2 : Integrable fun x => Complex.I * ((d x - f x : ℝ) : ℂ) := (i3.sub i4).ofReal.const_mul _
  have ra : realDens c (Rf h) (Rf g) = ∫ x, a x := by rw [ha]; rfl
  have rb : realDens c (If h) (If g) = ∫ x, b x := by rw [hb]; rfl
  have rd : realDens c (Rf h) (If g) = ∫ x, d x := by rw [hd]; rfl
  have rf : realDens c (If h) (Rf g) = ∫ x, f x := by rw [hf]; rfl
  rw [e, integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add j1 j2,
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, integral_add i1 i2, integral_sub i3 i4]
  unfold cplx
  rw [ra, rb, rd, rf]

theorem sum_move5 {α : Type*} [Fintype α] (G : α → α → α → α → α → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, G a b c d e = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, G a b c d e := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

/-- The tensor symbol of a density on symmetric-tensor components. -/
noncomputable def Kd (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
    Fin (Fintype.card (Idx n × Idx n)) → ℝ) (k : Idx n → ℝ) :
    Matrix (Idx n × Idx n) (Idx n × Idx n) ℝ :=
  fun i j => 4 * Real.pi ^ 2 * ∑ μ, ∑ ν, cd μ ν (eP i) (eP j) * k μ * k ν

/-- The quadratic-symbol coefficients of a density. -/
noncomputable def c6 (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
    Fin (Fintype.card (Idx n × Idx n)) → ℝ) (μ ν ρ σ α β : Idx n) : ℝ :=
  4 * Real.pi ^ 2 * cd μ ν (eP (ρ, σ)) (eP (α, β))

theorem Kc_Kd (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
    Fin (Fintype.card (Idx n × Idx n)) → ℝ) : Kc (Kd cd) = densitySym cd := by
  funext y; ext p q
  simp [Kc, Kd, densitySym]

theorem symbolQ_c6 (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
    Fin (Fintype.card (Idx n × Idx n)) → ℝ) (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ) :
    symbolQ (c6 cd) k H = ∑ i, ∑ j, H i.1 i.2 * Kd cd k i j * H j.1 j.2 := by
  unfold symbolQ c6 Kd
  simp only [Fintype.sum_prod_type]
  have hL : ∀ μ, (∑ ν, ∑ ρ, ∑ σ, ∑ α, ∑ β, 4 * Real.pi ^ 2 * cd μ ν (eP (ρ, σ)) (eP (α, β)) * k μ *
      k ν * H ρ σ * H α β) = ∑ ρ, ∑ σ, ∑ α, ∑ β, ∑ ν, 4 * Real.pi ^ 2 *
      cd μ ν (eP (ρ, σ)) (eP (α, β)) * k μ * k ν * H ρ σ * H α β := fun μ => sum_move5 _
  simp_rw [hL]
  rw [sum_move5]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl
    fun α _ => Finset.sum_congr rfl fun β _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

end QEG.PaperI.Density

namespace QEG.PaperI.FlatRealization

open Density QEG.FPGeneral

variable {n : ℕ} {M : CarrierModel} (R : FlatRealization M n)
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **Theorem «Carrier-determined primitive tensor pole», from the model and the density form of
the Hessian.** If the Hessian of a flat realization is, on real test fields, a constant-coefficient
two-derivative density (the local, translation-invariant, scale-free form of §4), its quadratic
symbol is the Fierz–Pauli symbol up to one constant. The symbol, its regularity and symmetry, the
relabelling annihilation and the isometry invariance are all derived. -/
theorem tensor_pole_density (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n))
    (cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
      Fin (Fintype.card (Idx n × Idx n)) → ℝ)
    (hdens : ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      (∀ x i, (h x i).im = 0) → (∀ x i, (g x i).im = 0) → R.D h g = realDens cd h g) :
    ∃ u : ℝ, ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
      symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H := by
  have hK : HasSymbol (cplx R.D) (Kc (Kd cd)) := by
    intro h hh g hg
    have e : cplx R.D h g = cplx (realDens cd) h g := by
      have rr : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ, ∀ x i, (Rf f x i).im = 0 :=
        fun f x i => by simp [Rf]
      have ri : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ, ∀ x i, (If f x i).im = 0 :=
        fun f x i => by simp [If]
      unfold cplx
      rw [hdens _ (Rf_test hh) _ (Rf_test hg) (rr h) (rr g), hdens _ (If_test hh) _ (If_test hg) (ri h) (ri g),
        hdens _ (Rf_test hh) _ (If_test hg) (rr h) (ri g), hdens _ (If_test hh) _ (Rf_test hg) (ri h) (rr g)]
    rw [e, cplx_realDens cd hh hg, Kc_Kd]
    exact density_hasSymbol cd h hh g hg
  have hKc : Continuous (Kc (Kd cd)) := by rw [Kc_Kd]; exact densitySym_continuous cd
  have hKb : Tame (Kc (Kd cd)) := by rw [Kc_Kd]; exact densitySym_tame cd
  exact R.tensor_pole_model' hFFT hU (c6 cd) (Kd cd) (symbolQ_c6 cd) hK hKc hKb

end QEG.PaperI.FlatRealization
