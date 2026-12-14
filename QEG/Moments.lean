module

public import QEG.Newton

@[expose] public section

/-!
# QEG, Paper I, Corollary 7.5 from the conservation law

The moment laws used in Corollary 7.5 are derived here from the local
conservation law of a source supported in a fixed compact region, by
differentiation under the integral sign and integration by parts in space.

With `ρ = J^{uu}`, `P^i = J^{iu} = J^{ui}`, `S^{ji} = J^{ji}` and the external
force density `f^i`, the conservation law reads
`∂_u ρ + ∂_j P^j = 0`, `∂_u P^i + ∂_j S^{ji} = f^i`. Then

* the monopole `Q₀ = ∫ ρ` is constant;
* the first moment obeys `d/dt ∫ x^i ρ = ∫ P^i`;
* the momentum obeys `d/dt ∫ P^i = ∫ f^i = F^i`;
* and the centre `X = Q₀⁻¹ ∫ x ρ` obeys Newton's law `Q₀ Ẍ = F`.

Space is `ℝ^D` (`D = 3` in the paper) with Lebesgue measure.
-/

namespace QEG.Moments

open MeasureTheory Function

variable {D : ℕ}


/-- The coordinate direction `e_j`. -/
def e (j : Fin D) : Fin D → ℝ := Pi.single j 1

/-! ## Space: integration by parts for compactly supported `C¹` functions -/

section Space

variable {g : (Fin D → ℝ) → ℝ}

theorem hasCompactSupport_of_subset {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    (h : ∀ x, x ∉ K → g x = 0) : HasCompactSupport g :=
  HasCompactSupport.intro hK h

/-- `∫ ∂_v g = 0` for a compactly supported `C¹` function. -/
theorem integral_fderiv_eq_zero (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : (Fin D → ℝ)) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have hcont : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : (Fin D → ℝ) => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa using hcont.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hg.differentiable one_ne_zero) x)
  simpa using h

/-- `∫ x_i ∂_j g = -δ_{ij} ∫ g` for a compactly supported `C¹` function. -/
theorem integral_coord_mul_fderiv (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i j : Fin D) :
    ∫ x, x i * fderiv ℝ g x (e j) = - (e j i) * ∫ x, g x := by
  have hcont : Continuous fun x => fderiv ℝ g x (e j) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdi : ∀ x : (Fin D → ℝ), fderiv ℝ (fun y : (Fin D → ℝ) => y i) x (e j) = e j i := by
    intro x
    rw [(hasFDerivAt_apply i x).fderiv]
    rfl
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : (Fin D → ℝ) => y i) (g := g) (v := e j)
    (by simp only [hdi]; exact (hg.continuous.integrable_of_hasCompactSupport hc).const_mul _)
    ((continuous_apply i |>.mul hcont).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) (e j)).mul_left)
    ((continuous_apply i |>.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (differentiableAt_apply i x))
    (fun x _ => (hg.differentiable one_ne_zero) x)
  rw [h]
  simp only [hdi]
  rw [integral_const_mul]
  ring

end Space

/-! ## Time: differentiation under the integral sign -/

section Time

variable {g : ℝ → (Fin D → ℝ) → ℝ}

theorem fderiv_time (hg : ContDiff ℝ 1 (uncurry g)) (t : ℝ) (x : (Fin D → ℝ)) :
    fderiv ℝ (fun s => g s x) t =
      (fderiv ℝ (uncurry g) (t, x)).comp (ContinuousLinearMap.inl ℝ ℝ (Fin D → ℝ)) := by
  have hd : HasFDerivAt (uncurry g) (fderiv ℝ (uncurry g) (t, x)) (t, x) :=
    ((hg.differentiable one_ne_zero) (t, x)).hasFDerivAt
  exact (hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).fderiv

/-- If `g` is `C¹` and vanishes outside a compact set `K` at all times, then
`d/dt ∫ g(t,·) = ∫ ∂_t g(t,·)`. -/
theorem hasDerivAt_integral {K : Set (Fin D → ℝ)} (hK : IsCompact K) (hg : ContDiff ℝ 1 (uncurry g))
    (hsupp : ∀ t x, x ∉ K → g t x = 0) (t₀ : ℝ) :
    HasDerivAt (fun t => ∫ x, g t x) (∫ x, deriv (fun t => g t x) t₀) t₀ := by
  have hK' : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hF := hasFDerivAt_integral_of_contDiffOn (μ := volume) (𝕜 := ℝ) (f := g) (x₀ := t₀)
    (u := Set.univ) Filter.univ_mem hK hK' subset_rfl hg.contDiffOn
  have h1 : (fun t => ∫ x, g t x) = fun t => ∫ x in K, g t x := by
    funext t
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp t)).symm
  rw [h1]
  have hcontL : Continuous fun x : (Fin D → ℝ) => fderiv ℝ (fun s => g s x) t₀ := by
    simp only [fderiv_time hg]
    exact ((hg.continuous_fderiv one_ne_zero).comp (Continuous.prodMk continuous_const
      continuous_id)).clm_comp continuous_const
  have hint : IntegrableOn (fun x : (Fin D → ℝ) => fderiv ℝ (fun s => g s x) t₀) K :=
    hcontL.continuousOn.integrableOn_compact hK
  have h2 := hF.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint] at h2
  have h3 : ∀ x, fderiv ℝ (fun s => g s x) t₀ 1 = deriv (fun s => g s x) t₀ := by
    intro x; rfl
  simp only [h3] at h2
  have h4 : ∀ x, x ∉ K → deriv (fun s => g s x) t₀ = 0 := by
    intro x hx
    have : (fun s => g s x) = fun _ => 0 := funext fun s => hsupp s x hx
    rw [this, deriv_const]
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero h4] at h2

end Time

/-! ## The moment laws and Newton's law -/

section Laws

variable (K : Set (Fin D → ℝ)) (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
  (S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (f : ℝ → (Fin D → ℝ) → Fin D → ℝ)

/-- A localized source: `C¹` densities supported in a fixed compact set `K`, obeying
the conservation law with external force density `f`. -/
structure LocalizedSource : Prop where
  compact : IsCompact K
  ρ_smooth : ContDiff ℝ 1 (uncurry ρ)
  P_smooth : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i)
  S_smooth : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i)
  ρ_supp : ∀ t x, x ∉ K → ρ t x = 0
  P_supp : ∀ t x i, x ∉ K → P t x i = 0
  S_supp : ∀ t x j i, x ∉ K → S t x j i = 0
  f_supp : ∀ t x i, x ∉ K → f t x i = 0
  /-- `∂_u J^{uu} + ∂_j J^{ju} = 0`. -/
  cons_u : ∀ t x, deriv (fun s => ρ s x) t + ∑ j, fderiv ℝ (fun y => P t y j) x (e j) = 0
  /-- `∂_u J^{ui} + ∂_j J^{ji} = f^i`. -/
  cons_i : ∀ t x i,
    deriv (fun s => P s x i) t + ∑ j, fderiv ℝ (fun y => S t y j i) x (e j) = f t x i

variable {K ρ P S f}

theorem slice_smooth {h : ℝ × (Fin D → ℝ) → ℝ} (hh : ContDiff ℝ 1 h) (t : ℝ) :
    ContDiff ℝ 1 (fun y : (Fin D → ℝ) => h (t, y)) :=
  hh.comp (contDiff_const.prodMk contDiff_id)

/-- **The monopole is conserved.** -/
theorem monopole_const (src : LocalizedSource K ρ P S f) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, ρ s x) 0 t := by
  have h := hasDerivAt_integral src.compact src.ρ_smooth src.ρ_supp t
  have hd : ∀ x, deriv (fun s => ρ s x) t = - ∑ j, fderiv ℝ (fun y => P t y j) x (e j) := by
    intro x; linarith [src.cons_u t x]
  simp only [hd] at h
  rw [integral_neg, integral_finsetSum] at h
  · have hz : ∀ j ∈ Finset.univ, ∫ x, fderiv ℝ (fun y => P t y j) x (e j) = 0 := by
      intro j _
      exact integral_fderiv_eq_zero (slice_smooth (src.P_smooth j) t)
        (HasCompactSupport.intro src.compact (fun x hx => src.P_supp t x j hx)) (e j)
    rwa [Finset.sum_eq_zero hz, neg_zero] at h
  · intro j _
    exact ((slice_smooth (src.P_smooth j) t).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((HasCompactSupport.intro src.compact (fun x hx => src.P_supp t x j hx)).fderiv_apply (𝕜 := ℝ) (e j))

/-- **First moment law** `d/dt ∫ x^i J^{uu} = ∫ J^{iu}`. -/
theorem first_moment (src : LocalizedSource K ρ P S f) (i : Fin D) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, x i * ρ s x) (∫ x, P t x i) t := by
  have hsm : ContDiff ℝ 1 (uncurry fun s (x : (Fin D → ℝ)) => x i * ρ s x) := by
    have : (uncurry fun s (x : (Fin D → ℝ)) => x i * ρ s x) = fun p : ℝ × (Fin D → ℝ) => p.2 i * uncurry ρ p := rfl
    rw [this]
    have := src.ρ_smooth
    fun_prop
  have h := hasDerivAt_integral src.compact hsm
    (fun s x hx => by simp [src.ρ_supp s x hx]) t
  have hd : ∀ x : (Fin D → ℝ), deriv (fun s => x i * ρ s x) t =
      - ∑ j, x i * fderiv ℝ (fun y => P t y j) x (e j) := by
    intro x
    have hdiff : DifferentiableAt ℝ (fun s => ρ s x) t := by
      have := (src.ρ_smooth.differentiable one_ne_zero).comp (differentiable_id.prodMk
        (differentiable_const x))
      exact this t
    rw [deriv_const_mul _ hdiff, ← Finset.mul_sum]
    have := src.cons_u t x
    linarith [this, show x i * deriv (fun s => ρ s x) t =
      x i * (- ∑ j, fderiv ℝ (fun y => P t y j) x (e j)) by congr 1; linarith]
  simp only [hd] at h
  have hint : ∀ j ∈ Finset.univ, Integrable fun x : (Fin D → ℝ) => x i * fderiv ℝ (fun y => P t y j) x (e j) := by
    intro j _
    have hc := HasCompactSupport.intro src.compact (fun x hx => src.P_supp t x j hx)
    exact ((continuous_apply i).mul ((slice_smooth (src.P_smooth j) t).continuous_fderiv one_ne_zero
      |>.clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (e j)).mul_left
  rw [integral_neg, integral_finsetSum _ hint] at h
  have hj : ∀ j ∈ Finset.univ, ∫ x, x i * fderiv ℝ (fun y => P t y j) x (e j) =
      - (e j i) * ∫ x, P t x j := by
    intro j _
    exact integral_coord_mul_fderiv (slice_smooth (src.P_smooth j) t)
      (HasCompactSupport.intro src.compact (fun x hx => src.P_supp t x j hx)) i j
  rw [Finset.sum_congr rfl hj] at h
  have hsum : - ∑ j, - (e j i) * ∫ x, P t x j = ∫ x, P t x i := by
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, e, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rwa [hsum] at h

/-- **Momentum law** `d/dt ∫ J^{ui} = ∫ f^i = F^i`. -/
theorem momentum_law (src : LocalizedSource K ρ P S f) (i : Fin D) (t : ℝ)
    (hf : Integrable fun x => f t x i) :
    HasDerivAt (fun s => ∫ x, P s x i) (∫ x, f t x i) t := by
  have h := hasDerivAt_integral (g := fun s y => P s y i) src.compact (src.P_smooth i)
    (fun s x hx => src.P_supp s x i hx) t
  have hd : ∀ x, deriv (fun s => P s x i) t =
      f t x i - ∑ j, fderiv ℝ (fun y => S t y j i) x (e j) := by
    intro x; linarith [src.cons_i t x i]
  simp only [hd] at h
  have hint : ∀ j ∈ Finset.univ, Integrable fun x : (Fin D → ℝ) => fderiv ℝ (fun y => S t y j i) x (e j) := by
    intro j _
    exact ((slice_smooth (src.S_smooth j i) t).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((HasCompactSupport.intro src.compact (fun x hx => src.S_supp t x j i hx)).fderiv_apply (𝕜 := ℝ) (e j))
  rw [integral_sub hf (integrable_finsetSum _ hint), integral_finsetSum _ hint] at h
  have hz : ∀ j ∈ Finset.univ, ∫ x, fderiv ℝ (fun y => S t y j i) x (e j) = 0 := by
    intro j _
    exact integral_fderiv_eq_zero (slice_smooth (src.S_smooth j i) t)
      (HasCompactSupport.intro src.compact (fun x hx => src.S_supp t x j i hx)) (e j)
  rwa [Finset.sum_eq_zero hz, sub_zero] at h

/-- **Corollary 7.5 from the conservation law.** For a localized source with
monopole `Q₀ ≠ 0`, the centre `X^i = Q₀⁻¹ ∫ x^i J^{uu}` obeys `Q₀ Ẍ^i = F^i` with
`F^i = ∫ f^i`. -/
theorem newton (src : LocalizedSource K ρ P S f) (i : Fin D)
    (hf : ∀ t, Integrable fun x => f t x i) (t₀ : ℝ) (hQ : ∫ x, ρ t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * ρ r x) / ∫ x, ρ t₀ x) s)
      ((∫ x, f t₀ x i) / ∫ x, ρ t₀ x) t₀ ∧
    (∫ x, ρ t₀ x) * ((∫ x, f t₀ x i) / ∫ x, ρ t₀ x) = ∫ x, f t₀ x i :=
  QEG.Newton.inertia _ hQ _ (fun t => ∫ x, P t x i) (fun t => ∫ x, f t x i)
    (fun t => first_moment src i t) (fun t => momentum_law src i t (hf t)) t₀

/-- The monopole that divides is the same at every time. -/
theorem monopole_eq (src : LocalizedSource K ρ P S f) (t₁ t₂ : ℝ) :
    ∫ x, ρ t₁ x = ∫ x, ρ t₂ x := by
  have h : ∀ t, HasDerivAt (fun s => ∫ x, ρ s x) 0 t := monopole_const src
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt)
    (fun t => (h t).deriv) t₁ t₂

/-- **Corollary 7.6 from the conservation law (free fall).** If the external field is
uniform over the source, the force density is `f^i = (1/2) J^{uu} ∂^iφ` with
`∂^iφ = a^i` constant, and the centre accelerates as `Ẍ^i = a^i / 2`, independently
of the monopole `Q₀`. -/
theorem free_fall (src : LocalizedSource K ρ P S f) (i : Fin D) (a : Fin D → ℝ)
    (hfa : ∀ t x, f t x i = (1 / 2) * ρ t x * a i) (t₀ : ℝ) (hQ : ∫ x, ρ t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * ρ r x) / ∫ x, ρ t₀ x) s)
      ((1 / 2) * a i) t₀ := by
  have hρint : ∀ t, Integrable fun x => ρ t x := fun t =>
    (slice_smooth src.ρ_smooth t).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro src.compact (fun x hx => src.ρ_supp t x hx))
  have hf : ∀ t, Integrable fun x => f t x i := by
    intro t
    simp only [hfa]
    exact ((hρint t).const_mul (1 / 2)).mul_const (a i)
  have h := (newton src i hf t₀ hQ).1
  have hF : (∫ x, f t₀ x i) / ∫ x, ρ t₀ x = (1 / 2) * a i := by
    simp only [hfa]
    rw [integral_mul_const, integral_const_mul]
    field_simp
  rwa [hF] at h

end Laws

end QEG.Moments
