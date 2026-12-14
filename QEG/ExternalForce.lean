module

public import QEG.Coupling

@[expose] public section

/-!
# QEG, Paper I, Corollaries 7.5–7.6: the external force from relabelling invariance

In a background metric `g`, relabellings act by the Lie derivative
`(L_ξ g)_{μν} = ξ^λ ∂_λ g_{μν} + g_{λν} ∂_μ ξ^λ + g_{μλ} ∂_ν ξ^λ`.

* `covariant_conservation`: if the coupling `∫ J^{μν} (L_ξ g)_{μν}` of a `C¹` symmetric
  source vanishes for every compactly supported smooth `ξ`, then
  `∂_μ (J^{μν} g_{νλ}) - ½ J^{μν} ∂_λ g_{μν} = 0` everywhere (exact).
* `newtonian_force`: in a static Newtonian field (`g = η + φ du²`, `η = diag(-1, 1, …)`)
  the spatial components give exactly `∂_t P^i + ∂_j S^{ji} = ½ ρ ∂_i φ`, the force
  density of Corollary 7.6, and the history component gives
  `(φ - 1)(∂_t ρ + ∂_j P^j) + P^j ∂_j φ = 0`, the free law up to the product of the
  field and the momentum density.
-/

namespace QEG.Conservation

open MeasureTheory QEG.Moments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Lie derivative of the metric along `ξ`, in coordinates `v`. -/
noncomputable def lieMetric (v : ι → E) (g : E → ι → ι → ℝ) (ξ : E → ι → ℝ) (x : E) (μ ν : ι) : ℝ :=
  ∑ l, (ξ x l * fderiv ℝ (fun y => g y μ ν) x (v l) +
    g x l ν * fderiv ℝ (fun y => ξ y l) x (v μ) + g x μ l * fderiv ℝ (fun y => ξ y l) x (v ν))

/-- **Covariant conservation from relabelling invariance.** -/
theorem covariant_conservation (v : ι → E) (J g : E → ι → ι → ℝ)
    (hJ : ∀ μ ν, ContDiff ℝ 1 (fun x => J x μ ν)) (hg : ∀ μ ν, ContDiff ℝ 1 (fun x => g x μ ν))
    (hJs : ∀ x μ ν, J x μ ν = J x ν μ) (hgs : ∀ x μ ν, g x μ ν = g x ν μ)
    (hinv : ∀ ξ : E → ι → ℝ, (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ξ x l)) →
      (∀ l, HasCompactSupport (fun x => ξ x l)) →
      ∫ x, ∑ μ, ∑ ν, J x μ ν * lieMetric v g ξ x μ ν = 0)
    (x : E) (lam : ι) :
    ∑ μ, fderiv ℝ (fun y => ∑ ν, J y μ ν * g y ν lam) x (v μ) -
      (1 / 2) * ∑ μ, ∑ ν, J x μ ν * fderiv ℝ (fun y => g y μ ν) x (v lam) = 0 := by
  classical
  -- `T^μ_λ = J^{μν} g_{νλ}` and the residual `R = ∂_μ T^μ_λ - ½ J ∂_λ g`
  set T : ι → E → ℝ := fun μ y => ∑ ν, J y μ ν * g y ν lam
  have hT : ∀ μ, ContDiff ℝ 1 (T μ) := fun μ =>
    ContDiff.sum fun ν _ => (hJ μ ν).mul (hg ν lam)
  have hcT : ∀ μ, Continuous fun y => fderiv ℝ (T μ) y (v μ) := fun μ =>
    ((hT μ).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcg : ∀ μ ν, Continuous fun y => fderiv ℝ (fun z => g z μ ν) y (v lam) := fun μ ν =>
    ((hg μ ν).continuous_fderiv one_ne_zero).clm_apply continuous_const
  set R : E → ℝ := fun y => ∑ μ, fderiv ℝ (T μ) y (v μ) -
    (1 / 2) * ∑ μ, ∑ ν, J y μ ν * fderiv ℝ (fun z => g z μ ν) y (v lam)
  have hRc : Continuous R := by
    apply Continuous.sub (continuous_finsetSum _ fun μ _ => hcT μ)
    exact continuous_const.mul (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
      (hJ μ ν).continuous.mul (hcg μ ν))
  have htest : ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ y, φ y • R y = 0 := by
    intro φ hφ hφc
    let ξ : E → ι → ℝ := fun y l => if l = lam then φ y else 0
    have hξd : ∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ξ y l) := by
      intro l; by_cases h : l = lam
      · simp only [ξ, h, if_true]; exact hφ
      · simp only [ξ, h, if_false]; exact contDiff_const
    have hξc : ∀ l, HasCompactSupport (fun y => ξ y l) := by
      intro l; by_cases h : l = lam
      · simp only [ξ, h, if_true]; exact hφc
      · simp only [ξ, h, if_false]; exact HasCompactSupport.zero
    have h0 := hinv ξ hξd hξc
    have hφcont : Continuous φ := hφ.continuous
    have hdφ : ∀ w, Continuous fun y => fderiv ℝ φ y w := fun w =>
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    -- the integrand is `φ J ∂_λ g + 2 Σ_μ T^μ ∂_μ φ`
    have hint : ∀ y, (∑ μ, ∑ ν, J y μ ν * lieMetric v g ξ y μ ν) =
        φ y * (∑ μ, ∑ ν, J y μ ν * fderiv ℝ (fun z => g z μ ν) y (v lam)) +
          2 * ∑ μ, T μ y * fderiv ℝ φ y (v μ) := by
      intro y
      have hfz : ∀ l, fderiv ℝ (fun z => ξ z l) y = if l = lam then fderiv ℝ φ y else 0 := by
        intro l; by_cases h : l = lam
        · simp [ξ, h]
        · simp [ξ, h]
      unfold lieMetric
      simp only [hfz, ξ]
      simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      have a1 : ∀ μ ν, (∑ l, J y μ ν * ((if l = lam then φ y else 0) *
          fderiv ℝ (fun z => g z μ ν) y (v l))) = J y μ ν * (φ y * fderiv ℝ (fun z => g z μ ν) y (v lam)) := by
        intro μ ν; rw [Finset.sum_eq_single lam]; · simp
        · intro b _ hb; simp [hb]
        · simp
      have a2 : ∀ μ ν, (∑ l, J y μ ν * (g y l ν * (if l = lam then fderiv ℝ φ y else 0) (v μ))) =
          J y μ ν * (g y lam ν * fderiv ℝ φ y (v μ)) := by
        intro μ ν; rw [Finset.sum_eq_single lam]; · simp
        · intro b _ hb; simp [hb]
        · simp
      have a3 : ∀ μ ν, (∑ l, J y μ ν * (g y μ l * (if l = lam then fderiv ℝ φ y else 0) (v ν))) =
          J y μ ν * (g y μ lam * fderiv ℝ φ y (v ν)) := by
        intro μ ν; rw [Finset.sum_eq_single lam]; · simp
        · intro b _ hb; simp [hb]
        · simp
      simp only [a1, a2, a3]
      have hswap : (∑ μ, ∑ ν, J y μ ν * (g y μ lam * fderiv ℝ φ y (v ν))) =
          ∑ μ, ∑ ν, J y μ ν * (g y ν lam * fderiv ℝ φ y (v μ)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro ν _
        rw [hJs y ν μ]
      rw [hswap]
      simp only [T, Finset.sum_mul, Finset.mul_sum]
      have e2 : (∑ μ, ∑ ν, J y μ ν * (g y lam ν * fderiv ℝ φ y (v μ))) =
          ∑ μ, ∑ ν, J y μ ν * (g y ν lam * fderiv ℝ φ y (v μ)) := by
        apply Finset.sum_congr rfl; intro μ _; apply Finset.sum_congr rfl; intro ν _
        rw [hgs y lam ν]
      rw [e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro μ _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro ν _
      ring
    simp only [hint] at h0
    -- integrability
    have iA : Integrable fun y => φ y * (∑ μ, ∑ ν, J y μ ν * fderiv ℝ (fun z => g z μ ν) y (v lam)) :=
      (hφcont.mul (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
        (hJ μ ν).continuous.mul (hcg μ ν))).integrable_of_hasCompactSupport hφc.mul_right
    have iB : ∀ μ ∈ Finset.univ, Integrable fun y => T μ y * fderiv ℝ φ y (v μ) := fun μ _ =>
      ((hT μ).continuous.mul (hdφ (v μ))).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) (v μ)).mul_left
    rw [integral_add iA ((integrable_finsetSum _ iB).const_mul 2), integral_const_mul,
      integral_finsetSum _ iB] at h0
    have hibp : ∀ μ, ∫ y, T μ y * fderiv ℝ φ y (v μ) = -∫ y, fderiv ℝ (T μ) y (v μ) * φ y := by
      intro μ
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · exact ((hcT μ).mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
      · exact ((hT μ).continuous.mul (hdφ (v μ))).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) (v μ)).mul_left
      · exact ((hT μ).continuous.mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
      · exact fun y _ => ((hT μ).differentiable one_ne_zero) y
      · exact fun y _ => (hφ.differentiable (by simp)) y
    rw [Finset.sum_congr rfl (fun μ _ => hibp μ), Finset.sum_neg_distrib] at h0
    have iC : ∀ μ ∈ Finset.univ, Integrable fun y => fderiv ℝ (T μ) y (v μ) * φ y := fun μ _ =>
      ((hcT μ).mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
    rw [← integral_finsetSum _ iC] at h0
    have hR : ∫ y, φ y • R y = (∫ y, φ y * (∑ μ, ∑ ν, J y μ ν * fderiv ℝ (fun z => g z μ ν) y (v lam))) *
        (-(1 / 2)) + ∫ y, ∑ μ, fderiv ℝ (T μ) y (v μ) * φ y := by
      rw [← integral_mul_const, ← integral_add (iA.mul_const _) (integrable_finsetSum _ iC)]
      congr 1; funext y
      simp only [R, smul_eq_mul]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, add_comm]
      congr 1
      · rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro μ _
        ring
      · apply Finset.sum_congr rfl; intro μ _; ring
    rw [hR]
    linarith
  have hae : ∀ᵐ y ∂(volume : Measure E), R y = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hRc.locallyIntegrable htest
  have hfun : R = fun _ => 0 := (Continuous.ae_eq_iff_eq volume hRc continuous_const).mp hae
  exact congrFun hfun x

end QEG.Conservation

namespace QEG.Conservation

open MeasureTheory QEG.Moments Function

variable {D : ℕ}

/-- The static Newtonian metric `g = η + φ du²`, `η = diag(-1, 1, …, 1)`. -/
def newtonMetric (φ : (Fin D → ℝ) → ℝ) : ℝ × (Fin D → ℝ) → Option (Fin D) → Option (Fin D) → ℝ
  | p, none, none => -1 + φ p.2
  | _, some i, some j => if i = j then 1 else 0
  | _, _, _ => 0

/-- **The external force from relabelling invariance (Corollaries 7.5–7.6).** In the
static Newtonian field, the spatial components of covariant conservation are exactly
`∂_t P^i + ∂_j S^{ji} = ½ ρ ∂_i φ`, and the history component is
`(φ - 1)(∂_t ρ + ∂_j P^j) + P^j ∂_j φ = 0`. -/
theorem newtonian_force (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
    (S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (φ : (Fin D → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hinv : ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * lieMetric stDir (newtonMetric φ) ξ p μ ν = 0) :
    (∀ t x i, deriv (fun s => P s x i) t + ∑ j, fderiv ℝ (fun y => S t y j i) x (e j) =
      (1 / 2) * ρ t x * fderiv ℝ φ x (e i)) ∧
    (∀ t x, (φ x - 1) * (deriv (fun s => ρ s x) t + ∑ j, fderiv ℝ (fun y => P t y j) x (e j)) +
      ∑ j, P t x j * fderiv ℝ φ x (e j) = 0) := by
  have hJ : ∀ μ ν, ContDiff ℝ 1 (fun p => stSource ρ P S p μ ν) := by
    intro μ ν
    rcases μ with _ | j <;> rcases ν with _ | i
    · exact hρ
    · exact hP i
    · exact hP j
    · exact hS j i
  have hJs : ∀ p μ ν, stSource ρ P S p μ ν = stSource ρ P S p ν μ := by
    intro p μ ν
    rcases μ with _ | j <;> rcases ν with _ | i <;> simp [stSource, hSsym]
  have hφs : ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => φ p.2) := hφ.comp contDiff_snd
  have hg : ∀ μ ν, ContDiff ℝ 1 (fun p => newtonMetric φ p μ ν) := by
    intro μ ν
    rcases μ with _ | j <;> rcases ν with _ | i
    · exact contDiff_const.add hφs
    · exact contDiff_const
    · exact contDiff_const
    · simp only [newtonMetric]; exact contDiff_const
  have hgs : ∀ p μ ν, newtonMetric φ p μ ν = newtonMetric φ p ν μ := by
    intro p μ ν
    rcases μ with _ | j <;> rcases ν with _ | i <;> simp [newtonMetric, eq_comm]
  have hcov := covariant_conservation stDir (stSource ρ P S) (newtonMetric φ) hJ hg hJs hgs hinv
  have hdJ : ∀ μ ν, Differentiable ℝ (fun p => stSource ρ P S p μ ν) :=
    fun μ ν => (hJ μ ν).differentiable one_ne_zero
  -- the derivative of the metric component along each direction
  have hdg_space : ∀ (t : ℝ) (x : Fin D → ℝ) (i : Fin D),
      fderiv ℝ (fun p => newtonMetric φ p none none) (t, x) (stDir (some i)) = fderiv ℝ φ x (e i) := by
    intro t x i
    rw [show stDir (some i) = ((0 : ℝ), e i) from rfl,
      pd_space ((hg none none).differentiable one_ne_zero) t x]
    show fderiv ℝ (fun y => -1 + φ y) x (e i) = _
    rw [fderiv_const_add]
  have hdg_time : ∀ (t : ℝ) (x : Fin D → ℝ),
      fderiv ℝ (fun p => newtonMetric φ p none none) (t, x) (stDir none) = 0 := by
    intro t x
    rw [show stDir (none : Option (Fin D)) = ((1 : ℝ), (0 : Fin D → ℝ)) from rfl,
      pd_time ((hg none none).differentiable one_ne_zero) t x]
    show deriv (fun _ : ℝ => -1 + φ x) t = 0
    simp
  have hdg_other : ∀ (p : ℝ × (Fin D → ℝ)) (μ ν : Option (Fin D)), ¬ (μ = none ∧ ν = none) →
      ∀ w, fderiv ℝ (fun q => newtonMetric φ q μ ν) p w = 0 := by
    intro p μ ν h w
    have : (fun q => newtonMetric φ q μ ν) = fun _ => newtonMetric φ p μ ν := by
      funext q
      rcases μ with _ | j <;> rcases ν with _ | i
      · exact absurd ⟨rfl, rfl⟩ h
      · rfl
      · rfl
      · rfl
    rw [this]; simp
  constructor
  · intro t x i
    have h := hcov (t, x) (some i)
    -- `Σ_ν J^{μν} g_{ν i} = J^{μ i}`
    have hT : ∀ μ, (fun y => ∑ ν, stSource ρ P S y μ ν * newtonMetric φ y ν (some i)) =
        fun y => stSource ρ P S y μ (some i) := by
      intro μ; funext y
      rw [Fintype.sum_option]
      simp [newtonMetric, Finset.sum_ite_eq']
    simp only [hT] at h
    -- the derivative terms of the metric along `e_i`
    have hm : ∀ μ ν, fderiv ℝ (fun q => newtonMetric φ q μ ν) (t, x) (stDir (some i)) =
        if μ = none ∧ ν = none then fderiv ℝ φ x (e i) else 0 := by
      intro μ ν
      by_cases hμν : μ = none ∧ ν = none
      · obtain ⟨rfl, rfl⟩ := hμν; rw [hdg_space]; simp
      · rw [hdg_other (t, x) μ ν hμν]; simp [hμν]
    simp only [hm] at h
    simp only [Fintype.sum_option] at h
    rw [show stDir (none : Option (Fin D)) = ((1 : ℝ), (0 : Fin D → ℝ)) from rfl,
      pd_time (hdJ none (some i)) t x] at h
    have hsp : ∀ j, fderiv ℝ (fun p => stSource ρ P S p (some j) (some i)) (t, x) (stDir (some j)) =
        fderiv ℝ (fun y => S t y j i) x (e j) := by
      intro j
      rw [show stDir (some j) = ((0 : ℝ), e j) from rfl, pd_space (hdJ (some j) (some i)) t x]
      rfl
    simp only [hsp] at h
    simp [stSource] at h
    change deriv (fun s => P s x i) t + ∑ j, fderiv ℝ (fun y => S t y j i) x (e j) - _ = 0 at h
    linarith
  · intro t x
    have h := hcov (t, x) none
    have hT : ∀ μ, (fun y => ∑ ν, stSource ρ P S y μ ν * newtonMetric φ y ν none) =
        fun y => stSource ρ P S y μ none * (-1 + φ y.2) := by
      intro μ; funext y
      rw [Fintype.sum_option]
      simp [newtonMetric]
    simp only [hT] at h
    have hm : ∀ μ ν, fderiv ℝ (fun q => newtonMetric φ q μ ν) (t, x) (stDir none) = 0 := by
      intro μ ν
      by_cases hμν : μ = none ∧ ν = none
      · obtain ⟨rfl, rfl⟩ := hμν; exact hdg_time t x
      · exact hdg_other (t, x) μ ν hμν _
    simp only [hm, mul_zero, Finset.sum_const_zero, sub_zero] at h
    -- product rule
    have hprod : ∀ μ, fderiv ℝ (fun y => stSource ρ P S y μ none * (-1 + φ y.2)) (t, x) (stDir μ) =
        fderiv ℝ (fun y => stSource ρ P S y μ none) (t, x) (stDir μ) * (-1 + φ x) +
          stSource ρ P S (t, x) μ none * fderiv ℝ (fun y => -1 + φ y.2) (t, x) (stDir μ) := by
      intro μ
      have hd2 : DifferentiableAt ℝ (fun y : ℝ × (Fin D → ℝ) => -1 + φ y.2) (t, x) :=
        ((contDiff_const.add hφs).differentiable one_ne_zero) _
      rw [fderiv_fun_mul ((hdJ μ none) (t, x)) hd2]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    simp only [hprod] at h
    simp only [Fintype.sum_option] at h
    have hφ0 : fderiv ℝ (fun y : ℝ × (Fin D → ℝ) => -1 + φ y.2) (t, x) (stDir none) = 0 :=
      hdg_time t x
    have hφj : ∀ j, fderiv ℝ (fun y : ℝ × (Fin D → ℝ) => -1 + φ y.2) (t, x) (stDir (some j)) =
        fderiv ℝ φ x (e j) := fun j => hdg_space t x j
    simp only [hφ0, hφj, mul_zero, add_zero] at h
    rw [show stDir (none : Option (Fin D)) = ((1 : ℝ), (0 : Fin D → ℝ)) from rfl,
      pd_time (hdJ none none) t x] at h
    have hsp : ∀ j, fderiv ℝ (fun p => stSource ρ P S p (some j) none) (t, x) (stDir (some j)) =
        fderiv ℝ (fun y => P t y j) x (e j) := by
      intro j
      rw [show stDir (some j) = ((0 : ℝ), e j) from rfl, pd_space (hdJ (some j) none) t x]
      rfl
    simp only [hsp] at h
    change deriv (fun s => ρ s x) t * (-1 + φ x) +
      ∑ j, (fderiv ℝ (fun y => P t y j) x (e j) * (-1 + φ x) + P t x j * fderiv ℝ φ x (e j)) = 0 at h
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h
    linarith

end QEG.Conservation
