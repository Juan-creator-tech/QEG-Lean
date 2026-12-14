module

public import QEG.FPGeneral

@[expose] public section

/-!
# Dynamic conservation from relabelling invariance

* `conservation_general`: the conservation theorem on any finite-dimensional real space
  with an additive Haar volume and any family of directions `v_μ`.
* `pd_time`, `pd_space`: on spacetime `ℝ × ℝ^D`, the derivative along `(1, 0)` is
  `∂_t` and along `(0, e_j)` is `∂_j`.
* `localizedSource_of_relabelling`: a free localized source (`J^{uu} = ρ`,
  `J^{iu} = J^{ui} = P^i`, `J^{ij} = S^{ij}`) whose coupling is invariant under every
  spacetime relabelling obeys both conservation laws of Corollary 7.5,
  `∂_t ρ + ∂_j P^j = 0` and `∂_t P^i + ∂_j S^{ji} = 0`: it is a `LocalizedSource` with
  `f = 0`, derived rather than assumed.
-/

namespace QEG.Conservation

open MeasureTheory QEG.Moments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Conservation from relabelling invariance, general version.** -/
theorem conservation_general (v : ι → E) (J : E → ι → ι → ℝ)
    (hJ : ∀ μ ν, ContDiff ℝ 1 (fun x => J x μ ν)) (hsym : ∀ x μ ν, J x μ ν = J x ν μ)
    (hinv : ∀ ξ : E → ι → ℝ, (∀ ν, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ξ x ν)) →
      (∀ ν, HasCompactSupport (fun x => ξ x ν)) →
      ∫ x, ∑ μ, ∑ ν, J x μ ν * (fderiv ℝ (fun y => ξ y ν) x (v μ) +
        fderiv ℝ (fun y => ξ y μ) x (v ν)) = 0)
    (x : E) (ν : ι) :
    ∑ μ, fderiv ℝ (fun y => J y μ ν) x (v μ) = 0 := by
  classical
  set divJ : E → ℝ := fun x => ∑ μ, fderiv ℝ (fun y => J y μ ν) x (v μ)
  have hcont_d : ∀ μ, Continuous fun x => fderiv ℝ (fun y => J y μ ν) x (v μ) := fun μ =>
    ((hJ μ ν).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcont : Continuous divJ := continuous_finsetSum _ fun μ _ => hcont_d μ
  -- for every test function φ, ∫ φ divJ = 0
  have htest : ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ x, φ x • divJ x = 0 := by
    intro φ hφ hφc
    let ξ : E → ι → ℝ := fun y ν' => if ν' = ν then φ y else 0
    have hξd : ∀ ν', ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ξ y ν') := by
      intro ν'; by_cases h : ν' = ν
      · simp only [ξ, h, if_true]; exact hφ
      · simp only [ξ, h, if_false]; exact contDiff_const
    have hξc : ∀ ν', HasCompactSupport (fun y => ξ y ν') := by
      intro ν'; by_cases h : ν' = ν
      · simp only [ξ, h, if_true]; exact hφc
      · simp only [ξ, h, if_false]; exact HasCompactSupport.zero
    have h0 := hinv ξ hξd hξc
    -- the integrand is `2 Σ_μ J^{μν} ∂_μ φ`
    have hint : ∀ y, (∑ μ, ∑ ν', J y μ ν' * (fderiv ℝ (fun z => ξ z ν') y (v μ) +
        fderiv ℝ (fun z => ξ z μ) y (v ν'))) =
        2 * ∑ μ, J y μ ν * fderiv ℝ φ y (v μ) := by
      intro y
      have hfz : ∀ ν', fderiv ℝ (fun z => ξ z ν') y = if ν' = ν then fderiv ℝ φ y else 0 := by
        intro ν'; by_cases h : ν' = ν
        · simp [ξ, h]
        · simp [ξ, h]
      simp only [hfz]
      simp only [mul_add, Finset.sum_add_distrib]
      have e1 : ∀ μ, (∑ ν', J y μ ν' * (if ν' = ν then fderiv ℝ φ y else 0) (v μ)) =
          J y μ ν * fderiv ℝ φ y (v μ) := by
        intro μ; rw [Finset.sum_eq_single ν]; · simp
        · intro b _ hb; simp [hb]
        · simp
      have e2 : (∑ μ, ∑ ν', J y μ ν' * (if μ = ν then fderiv ℝ φ y else 0) (v ν')) =
          ∑ ν', J y ν ν' * fderiv ℝ φ y (v ν') := by
        rw [Finset.sum_eq_single ν]; · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [Finset.sum_congr rfl (fun μ _ => e1 μ), e2]
      rw [two_mul]; congr 1
      apply Finset.sum_congr rfl; intro μ _; rw [hsym]
    simp only [hint] at h0
    rw [integral_const_mul] at h0
    have h1 : ∫ y, ∑ μ, J y μ ν * fderiv ℝ φ y (v μ) = 0 := by linarith
    have hφcont : Continuous fun y => φ y := hφ.continuous
    have hint2 : ∀ μ ∈ Finset.univ, Integrable fun y => J y μ ν * fderiv ℝ φ y (v μ) := by
      intro μ _
      exact ((hJ μ ν).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
        continuous_const)).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) (v μ)).mul_left
    rw [integral_finsetSum _ hint2] at h1
    -- integrate by parts each term
    have hibp : ∀ μ, ∫ y, J y μ ν * fderiv ℝ φ y (v μ) =
        -∫ y, fderiv ℝ (fun z => J z μ ν) y (v μ) * φ y := by
      intro μ
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · exact ((hcont_d μ).mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
      · exact ((hJ μ ν).continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply
          continuous_const)).integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) (v μ)).mul_left
      · exact ((hJ μ ν).continuous.mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
      · exact fun y _ => ((hJ μ ν).differentiable one_ne_zero) y
      · exact fun y _ => (hφ.differentiable (by simp)) y
    rw [Finset.sum_congr rfl (fun μ _ => hibp μ), Finset.sum_neg_distrib] at h1
    have hint3 : ∀ μ ∈ Finset.univ, Integrable fun y => fderiv ℝ (fun z => J z μ ν) y (v μ) * φ y :=
      fun μ _ => ((hcont_d μ).mul hφcont).integrable_of_hasCompactSupport hφc.mul_left
    rw [← integral_finsetSum _ hint3] at h1
    have : ∫ y, φ y • divJ y = ∫ y, ∑ μ, fderiv ℝ (fun z => J z μ ν) y (v μ) * φ y := by
      congr 1; funext y; simp only [divJ, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro μ _; ring
    rw [this]; linarith
  have hae : ∀ᵐ y ∂(volume : Measure E), divJ y = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont.locallyIntegrable htest
  have hfun : divJ = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq volume hcont continuous_const).mp hae
  exact congrFun hfun x


end QEG.Conservation

namespace QEG.Conservation

open MeasureTheory QEG.Moments Function

variable {D : ℕ}

/-- Spacetime directions: `none` is the history direction `(1, 0)`, `some j` is `(0, e_j)`. -/
def stDir : Option (Fin D) → ℝ × (Fin D → ℝ)
  | none => (1, 0)
  | some j => (0, e j)

/-- The derivative along `(1, 0)` is the time derivative. -/
theorem pd_time {g : ℝ × (Fin D → ℝ) → ℝ} (hg : Differentiable ℝ g) (t : ℝ) (x : Fin D → ℝ) :
    fderiv ℝ g (t, x) (1, 0) = deriv (fun s => g (s, x)) t := by
  have hd : HasFDerivAt g (fderiv ℝ g (t, x)) (t, x) := (hg (t, x)).hasFDerivAt
  have hc := hd.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
  rw [show (fun s => g (s, x)) = g ∘ (fun s => (s, x)) from rfl, hc.hasDerivAt.deriv]
  simp

/-- The derivative along `(0, w)` is the spatial derivative along `w`. -/
theorem pd_space {g : ℝ × (Fin D → ℝ) → ℝ} (hg : Differentiable ℝ g) (t : ℝ) (x w : Fin D → ℝ) :
    fderiv ℝ g (t, x) (0, w) = fderiv ℝ (fun y => g (t, y)) x w := by
  have hd : HasFDerivAt g (fderiv ℝ g (t, x)) (t, x) := (hg (t, x)).hasFDerivAt
  have hc := hd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  rw [show (fun y => g (t, y)) = g ∘ (fun y => (t, y)) from rfl, hc.fderiv]
  simp

instance spacetimeHaar : (volume : Measure (ℝ × (Fin D → ℝ))).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _

/-- The spacetime source assembled from `J^{uu} = ρ`, `J^{iu} = J^{ui} = P^i`,
`J^{ij} = S^{ij}`. -/
def stSource (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
    (S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ) :
    ℝ × (Fin D → ℝ) → Option (Fin D) → Option (Fin D) → ℝ
  | p, none, none => ρ p.1 p.2
  | p, none, some i => P p.1 p.2 i
  | p, some i, none => P p.1 p.2 i
  | p, some j, some i => S p.1 p.2 j i

/-- **Both conservation laws of a free localized source follow from relabelling
invariance of its coupling.** -/
theorem localizedSource_of_relabelling {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
    (S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j)
    (hρs : ∀ t x, x ∉ K → ρ t x = 0) (hPs : ∀ t x i, x ∉ K → P t x i = 0)
    (hSs : ∀ t x j i, x ∉ K → S t x j i = 0)
    (hinv : ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ ν, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p ν)) →
      (∀ ν, HasCompactSupport (fun p => ξ p ν)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * (fderiv ℝ (fun q => ξ q ν) p (stDir μ) +
        fderiv ℝ (fun q => ξ q μ) p (stDir ν)) = 0) :
    LocalizedSource K ρ P S (fun _ _ _ => 0) := by
  have hJ : ∀ μ ν, ContDiff ℝ 1 (fun p => stSource ρ P S p μ ν) := by
    intro μ ν
    rcases μ with _ | j <;> rcases ν with _ | i
    · exact hρ
    · exact hP i
    · exact hP j
    · exact hS j i
  have hsym : ∀ p μ ν, stSource ρ P S p μ ν = stSource ρ P S p ν μ := by
    intro p μ ν
    rcases μ with _ | j <;> rcases ν with _ | i <;> simp [stSource, hSsym]
  have hcons := conservation_general stDir (stSource ρ P S) hJ hsym hinv
  have hdiff : ∀ μ ν, Differentiable ℝ (fun p => stSource ρ P S p μ ν) :=
    fun μ ν => (hJ μ ν).differentiable one_ne_zero
  refine ⟨hK, hρ, hP, hS, hρs, hPs, hSs, fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro t x
    have h := hcons (t, x) none
    simp only [Fintype.sum_option] at h
    rw [show stDir (none : Option (Fin D)) = ((1 : ℝ), (0 : Fin D → ℝ)) from rfl,
      pd_time (hdiff none none) t x] at h
    have hsp : ∀ j, fderiv ℝ (fun p => stSource ρ P S p (some j) none) (t, x) (stDir (some j)) =
        fderiv ℝ (fun y => P t y j) x (e j) := by
      intro j
      rw [show stDir (some j) = ((0 : ℝ), e j) from rfl, pd_space (hdiff (some j) none) t x]
      rfl
    simp only [hsp] at h
    exact h
  · intro t x i
    have h := hcons (t, x) (some i)
    simp only [Fintype.sum_option] at h
    rw [show stDir (none : Option (Fin D)) = ((1 : ℝ), (0 : Fin D → ℝ)) from rfl,
      pd_time (hdiff none (some i)) t x] at h
    have hsp : ∀ j, fderiv ℝ (fun p => stSource ρ P S p (some j) (some i)) (t, x) (stDir (some j)) =
        fderiv ℝ (fun y => S t y j i) x (e j) := by
      intro j
      rw [show stDir (some j) = ((0 : ℝ), e j) from rfl, pd_space (hdiff (some j) (some i)) t x]
      rfl
    simp only [hsp] at h
    exact h

/-- **Inertia of a free source, with conservation derived.** If the coupling of a free
localized source is invariant under every relabelling, its centre moves uniformly:
`Ẍ = 0`. -/
theorem free_inertia {K : Set (Fin D → ℝ)} {ρ : ℝ → (Fin D → ℝ) → ℝ}
    {P : ℝ → (Fin D → ℝ) → Fin D → ℝ} {S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ}
    (src : LocalizedSource K ρ P S (fun _ _ _ => 0)) (i : Fin D) (t₀ : ℝ)
    (hQ : ∫ x, ρ t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * ρ r x) / ∫ x, ρ t₀ x) s) 0 t₀ := by
  have h := (newton src i (fun _ => integrable_zero _ _ _) t₀ hQ).1
  simpa using h

end QEG.Conservation
