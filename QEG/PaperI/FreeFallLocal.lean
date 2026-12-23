module

public import QEG.PaperI.FreeFall

/-!
# Paper I, Corollary «Inertia and free fall» (l. 3348), with the source localized near the time considered

The moment laws need the source to be spatially compact only in a time interval around the time at which they are
read, not for all times: a source accelerated by a uniform field leaves every fixed compact set. `LocalizedOn I K`
asks the supports in `K` for the times of an open interval `I`; the monopole, first-moment and momentum laws
(`first_moment_on`, `momentum_on`), Newton's law (`newton_on`, (i) of the Corollary) and free fall in the weighted
monopole (`free_fall_on`, (ii)) hold at every time of `I`.

In (ii) the field is its first Taylor polynomial over the source (the supposition of the text: «for a source small
compared with the scale on which `φ_ext` varies»), and the law is exact: `Ẍ^i = ½ a^i − (Σ_j a_j ∫ S^{ji}) / Q₀`. The
correction is the stress of the source, `J^{jk}`, which the text drops «at leading order in the velocity»
(`S^{jk} ∼ ρ v^j v^k`), and the lapse weight `1 − φ` of the monopole, `wρ = ρ + O(h_ext)`, which it drops «at leading
order in `h_ext`»: the leading term `½ a` carries no `Q₀`. The hypothesis `hinv` (covariant conservation of the source
in the external metric) is `hinv_of_relabelling`, from the relabelling invariance of the carrier action.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Function QEG.Moments QEG.Conservation QEG.Principle Filter Topology

variable {D : ℕ}

/-- **Differentiation under the integral with the support compact near the time considered.** -/
theorem hasDerivAt_integral_on {g : ℝ → (Fin D → ℝ) → ℝ} {K : Set (Fin D → ℝ)} (hK : IsCompact K)
    (hg : ContDiff ℝ 1 (uncurry g)) {I : Set ℝ} (hI : IsOpen I) (hsupp : ∀ t ∈ I, ∀ x, x ∉ K → g t x = 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) :
    HasDerivAt (fun t => ∫ x, g t x) (∫ x, deriv (fun t => g t x) t₀) t₀ := by
  have hK' : volume K ≠ ⊤ := hK.measure_lt_top.ne
  have hF := hasFDerivAt_integral_of_contDiffOn (μ := volume) (𝕜 := ℝ) (f := g) (x₀ := t₀)
    (u := Set.univ) Filter.univ_mem hK hK' subset_rfl hg.contDiffOn
  have hev : (fun t => ∫ x in K, g t x) =ᶠ[𝓝 t₀] fun t => ∫ x, g t x := by
    filter_upwards [hI.mem_nhds ht₀] with t ht
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hsupp t ht)
  have hcontL : Continuous fun x : (Fin D → ℝ) => fderiv ℝ (fun s => g s x) t₀ := by
    simp only [fderiv_time hg]
    exact ((hg.continuous_fderiv one_ne_zero).comp (Continuous.prodMk continuous_const
      continuous_id)).clm_comp continuous_const
  have hint : IntegrableOn (fun x : (Fin D → ℝ) => fderiv ℝ (fun s => g s x) t₀) K :=
    hcontL.continuousOn.integrableOn_compact hK
  have h2 := hF.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint] at h2
  have h3 : ∀ x, fderiv ℝ (fun s => g s x) t₀ 1 = deriv (fun s => g s x) t₀ := fun x => rfl
  simp only [h3] at h2
  have h4 : ∀ x, x ∉ K → deriv (fun s => g s x) t₀ = 0 := by
    intro x hx
    have : (fun s => g s x) =ᶠ[𝓝 t₀] fun _ => 0 := by
      filter_upwards [hI.mem_nhds ht₀] with s hs
      exact hsupp s hs x hx
    rw [this.deriv_eq, deriv_const]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h4] at h2
  exact h2.congr_of_eventuallyEq hev.symm

variable (I : Set ℝ) (K : Set (Fin D → ℝ)) (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ)
  (S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (f : ℝ → (Fin D → ℝ) → Fin D → ℝ)

/-- A source localized in `K` for the times of the open interval `I`. -/
structure LocalizedOn : Prop where
  open_I : IsOpen I
  compact : IsCompact K
  ρ_smooth : ContDiff ℝ 1 (uncurry ρ)
  P_smooth : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i)
  S_smooth : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i)
  ρ_supp : ∀ t ∈ I, ∀ x, x ∉ K → ρ t x = 0
  P_supp : ∀ t ∈ I, ∀ x i, x ∉ K → P t x i = 0
  S_supp : ∀ t ∈ I, ∀ x j i, x ∉ K → S t x j i = 0
  cons_u : ∀ t x, deriv (fun s => ρ s x) t + ∑ j, fderiv ℝ (fun y => P t y j) x (e j) = 0
  cons_i : ∀ t x i, deriv (fun s => P s x i) t + ∑ j, fderiv ℝ (fun y => S t y j i) x (e j) = f t x i

variable {I K ρ P S f}

/-- **First moment law** `d/dt ∫ x^i J^{uu} = ∫ J^{iu}` at every time of `I`. -/
theorem first_moment_on (src : LocalizedOn I K ρ P S f) (i : Fin D) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => ∫ x, x i * ρ s x) (∫ x, P t x i) t := by
  have hsm : ContDiff ℝ 1 (uncurry fun s (x : (Fin D → ℝ)) => x i * ρ s x) := by
    have : (uncurry fun s (x : (Fin D → ℝ)) => x i * ρ s x) = fun p : ℝ × (Fin D → ℝ) => p.2 i * uncurry ρ p := rfl
    rw [this]
    have := src.ρ_smooth
    fun_prop
  have h := hasDerivAt_integral_on src.compact hsm src.open_I
    (fun s hs x hx => by simp [src.ρ_supp s hs x hx]) ht
  have hd : ∀ x : (Fin D → ℝ), deriv (fun s => x i * ρ s x) t =
      - ∑ j, x i * fderiv ℝ (fun y => P t y j) x (e j) := by
    intro x
    have hdiff : DifferentiableAt ℝ (fun s => ρ s x) t := slice_t_diff src.ρ_smooth x t
    rw [deriv_const_mul _ hdiff, ← Finset.mul_sum]
    have := src.cons_u t x
    linarith [this, show x i * deriv (fun s => ρ s x) t =
      x i * (- ∑ j, fderiv ℝ (fun y => P t y j) x (e j)) by congr 1; linarith]
  simp only [hd] at h
  have hc : ∀ j, HasCompactSupport (fun y => P t y j) := fun j =>
    HasCompactSupport.intro src.compact (fun x hx => src.P_supp t ht x j hx)
  have hint : ∀ j ∈ Finset.univ, Integrable fun x : (Fin D → ℝ) => x i * fderiv ℝ (fun y => P t y j) x (e j) := by
    intro j _
    exact ((continuous_apply i).mul ((slice_smooth (src.P_smooth j) t).continuous_fderiv one_ne_zero
      |>.clm_apply continuous_const)).integrable_of_hasCompactSupport ((hc j).fderiv_apply (𝕜 := ℝ) (e j)).mul_left
  rw [integral_neg, integral_finsetSum _ hint] at h
  have hj : ∀ j ∈ Finset.univ, ∫ x, x i * fderiv ℝ (fun y => P t y j) x (e j) =
      - (e j i) * ∫ x, P t x j := fun j _ =>
    integral_coord_mul_fderiv (slice_smooth (src.P_smooth j) t) (hc j) i j
  rw [Finset.sum_congr rfl hj] at h
  have hsum : - ∑ j, - (e j i) * ∫ x, P t x j = ∫ x, P t x i := by
    simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, e, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  rwa [hsum] at h

/-- **Momentum law** `d/dt ∫ J^{ui} = ∫ f^i` at every time of `I`. -/
theorem momentum_on (src : LocalizedOn I K ρ P S f) (i : Fin D) {t : ℝ} (ht : t ∈ I)
    (hf : Integrable fun x => f t x i) :
    HasDerivAt (fun s => ∫ x, P s x i) (∫ x, f t x i) t := by
  have h := hasDerivAt_integral_on (g := fun s y => P s y i) src.compact (src.P_smooth i) src.open_I
    (fun s hs x hx => src.P_supp s hs x i hx) ht
  have hd : ∀ x, deriv (fun s => P s x i) t = f t x i - ∑ j, fderiv ℝ (fun y => S t y j i) x (e j) := by
    intro x; linarith [src.cons_i t x i]
  simp only [hd] at h
  have hc : ∀ j, HasCompactSupport (fun y => S t y j i) := fun j =>
    HasCompactSupport.intro src.compact (fun x hx => src.S_supp t ht x j i hx)
  have hint : ∀ j ∈ Finset.univ, Integrable fun x : (Fin D → ℝ) => fderiv ℝ (fun y => S t y j i) x (e j) := by
    intro j _
    exact ((slice_smooth (src.S_smooth j i) t).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hc j).fderiv_apply (𝕜 := ℝ) (e j))
  rw [integral_sub hf (integrable_finsetSum _ hint), integral_finsetSum _ hint] at h
  have hz : ∀ j ∈ Finset.univ, ∫ x, fderiv ℝ (fun y => S t y j i) x (e j) = 0 := fun j _ =>
    integral_fderiv_eq_zero (slice_smooth (src.S_smooth j i) t) (hc j) (e j)
  rwa [Finset.sum_eq_zero hz, sub_zero] at h

/-- **Corollary «Inertia and free fall», (i)**: `Q₀ Ẍ^i = F^i` at every time `t₀` of `I`. -/
theorem newton_on (src : LocalizedOn I K ρ P S f) (i : Fin D) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hf : Integrable fun x => f t₀ x i) (hQ : ∫ x, ρ t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * ρ r x) / ∫ x, ρ t₀ x) s)
      ((∫ x, f t₀ x i) / ∫ x, ρ t₀ x) t₀ := by
  have hev : (fun s => deriv (fun r => (∫ x, x i * ρ r x) / ∫ x, ρ t₀ x) s) =ᶠ[𝓝 t₀]
      fun s => (∫ x, P s x i) / ∫ x, ρ t₀ x := by
    filter_upwards [src.open_I.mem_nhds ht₀] with s hs
    exact ((first_moment_on src i hs).div_const _).deriv
  exact ((momentum_on src i ht₀ hf).div_const _).congr_of_eventuallyEq hev

/-- **The lapse-weighted source is localized on `I`**, its force density derived from relabelling invariance. -/
theorem weighted_localized_on {φ : (Fin D → ℝ) → ℝ} (hI : IsOpen I) (hK : IsCompact K)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j) (hφ : ContDiff ℝ 1 φ)
    (hinv : ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * lieMetric stDir (newtonMetric φ) ξ p μ ν = 0)
    (hρK : ∀ t ∈ I, ∀ x, x ∉ K → ρ t x = 0) (hPK : ∀ t ∈ I, ∀ x i, x ∉ K → P t x i = 0)
    (hSK : ∀ t ∈ I, ∀ x j i, x ∉ K → S t x j i = 0) :
    LocalizedOn I K (wρ ρ φ) (wP P φ) (wS S φ) (wf ρ S φ) := by
  obtain ⟨hsp, hhist⟩ := newtonian_force ρ P S hρ hP hS hSsym φ hφ hinv
  have hw : ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => 1 - φ p.2) :=
    contDiff_const.sub (hφ.comp contDiff_snd)
  have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφ.differentiable one_ne_zero) x
  refine ⟨hI, hK, hw.mul hρ, fun i => hw.mul (hP i), fun j i => hw.mul (hS j i),
    fun t ht x hx => by simp [wρ, hρK t ht x hx], fun t ht x i hx => by simp [wP, hPK t ht x i hx],
    fun t ht x j i hx => by simp [wS, hSK t ht x j i hx], ?_, ?_⟩
  · intro t x
    have h := hhist t x
    simp only [wρ, wP]
    have hd : DifferentiableAt ℝ (fun s => ρ s x) t := slice_t_diff hρ x t
    rw [deriv_const_mul _ hd]
    have hg : ∀ j, DifferentiableAt ℝ (fun y => P t y j) x := fun j => slice_x_diff (hP j) t x
    simp only [fun j => fderiv_weight_mul (hφd x) (hg j) (e j)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination -h
  · intro t x i
    have h := hsp t x i
    simp only [wP, wS, wf]
    have hd : DifferentiableAt ℝ (fun s => P s x i) t := slice_t_diff (hP i) x t
    rw [deriv_const_mul _ hd]
    have hg : ∀ j, DifferentiableAt ℝ (fun y => S t y j i) x := fun j => slice_x_diff (hS j i) t x
    simp only [fun j => fderiv_weight_mul (hφd x) (hg j) (e j)]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination (1 - φ x) * h

/-- **Corollary «Inertia and free fall», (ii)**: in the static field `φ_ext`, equal to its first Taylor polynomial
`c + a·x` over the source, the centre of the weighted monopole accelerates by `½ a`, less the stress of the source
along `a` per unit monopole (dropped at leading order in the velocity), at every time `t₀` of `I`. -/
theorem free_fall_on (hI : IsOpen I) (hK : IsCompact K)
    (hρ : ContDiff ℝ 1 (uncurry ρ)) (hP : ∀ i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => P p.1 p.2 i))
    (hS : ∀ j i, ContDiff ℝ 1 (fun p : ℝ × (Fin D → ℝ) => S p.1 p.2 j i))
    (hSsym : ∀ t x j i, S t x j i = S t x i j) {φ : (Fin D → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hinv : ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P S p μ ν * lieMetric stDir (newtonMetric φ) ξ p μ ν = 0)
    (hρK : ∀ t ∈ I, ∀ x, x ∉ K → ρ t x = 0) (hPK : ∀ t ∈ I, ∀ x i, x ∉ K → P t x i = 0)
    (hSK : ∀ t ∈ I, ∀ x j i, x ∉ K → S t x j i = 0)
    (a : Fin D → ℝ) (hunif : ∀ x ∈ K, ∀ j, fderiv ℝ φ x (e j) = a j) (i : Fin D) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (hQ : ∫ x, wρ ρ φ t₀ x ≠ 0) :
    HasDerivAt (fun s => deriv (fun r => (∫ x, x i * wρ ρ φ r x) / ∫ x, wρ ρ φ t₀ x) s)
      ((1 / 2) * a i - (∑ j, a j * ∫ x, S t₀ x j i) / ∫ x, wρ ρ φ t₀ x) t₀ := by
  have src := weighted_localized_on hI hK hρ hP hS hSsym hφ hinv hρK hPK hSK
  have hpt : ∀ x, wf ρ S φ t₀ x i = (1 / 2) * wρ ρ φ t₀ x * a i - ∑ j, a j * S t₀ x j i := by
    intro x
    by_cases hx : x ∈ K
    · simp only [wf, wρ, hunif x hx]
      have : ∑ j, S t₀ x j i * a j = ∑ j, a j * S t₀ x j i := Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [this]; ring
    · simp [wf, wρ, hρK t₀ ht₀ x hx, hSK t₀ ht₀ x _ i hx]
  have hρint : Integrable fun x => wρ ρ φ t₀ x :=
    (slice_smooth src.ρ_smooth t₀).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun x hx => src.ρ_supp t₀ ht₀ x hx))
  have hSint : ∀ j, Integrable fun x => S t₀ x j i := fun j =>
    (slice_smooth (hS j i) t₀).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun x hx => hSK t₀ ht₀ x j i hx))
  have hf : Integrable fun x => wf ρ S φ t₀ x i := by
    simp only [hpt]
    exact ((hρint.const_mul (1 / 2)).mul_const (a i)).sub (integrable_finsetSum _ fun j _ => (hSint j).const_mul (a j))
  have h := newton_on src i ht₀ hf hQ
  have hF : (∫ x, wf ρ S φ t₀ x i) / ∫ x, wρ ρ φ t₀ x =
      (1 / 2) * a i - (∑ j, a j * ∫ x, S t₀ x j i) / ∫ x, wρ ρ φ t₀ x := by
    simp only [hpt]
    rw [integral_sub ((hρint.const_mul (1 / 2)).mul_const (a i))
      (integrable_finsetSum _ fun j _ => (hSint j).const_mul (a j)),
      integral_finsetSum _ fun j _ => (hSint j).const_mul (a j)]
    simp only [integral_mul_const, integral_const_mul]
    field_simp
  rwa [hF] at h

/-- The fields of the external-field statement: metrics on `ℝ × ℝ^D` in the indices `Option (Fin D)`. -/
abbrev STField (D : ℕ) := ℝ × (Fin D → ℝ) → Option (Fin D) → Option (Fin D) → ℝ

/-- The component of a vector of `ℝ × ℝ^D` in the index `Option (Fin D)`. -/
def stComp (v : ℝ × (Fin D → ℝ)) : Option (Fin D) → ℝ
  | none => v.1
  | some i => v.2 i

theorem stComp_stDir (μ α : Option (Fin D)) : stComp (stDir μ) α = if α = μ then 1 else 0 := by
  rcases μ with _ | i <;> rcases α with _ | j <;> simp [stComp, stDir, QEG.Moments.e, Pi.single_apply, eq_comm]

/-- The pullback of a metric field by a map of `ℝ × ℝ^D`: `(φ*g)_{μν}(p) = Σ ∂_μφ^α ∂_νφ^β g_{αβ}(φ p)`. -/
noncomputable def pullST (φ : ℝ × (Fin D → ℝ) → ℝ × (Fin D → ℝ)) (g : STField D) : STField D :=
  fun p μ ν => ∑ α, ∑ β, stComp (fderiv ℝ φ p (stDir μ)) α * stComp (fderiv ℝ φ p (stDir ν)) β * g (φ p) α β

theorem pullST_id (g : STField D) : pullST id g = g := by
  funext p μ ν
  simp only [pullST, fderiv_id, ContinuousLinearMap.id_apply, id, stComp_stDir]
  simp [ite_mul, Finset.sum_ite_eq']

/-- **Flows of compactly supported fields and their first-order action** (standard theory, cited): for each smooth
compactly supported vector field `ξ`, a global flow `φ_t` (`Hann.Cited.CompactFlow`) of diffeomorphisms with
`φ_0 = id`, equal to the identity off a compact set `K`, and the derivative at `0` of the pullback `φ_t^* g`, placed in
the configuration space by `emb`, is the Lie derivative `L_ξ g` with component formula `lieMetric` (Lee, *Introduction
to Smooth Manifolds*, 2nd ed., Prop. 12.32; Kobayashi–Nomizu I.3; `CITED.md`). No carrier action enters. -/
def Cited.RelabellingFlow {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (emb : STField D →ₗ[ℝ] C)
    (g : STField D) : Prop :=
  ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ, (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
    (∀ l, HasCompactSupport (fun p => ξ p l)) →
    ∃ (K : Set (ℝ × (Fin D → ℝ))) (φ ψ : ℝ → ℝ × (Fin D → ℝ) → ℝ × (Fin D → ℝ)), IsCompact K ∧ φ 0 = id ∧
      (∀ t, Differentiable ℝ (φ t)) ∧ (∀ t y, φ t (ψ t y) = y) ∧ (∀ t x, ψ t (φ t x) = x) ∧
      (∀ t x, x ∉ K → φ t x = x) ∧
      HasDerivAt (fun t => emb (pullST (φ t) g)) (emb (lieMetric stDir g ξ)) 0

/-- A diffeomorphism equal to the identity off `K` maps `K` onto itself. -/
theorem preimage_eq_of_id_off {K : Set (ℝ × (Fin D → ℝ))} {φ ψ : ℝ × (Fin D → ℝ) → ℝ × (Fin D → ℝ)}
    (hψφ : ∀ x, ψ (φ x) = x) (hoff : ∀ x, x ∉ K → φ x = x) : φ ⁻¹' K = K := by
  ext x
  simp only [Set.mem_preimage]
  constructor
  · intro hx; by_contra hxK; rw [hoff x hxK] at hx; exact hxK hx
  · intro hx; by_contra hφx
    have h1 : φ (φ x) = φ x := hoff _ hφx
    have : φ x = x := by have := congrArg ψ h1; rwa [hψφ, hψφ] at this
    rw [this] at hφx; exact hφx hx

/-- The pullback by a map equal to the identity near `x` is the field itself at `x`. -/
theorem pullST_off {K : Set (ℝ × (Fin D → ℝ))} (hK : IsClosed K) {φ : ℝ × (Fin D → ℝ) → ℝ × (Fin D → ℝ)}
    (hoff : ∀ x, x ∉ K → φ x = x) (g : STField D) {x : ℝ × (Fin D → ℝ)} (hx : x ∉ K) : pullST φ g x = g x := by
  have hev : φ =ᶠ[𝓝 x] id := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hoff y hy
  funext μ ν
  simp only [pullST, hev.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply, hoff x hx, stComp_stDir]
  simp [ite_mul, Finset.sum_ite_eq']

/-- **Corollary «Carrier relabelling naturality» on these fields** (l. 1966, region form): for a density natural
under diffeomorphisms (`hnat`), the integral over a region mapped onto itself is the same for a field and its pullback. -/
theorem region_pull_invariant (dens : STField D → ℝ × (Fin D → ℝ) → ℝ) {K : Set (ℝ × (Fin D → ℝ))}
    (hK : IsClosed K) {φ ψ : ℝ × (Fin D → ℝ) → ℝ × (Fin D → ℝ)} (hφ : Differentiable ℝ φ) (hφψ : ∀ y, φ (ψ y) = y)
    (hψφ : ∀ x, ψ (φ x) = x) (hoff : ∀ x, x ∉ K → φ x = x) (g : STField D)
    (hnat : ∀ x, dens (pullST φ g) x = |(fderiv ℝ φ x).det| * dens g (φ x)) :
    ∫ x in K, dens (pullST φ g) x = ∫ y in K, dens g y := by
  have hpre := preimage_eq_of_id_off hψφ hoff
  have hmeas : MeasurableSet (φ ⁻¹' K) := by rw [hpre]; exact hK.measurableSet
  have himg : φ '' (φ ⁻¹' K) = K := Set.image_preimage_eq K fun y => ⟨ψ y, hφψ y⟩
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × (Fin D → ℝ))) hmeas
    (fun x _ => (hφ x).hasFDerivAt.hasFDerivWithinAt) (Function.LeftInverse.injective hψφ).injOn (dens g)
  rw [himg, hpre] at hcv
  rw [hcv]
  exact setIntegral_congr_fun hK.measurableSet fun x _ => by rw [hnat x]; rfl

/-- **Covariant conservation of the source from relabelling invariance** (proof of Corollary «Inertia and free
fall»). The carrier action is that of its natural density: two configurations equal off a compact region differ by the
integral of their densities over it (`hSrel`, Theorem «VfromP» with the finite-jet representative; `dens` locally
integrable), and the density is natural under diffeomorphisms (`hnat`, the supposition of Corollary l. 1966, as in that
row). The action is then invariant along the pullbacks by a flow (`region_pull_invariant`); if `J` is the source of the
carrier at `g` (sourced law `DS_g + ⟨J, ·⟩ = 0`, canonical pairing `⟨J, h⟩ = ∫ J^{μν} h_{μν}`, Prop. «Cotangent source
pairing»), the pairing of `J` with every Lie derivative of `g` vanishes: the weak form of `∇_μ J^{μν} = 0` in the
metric `g`, the hypothesis `hinv` of `free_fall_on`. -/
theorem hinv_of_relabelling {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C] (emb : STField D →ₗ[ℝ] C)
    (S : C → ℝ) (DS : C →L[ℝ] ℝ) (g : STField D) (hS : HasFDerivAt S DS (emb g)) (pair : C → ℝ)
    (dens : STField D → ℝ × (Fin D → ℝ) → ℝ)
    (hloc : ∀ h (K : Set (ℝ × (Fin D → ℝ))), IsCompact K → IntegrableOn (dens h) K)
    (hSrel : ∀ (K : Set (ℝ × (Fin D → ℝ))) h, IsCompact K → (∀ x, x ∉ K → h x = g x) →
      S (emb h) - S (emb g) = ∫ x in K, (dens h x - dens g x))
    (hnat : ∀ (φ ψ : ℝ × (Fin D → ℝ) → ℝ × (Fin D → ℝ)) (h : STField D), Differentiable ℝ φ →
      (∀ y, φ (ψ y) = y) → (∀ x, ψ (φ x) = x) → ∀ x, dens (pullST φ h) x = |(fderiv ℝ φ x).det| * dens h (φ x))
    (ρ : ℝ → (Fin D → ℝ) → ℝ) (P : ℝ → (Fin D → ℝ) → Fin D → ℝ) (Sτ : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ)
    (hpair : ∀ h, pair (emb h) = ∫ p, ∑ μ, ∑ ν, stSource ρ P Sτ p μ ν * h p μ ν)
    (hEL : ∀ c, DS c + pair c = 0) (hflow : Cited.RelabellingFlow emb g) :
    ∀ ξ : ℝ × (Fin D → ℝ) → Option (Fin D) → ℝ,
      (∀ l, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ξ p l)) →
      (∀ l, HasCompactSupport (fun p => ξ p l)) →
      ∫ p, ∑ μ, ∑ ν, stSource ρ P Sτ p μ ν * lieMetric stDir g ξ p μ ν = 0 := by
  intro ξ hξ hξc
  obtain ⟨K, φ, ψ, hK, h0, hd, hφψ, hψφ, hoff, hγ⟩ := hflow ξ hξ hξc
  have hinvS : ∀ t, S (emb (pullST (φ t) g)) = S (emb g) := fun t => by
    have hrel := hSrel K (pullST (φ t) g) hK fun x hx => pullST_off hK.isClosed (hoff t) g hx
    rw [integral_sub (hloc _ K hK) (hloc g K hK),
      region_pull_invariant dens hK.isClosed (hd t) (hφψ t) (hψφ t) (hoff t) g
        (hnat (φ t) (ψ t) g (hd t) (hφψ t) (hψφ t)), sub_self] at hrel
    linarith
  have := coupling_annihilates_relabellings S DS (emb g) hS pair hEL (fun t => emb (pullST (φ t) g))
    (emb (lieMetric stDir g ξ)) (by simp [h0, pullST_id]) hγ hinvS
  rwa [hpair] at this

/-- **Nonvacuity of (i)**: a static source, a smooth bump of nonzero monopole with no current, no stress and no
force, is localized on every interval, so `newton_on` speaks about an existing source. -/
theorem newton_on_nonvacuous :
    ∃ (K : Set (Fin D → ℝ)) (ρ : ℝ → (Fin D → ℝ) → ℝ),
      LocalizedOn Set.univ K ρ (fun _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ => 0) ∧ ∫ x, ρ 0 x ≠ 0 := by
  let b : ContDiffBump (0 : Fin D → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨tsupport b, fun _ x => b x, ⟨isOpen_univ, b.hasCompactSupport.isCompact, ?_, fun _ => contDiff_const,
    fun _ _ => contDiff_const, fun t _ x hx => image_eq_zero_of_notMem_tsupport hx, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl, fun t x => by simp, fun t x i => by simp⟩, (b.integral_pos (μ := volume)).ne'⟩
  exact (b.contDiff (n := 1)).comp contDiff_snd

end QEG.PaperI
