module

public import QEG.Moments

@[expose] public section

/-!
# QEG, Paper I, Proposition 7.4: conserved source and static tail

* `static_response`: the leading static action of the scalar sector,
  `z|k|²(τ²/4 - τφ) + J φ + ½ J_T τ`, is stationary exactly at
  `φ = (J + J_T)/(2 z |k|²)`, `τ = J/(z|k|²)`.
* `virial_zero`, `virial_first`: for a static conserved stress (`∂_l J^{lj} = 0`,
  compact support), `∫ J^{ij} = 0` and `∫ x^m J^{ij} = 0`. Hence the effective source
  `J^{uu} + γ_{ij} J^{ij}` has charge `Q₀`.
* `potential_tail`: the potential `∫ ρ(y)/‖x - y‖ dy` of a source supported in the
  ball of radius `R` equals `Q/‖x‖` up to `2R ∫|ρ| / ‖x‖²` for `‖x‖ ≥ 2R`.
* `static_tail`: with the static response written through the fundamental solution
  `1/(4πr)` of `-Δ` (the inverse Fourier transform of `|k|⁻²`), the static scalar has
  the tail `φ = Q₀/(8π z r) + O(r⁻²)`.
-/

namespace QEG.Tail

open MeasureTheory QEG.Moments

/-! ## The static response of the scalar sector -/

/-- The leading static action of the scalar sector at `|k|² = K`. -/
noncomputable def staticAction (z K J JT τ φ : ℝ) : ℝ := z * K * (τ ^ 2 / 4 - τ * φ) + J * φ + (1 / 2) * JT * τ

/-- **The static response.** The action is stationary in `φ` and `τ` exactly at
`τ = J/(zK)` and `φ = (J + J_T)/(2zK)`. -/
theorem static_response (z K J JT τ φ : ℝ) (hz : z ≠ 0) (hK : K ≠ 0) :
    (HasDerivAt (fun p => staticAction z K J JT τ p) 0 φ ∧
      HasDerivAt (fun t => staticAction z K J JT t φ) 0 τ) ↔
    (τ = J / (z * K) ∧ φ = (J + JT) / (2 * z * K)) := by
  have hφ : HasDerivAt (fun p => staticAction z K J JT τ p) (-(z * K * τ) + J) φ := by
    have h := ((hasDerivAt_id φ).const_mul (J - z * K * τ)).const_add
      (z * K * τ ^ 2 / 4 + (1 / 2) * JT * τ)
    have hf : (fun p => staticAction z K J JT τ p) =
        fun p => (z * K * τ ^ 2 / 4 + (1 / 2) * JT * τ) + (J - z * K * τ) * id p := by
      funext p; simp [staticAction]; ring
    rw [hf]; convert h using 1; ring
  have hτ : HasDerivAt (fun t => staticAction z K J JT t φ) (z * K * (τ / 2 - φ) + (1 / 2) * JT) τ := by
    have h := (((hasDerivAt_pow 2 τ).const_mul (z * K / 4)).add
      ((hasDerivAt_id τ).const_mul ((1 / 2) * JT - z * K * φ))).add_const (J * φ)
    have hf : (fun t => staticAction z K J JT t φ) =
        fun t => (z * K / 4 * t ^ 2 + ((1 / 2) * JT - z * K * φ) * id t) + J * φ := by
      funext t; simp [staticAction]; ring
    rw [hf]; convert h using 1; simp; ring
  have hzK : z * K ≠ 0 := mul_ne_zero hz hK
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := hφ.unique h1
    have e2 := hτ.unique h2
    have hτ' : τ = J / (z * K) := by field_simp; linarith
    refine ⟨hτ', ?_⟩
    rw [hτ'] at e2
    field_simp at e2 ⊢
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · convert hφ using 1; rw [h1]; field_simp; ring
    · convert hτ using 1; rw [h1, h2]; field_simp; ring

/-! ## Virial identities of a static conserved stress -/

section Virial

variable {D : ℕ}

/-- `∫ x_a x_b ∂_l g = -(δ_{al} ∫ x_b g + δ_{bl} ∫ x_a g)` for compactly supported `C¹` `g`. -/
theorem integral_coord2_mul_fderiv {g : (Fin D → ℝ) → ℝ} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) (a b l : Fin D) :
    ∫ x, x a * x b * fderiv ℝ g x (e l) =
      -(e l a * ∫ x, x b * g x) - e l b * ∫ x, x a * g x := by
  have hcont : Continuous fun x => fderiv ℝ g x (e l) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf : ∀ x : Fin D → ℝ, HasFDerivAt (fun y : Fin D → ℝ => y a * y b)
      (x a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) b +
        x b • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D => ℝ) a) x := by
    intro x
    have := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin D => ℝ) a x).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin D => ℝ) b x)
    convert this using 1
  have hdi : ∀ x : Fin D → ℝ, fderiv ℝ (fun y : Fin D → ℝ => y a * y b) x (e l) =
      x a * e l b + x b * e l a := by
    intro x; rw [(hf x).fderiv]; simp
  have hcf : Continuous fun y : Fin D → ℝ => y a * y b := (continuous_apply a).mul (continuous_apply b)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : Fin D → ℝ => y a * y b) (g := g) (v := e l)
    (by
      simp only [hdi]
      exact (((continuous_apply a).mul continuous_const).add ((continuous_apply b).mul
        continuous_const) |>.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hcf.mul hcont).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) (e l)).mul_left)
    ((hcf.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => (hf x).differentiableAt)
    (fun x _ => (hg.differentiable one_ne_zero) x)
  rw [h]
  simp only [hdi, add_mul]
  rw [integral_add]
  · rw [show (fun x : Fin D → ℝ => x a * e l b * g x) = fun x => e l b * (x a * g x) by
        funext x; ring,
      show (fun x : Fin D → ℝ => x b * e l a * g x) = fun x => e l a * (x b * g x) by
        funext x; ring, integral_const_mul, integral_const_mul]
    ring
  · exact (((continuous_apply a).mul continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hc.mul_left
  · exact (((continuous_apply b).mul continuous_const).mul hg.continuous).integrable_of_hasCompactSupport
      hc.mul_left

/-- A static stress: `C¹`, compactly supported, symmetric and conserved, `∂_l J^{lj} = 0`. -/
structure StaticStress (K : Set (Fin D → ℝ)) (S : (Fin D → ℝ) → Fin D → Fin D → ℝ) : Prop where
  compact : IsCompact K
  smooth : ∀ i j, ContDiff ℝ 1 (fun x => S x i j)
  supp : ∀ x i j, x ∉ K → S x i j = 0
  symm : ∀ x i j, S x i j = S x j i
  cons : ∀ x j, ∑ l, fderiv ℝ (fun y => S y l j) x (e l) = 0

variable {K : Set (Fin D → ℝ)} {S : (Fin D → ℝ) → Fin D → Fin D → ℝ}

theorem StaticStress.hcs (hS : StaticStress K S) (i j : Fin D) :
    HasCompactSupport (fun x => S x i j) :=
  HasCompactSupport.intro hS.compact (fun x hx => hS.supp x i j hx)

/-- **`∫ J^{ij} = 0`** for a static conserved stress. -/
theorem virial_zero (hS : StaticStress K S) (k j : Fin D) : ∫ x, S x k j = 0 := by
  have h0 : ∫ x, x k * ∑ l, fderiv ℝ (fun y => S y l j) x (e l) = 0 := by
    simp [hS.cons]
  rw [show (fun x : Fin D → ℝ => x k * ∑ l, fderiv ℝ (fun y => S y l j) x (e l)) =
      fun x => ∑ l, x k * fderiv ℝ (fun y => S y l j) x (e l) by funext x; rw [Finset.mul_sum]] at h0
  rw [integral_finsetSum] at h0
  · rw [Finset.sum_congr rfl (fun l _ => integral_coord_mul_fderiv (hS.smooth l j) (hS.hcs l j) k l)]
      at h0
    simp only [e, Pi.single_apply, neg_mul, Finset.sum_neg_distrib] at h0
    rw [Finset.sum_eq_single k] at h0
    · simpa using h0
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro l _
    exact ((continuous_apply k).mul ((hS.smooth l j).continuous_fderiv one_ne_zero
      |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hS.hcs l j).fderiv_apply (𝕜 := ℝ) (e l)).mul_left

/-- A tensor symmetric in its last two indices and antisymmetric in its first two
vanishes. -/
theorem sym_antisym_zero {ι : Type*} (T : ι → ι → ι → ℝ) (hs : ∀ a b c, T a b c = T a c b)
    (ha : ∀ a b c, T a b c = -T b a c) (a b c : ι) : T a b c = 0 := by
  have : T a b c = -T a b c := by
    calc T a b c = -T b a c := ha a b c
      _ = -T b c a := by rw [hs b a c]
      _ = T c b a := by rw [ha b c a]; ring
      _ = T c a b := hs c b a
      _ = -T a c b := ha c a b
      _ = -T a b c := by rw [hs a c b]
  linarith

/-- **`∫ x^m J^{ij} = 0`** for a static conserved stress. -/
theorem virial_first (hS : StaticStress K S) (m i j : Fin D) : ∫ x, x m * S x i j = 0 := by
  -- the first moments `M a b c = ∫ x_a S^{bc}`
  set M : Fin D → Fin D → Fin D → ℝ := fun a b c => ∫ x, x a * S x b c
  have hint : ∀ a b l c, Integrable fun x : Fin D → ℝ =>
      x a * x b * fderiv ℝ (fun y => S y l c) x (e l) := by
    intro a b l c
    exact (((continuous_apply a).mul (continuous_apply b)).mul
      ((hS.smooth l c).continuous_fderiv one_ne_zero |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hS.hcs l c).fderiv_apply (𝕜 := ℝ) (e l)).mul_left
  have hanti : ∀ a b c, M b a c + M a b c = 0 := by
    intro a b c
    have h0 : ∫ x, x a * x b * ∑ l, fderiv ℝ (fun y => S y l c) x (e l) = 0 := by
      simp [hS.cons]
    rw [show (fun x : Fin D → ℝ => x a * x b * ∑ l, fderiv ℝ (fun y => S y l c) x (e l)) =
        fun x => ∑ l, x a * x b * fderiv ℝ (fun y => S y l c) x (e l) by
          funext x; rw [Finset.mul_sum]] at h0
    rw [integral_finsetSum _ (fun l _ => hint a b l c)] at h0
    rw [Finset.sum_congr rfl (fun l _ => integral_coord2_mul_fderiv (hS.smooth l c) (hS.hcs l c)
      a b l)] at h0
    simp only [e, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h0
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b] at h0
    · simp only [if_true] at h0
      simp only [M]
      linarith
    all_goals first
      | (intro x _ hx; simp [Ne.symm hx])
      | simp
  have hsym : ∀ a b c, M a b c = M a c b := by
    intro a b c; simp only [M]; congr 1; funext x; rw [hS.symm]
  have hT := sym_antisym_zero M hsym (fun a b c => by linarith [hanti a b c])
  exact hT m i j

end Virial

/-! ## The potential of a compact source -/

section Potential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

/-- The pointwise bound `|1/‖x - y‖ - 1/‖x‖| ≤ 2R/‖x‖²` for `‖y‖ ≤ R`, `‖x‖ ≥ 2R`, `R > 0`. -/
theorem kernel_bound {R : ℝ} (hR : 0 < R) (x y : E) (hy : ‖y‖ ≤ R) (hx : 2 * R ≤ ‖x‖) :
    |1 / ‖x - y‖ - 1 / ‖x‖| ≤ 2 * R / ‖x‖ ^ 2 := by
  have hxpos : 0 < ‖x‖ := by linarith
  have hxy : ‖x‖ / 2 ≤ ‖x - y‖ := by
    have := norm_sub_norm_le x y
    have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y, abs_le.mp (abs_norm_sub_norm_le x y)]
    linarith
  have hxypos : 0 < ‖x - y‖ := by linarith
  have hdiff : |‖x‖ - ‖x - y‖| ≤ ‖y‖ := by
    have := abs_norm_sub_norm_le x (x - y)
    simpa using this
  rw [div_sub_div _ _ hxypos.ne' hxpos.ne', abs_div, abs_of_pos (mul_pos hxypos hxpos)]
  rw [show (1 * ‖x‖ - ‖x - y‖ * 1) = ‖x‖ - ‖x - y‖ by ring]
  rw [div_le_div_iff₀ (mul_pos hxypos hxpos) (by positivity)]
  calc |‖x‖ - ‖x - y‖| * ‖x‖ ^ 2 ≤ R * ‖x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right (hdiff.trans hy) (by positivity)
    _ = 2 * R * (‖x‖ / 2 * ‖x‖) := by ring
    _ ≤ 2 * R * (‖x - y‖ * ‖x‖) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right hxy hxpos.le

/-- **The `1/r` tail of a compact source.** If `ρ` is continuous and vanishes outside
the ball of radius `R`, then for `‖x‖ ≥ 2R`,
`|∫ ρ(y)/‖x - y‖ dy - (∫ ρ)/‖x‖| ≤ 2R (∫ |ρ|) / ‖x‖²`. -/
theorem potential_tail {ρ : E → ℝ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → ρ y = 0) (x : E) (hx : 2 * R ≤ ‖x‖) :
    |(∫ y, ρ y / ‖x - y‖ ∂μ) - (∫ y, ρ y ∂μ) / ‖x‖| ≤
      2 * R * (∫ y, |ρ y| ∂μ) / ‖x‖ ^ 2 := by
  have hc : HasCompactSupport ρ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : E) R)
    intro y hy
    apply hsupp
    simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
  have hρi : Integrable ρ μ := hρ.integrable_of_hasCompactSupport hc
  have hxpos : 0 < ‖x‖ := by linarith
  -- the integrand of the difference
  have hpt : ∀ y, |ρ y * (1 / ‖x - y‖ - 1 / ‖x‖)| ≤ |ρ y| * (2 * R / ‖x‖ ^ 2) := by
    intro y
    rw [abs_mul]
    by_cases hy : ‖y‖ ≤ R
    · exact mul_le_mul_of_nonneg_left (kernel_bound hR x y hy hx) (abs_nonneg _)
    · rw [hsupp y (not_le.mp hy)]; simp
  have hmeas : AEStronglyMeasurable (fun y => ρ y * (1 / ‖x - y‖ - 1 / ‖x‖)) μ := by
    apply Measurable.aestronglyMeasurable
    exact hρ.measurable.mul ((measurable_const.div (continuous_const.sub continuous_id).norm.measurable).sub
      measurable_const)
  have hdi : Integrable (fun y => ρ y * (1 / ‖x - y‖ - 1 / ‖x‖)) μ := by
    refine Integrable.mono' ((hρi.abs).mul_const (2 * R / ‖x‖ ^ 2)) hmeas ?_
    exact Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hpt y
  have hconst : Integrable (fun y => ρ y * (1 / ‖x‖)) μ := hρi.mul_const _
  have hsplit : (∫ y, ρ y / ‖x - y‖ ∂μ) - (∫ y, ρ y ∂μ) / ‖x‖ =
      ∫ y, ρ y * (1 / ‖x - y‖ - 1 / ‖x‖) ∂μ := by
    have h1 : (fun y => ρ y / ‖x - y‖) = fun y => ρ y * (1 / ‖x - y‖ - 1 / ‖x‖) + ρ y * (1 / ‖x‖) := by
      funext y; ring
    rw [h1, integral_add hdi hconst, integral_mul_const]
    ring
  rw [hsplit]
  calc |∫ y, ρ y * (1 / ‖x - y‖ - 1 / ‖x‖) ∂μ|
      ≤ ∫ y, |ρ y * (1 / ‖x - y‖ - 1 / ‖x‖)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |ρ y| * (2 * R / ‖x‖ ^ 2) ∂μ :=
        integral_mono hdi.abs ((hρi.abs).mul_const _) hpt
    _ = 2 * R * (∫ y, |ρ y| ∂μ) / ‖x‖ ^ 2 := by rw [integral_mul_const]; ring

end Potential

/-! ## The static tail -/

section StaticTail

variable {D : ℕ}

/-- **Proposition 7.4 (static tail).** Let the static source have monopole density
`ρ = J^{uu}` and a static conserved stress `S = J^{ij}`, supported in the Euclidean
ball of radius `R`. The static scalar response is `φ = (J^{uu} + γ_{ij}J^{ij})/(2z|k|²)`
(`static_response`), i.e. the effective source convolved with the fundamental solution
`1/(4πr)` of `-Δ`. Then for `‖x‖ ≥ 2R`,
`|φ(x) - Q₀/(8π z ‖x‖)| ≤ 2R (∫ |ρ_eff|) / (8π z ‖x‖²)`: the tail is
`Q₀/(8π z r) + O(r⁻²)`, with `Q₀ = ∫ J^{uu}`, because conservation removes the charge of
the stress (`virial_zero`). -/
theorem static_tail {K : Set (Fin D → ℝ)} {S : (Fin D → ℝ) → Fin D → Fin D → ℝ}
    (hS : StaticStress K S) {ρ : (Fin D → ℝ) → ℝ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin D → ℝ, R < ‖WithLp.toLp 2 x‖ →
      ρ x = 0 ∧ ∀ i, S x i i = 0)
    (z : ℝ) (hz : 0 < z) (x : EuclideanSpace ℝ (Fin D)) (hx : 2 * R ≤ ‖x‖) :
    let ρeff : EuclideanSpace ℝ (Fin D) → ℝ := fun y => ρ (WithLp.ofLp y) + ∑ i, S (WithLp.ofLp y) i i
    let φ : ℝ := (1 / (8 * Real.pi * z)) * ∫ y, ρeff y / ‖x - y‖
    |φ - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖)| ≤
      2 * R * (∫ y, |ρeff y|) / (8 * Real.pi * z * ‖x‖ ^ 2) := by
  intro ρeff φ
  have hcontS : ∀ i, Continuous fun y : Fin D → ℝ => S y i i := fun i => (hS.smooth i i).continuous
  have hcont : Continuous ρeff := by
    have h0 : Continuous fun y : EuclideanSpace ℝ (Fin D) => WithLp.ofLp y := PiLp.continuous_ofLp 2 _
    exact (hρ.comp h0).add (continuous_finsetSum _ fun i _ => (hcontS i).comp h0)
  have hsupp' : ∀ y : EuclideanSpace ℝ (Fin D), R < ‖y‖ → ρeff y = 0 := by
    intro y hy
    have := hsupp (WithLp.ofLp y) (by simpa using hy)
    simp [ρeff, this.1, this.2]
  have htail := potential_tail (μ := volume) hcont hR hsupp' x hx
  -- the charge of the effective source is `Q₀`
  have hcharge : ∫ y, ρeff y = ∫ y, ρ y := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin D)
    have h1 : ∫ y, ρeff y = ∫ x : Fin D → ℝ, (ρ x + ∑ i, S x i i) :=
      hmp.integral_comp' (fun x : Fin D → ℝ => ρ x + ∑ i, S x i i)
    rw [h1]
    have hρi : Integrable ρ := by
      apply hρ.integrable_of_hasCompactSupport
      apply HasCompactSupport.intro ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin D)) R).image
        (PiLp.continuous_ofLp 2 _))
      intro y hy
      by_contra hne
      apply hy
      refine ⟨WithLp.toLp 2 y, ?_, by simp⟩
      by_contra hb
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hb
      exact hne (hsupp y hb).1
    have hSi : ∀ i ∈ Finset.univ, Integrable fun y : Fin D → ℝ => S y i i := fun i _ =>
      (hcontS i).integrable_of_hasCompactSupport (hS.hcs i i)
    rw [integral_add hρi (integrable_finsetSum _ hSi), integral_finsetSum _ hSi]
    simp [virial_zero hS]
  have hxpos : 0 < ‖x‖ := by linarith
  have hc : 0 < 8 * Real.pi * z := by positivity
  have hφ : φ - (∫ y, ρ y) / (8 * Real.pi * z * ‖x‖) =
      (1 / (8 * Real.pi * z)) * ((∫ y, ρeff y / ‖x - y‖) - (∫ y, ρeff y) / ‖x‖) := by
    simp only [φ, hcharge]
    field_simp
  rw [hφ, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (8 * Real.pi * z))]
  calc 1 / (8 * Real.pi * z) * |(∫ y, ρeff y / ‖x - y‖) - (∫ y, ρeff y) / ‖x‖|
      ≤ 1 / (8 * Real.pi * z) * (2 * R * (∫ y, |ρeff y|) / ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 2 * R * (∫ y, |ρeff y|) / (8 * Real.pi * z * ‖x‖ ^ 2) := by
        field_simp

end StaticTail

end QEG.Tail
