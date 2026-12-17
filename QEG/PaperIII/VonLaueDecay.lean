module

public import QEG.PaperIII.GravityExchange

/-!
# Paper III, Lemma 10.5 under the decay hypothesis `T^{ij} = o(|x|⁻³)`

`GravityExchange.von_laue` proves `∫ T^{ij} d³x = 0` for a compactly supported stationary
stress. This module removes compact support and works with the hypothesis of the lemma: an
integrable stress whose components fall off faster than `|x|⁻³`.

* `exists_cutoff`: a `C¹` cutoff `χ`, equal to `1` on the unit ball, supported in the ball of
  radius `2`, with bounded gradient vanishing inside the unit ball.
* `cutoff_parts`: `∫ χ T^{ij} = -∑_ℓ ∫ ∂_ℓχ · x^i T^{ℓj}` for a stationary stress.
* `von_laue_decay`: with `χ_R = χ(·/R)` the shell term is bounded by `24 C ε vol(B₁)`, while
  `∫ χ_R T^{ij} → ∫ T^{ij}` by dominated convergence; hence `∫ T^{ij} = 0`.
-/

@[expose] public section

open MeasureTheory QEG.Green Filter Topology Metric

namespace QEG.PaperIII

/-- Derivative of a rescaled function. -/
theorem fderiv_rescale {χ : E3 → ℝ} (hχ : Differentiable ℝ χ) (R : ℝ) (x v : E3) :
    fderiv ℝ (fun y => χ (R⁻¹ • y)) x v = R⁻¹ * fderiv ℝ χ (R⁻¹ • x) v := by
  have h : HasFDerivAt (fun y => χ (R⁻¹ • y))
      ((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E3)) x :=
    (hχ _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul R⁻¹)
  rw [h.fderiv]
  simp

/-- A smooth cutoff: `1` on the unit ball, supported in the ball of radius `2`, with bounded
gradient. -/
theorem exists_cutoff : ∃ χ : E3 → ℝ, ContDiff ℝ 1 χ ∧ (∀ y, ‖y‖ ≤ 1 → χ y = 1) ∧
    (∀ y, 0 ≤ χ y ∧ χ y ≤ 1) ∧ tsupport χ ⊆ closedBall 0 2 ∧
    (∀ y, ‖y‖ < 1 → fderiv ℝ χ y = 0) ∧ ∃ C, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ χ y‖ ≤ C := by
  let φ : ContDiffBump (0 : E3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : ContDiff ℝ 1 φ := φ.contDiff
  have hone : ∀ y : E3, ‖y‖ ≤ 1 → φ y = 1 := fun y hy =>
    φ.one_of_mem_closedBall (by simpa using hy)
  refine ⟨φ, hφ, hone, fun y => ⟨φ.nonneg, φ.le_one⟩, ?_, ?_, ?_⟩
  · rw [φ.tsupport_eq]
  · intro y hy
    have hev : (φ : E3 → ℝ) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with z hz
      exact hone z (le_of_lt (mem_ball_zero_iff.mp hz))
    rw [hev.fderiv_eq]; simp
  · have hc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have hcs : HasCompactSupport (fderiv ℝ φ) := φ.hasCompactSupport.fderiv (𝕜 := ℝ)
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩


/-- Integration by parts against a cutoff: for a stationary stress,
`∫ χ T^{ij} = -∑_ℓ ∫ ∂_ℓχ · x^i T^{ℓj}`. -/
theorem cutoff_parts (T : Fin 3 → Fin 3 → E3 → ℝ) (hT : ∀ ℓ j, ContDiff ℝ 1 (T ℓ j))
    (hstat : ∀ j x, ∑ ℓ, fderiv ℝ (T ℓ j) x (EuclideanSpace.single ℓ 1) = 0)
    {χ : E3 → ℝ} (hχ : ContDiff ℝ 1 χ) (hχcs : HasCompactSupport χ) (i j : Fin 3) :
    ∫ x, χ x * T i j x =
      -∑ ℓ, ∫ x, fderiv ℝ χ x (EuclideanSpace.single ℓ 1) *
        (EuclideanSpace.proj i x * T ℓ j x) := by
  set g : Fin 3 → E3 → ℝ := fun ℓ x => χ x * (EuclideanSpace.proj i x * T ℓ j x) with hg
  have hpT : ∀ ℓ, ContDiff ℝ 1 (fun x => EuclideanSpace.proj i x * T ℓ j x) := fun ℓ =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.mul (hT ℓ j)
  have hgC : ∀ ℓ, ContDiff ℝ 1 (g ℓ) := fun ℓ => hχ.mul (hpT ℓ)
  have hgcs : ∀ ℓ, HasCompactSupport (g ℓ) := fun ℓ => hχcs.mul_right
  have hder : ∀ x, ∑ ℓ, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) =
      ∑ ℓ, fderiv ℝ χ x (EuclideanSpace.single ℓ 1) * (EuclideanSpace.proj i x * T ℓ j x) +
        χ x * T i j x := by
    intro x
    have : ∀ ℓ, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) =
        fderiv ℝ χ x (EuclideanSpace.single ℓ 1) * (EuclideanSpace.proj i x * T ℓ j x) +
          χ x * ((if i = ℓ then T ℓ j x else 0) + EuclideanSpace.proj i x *
            fderiv ℝ (T ℓ j) x (EuclideanSpace.single ℓ 1)) := by
      intro ℓ
      have hd1 : DifferentiableAt ℝ (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt
      have hd2 : DifferentiableAt ℝ (T ℓ j) x := ((hT ℓ j).differentiable one_ne_zero) x
      have hd3 : DifferentiableAt ℝ χ x := (hχ.differentiable one_ne_zero) x
      have hd4 : DifferentiableAt ℝ (fun x => EuclideanSpace.proj i x * T ℓ j x) x :=
        hd1.mul hd2
      simp only [hg]
      rw [fderiv_fun_mul hd3 hd4, fderiv_fun_mul hd1 hd2, ContinuousLinearMap.fderiv]
      by_cases h : i = ℓ
      · subst h; simp; ring
      · simp [h]; ring
    simp only [this, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, hstat j x, mul_zero,
      add_zero]
    simp
  have hcf : ∀ (f : E3 → ℝ), ContDiff ℝ 1 f → HasCompactSupport f → ∀ v : E3,
      Integrable (fun x => fderiv ℝ f x v) := by
    intro f hf hfcs v
    have hcs : HasCompactSupport (fun x => fderiv ℝ f x v) :=
      (hfcs.fderiv (𝕜 := ℝ)).mono fun x hx => by intro h0; apply hx; simp [h0]
    exact ((hf.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport hcs
  have hint1 : ∀ ℓ, Integrable (fun x => fderiv ℝ χ x (EuclideanSpace.single ℓ 1) *
      (EuclideanSpace.proj i x * T ℓ j x)) := by
    intro ℓ
    have hcs : HasCompactSupport (fun x => fderiv ℝ χ x (EuclideanSpace.single ℓ 1) *
        (EuclideanSpace.proj i x * T ℓ j x)) :=
      ((hχcs.fderiv (𝕜 := ℝ)).mono fun x hx => by intro h0; apply hx; simp [h0]).mul_right
    exact (((hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hpT ℓ).continuous).integrable_of_hasCompactSupport hcs
  have hint2 : Integrable (fun x => χ x * T i j x) :=
    (hχ.continuous.mul (hT i j).continuous).integrable_of_hasCompactSupport hχcs.mul_right
  have hzero : ∑ ℓ, ∫ x, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) = 0 :=
    Finset.sum_eq_zero fun ℓ _ => integral_fderiv_eq_zero (hgC ℓ) (hgcs ℓ) _
  rw [← integral_finsetSum _ fun ℓ _ => hcf _ (hgC ℓ) (hgcs ℓ) _] at hzero
  simp only [hder] at hzero
  rw [integral_add (integrable_finsetSum _ fun ℓ _ => hint1 ℓ) hint2,
    integral_finsetSum _ fun ℓ _ => hint1 ℓ] at hzero
  linarith


/-- Lemma 10.5 (von Laue) for an isolated body with `T^{ij} = o(|x|^{-3})`: for a stationary
stress `∂_ℓ T^{ℓj} = 0` with integrable `T^{ij}` and the decay `|T^{ℓj}(x)| ≤ ε/|x|³` beyond some
radius for every `ε > 0`, `∫ T^{ij} d³x = 0`. The cutoff `χ(x/R)` turns `T^{ij}` into a total
derivative up to a shell term bounded by a fixed multiple of `ε`. -/
theorem von_laue_decay (T : Fin 3 → Fin 3 → E3 → ℝ) (hT : ∀ ℓ j, ContDiff ℝ 1 (T ℓ j))
    (hstat : ∀ j x, ∑ ℓ, fderiv ℝ (T ℓ j) x (EuclideanSpace.single ℓ 1) = 0) (i j : Fin 3)
    (hint : Integrable (T i j))
    (hdecay : ∀ ε > 0, ∃ R₀ > 0, ∀ ℓ x, R₀ ≤ ‖x‖ → |T ℓ j x| ≤ ε / ‖x‖ ^ 3) :
    ∫ x, T i j x = 0 := by
  obtain ⟨χ, hχ, h1, h01, hts, hd0, C, hC0, hC⟩ := exists_cutoff
  set V := volume.real (ball (0 : E3) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hdim : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  set χR : ℝ → E3 → ℝ := fun R x => χ (R⁻¹ • x) with hχR
  have hχRC : ∀ R, ContDiff ℝ 1 (χR R) := fun R => hχ.comp (contDiff_id.const_smul R⁻¹)
  have hχR0 : ∀ R > 0, ∀ x, 2 * R < ‖x‖ → χR R x = 0 := by
    intro R hR x hx
    change χ (R⁻¹ • x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hts hm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR] at this
    rw [inv_mul_le_iff₀ hR] at this
    linarith
  have hχRcs : ∀ R > 0, HasCompactSupport (χR R) := fun R hR =>
    HasCompactSupport.intro (isCompact_closedBall 0 (2 * R)) fun x hx => by
      rw [mem_closedBall_zero_iff, not_le] at hx; exact hχR0 R hR x hx
  -- the shell bound
  have hshell : ∀ ε > 0, ∃ R₁ > 0, ∀ R ≥ R₁, |∫ x, χR R x * T i j x| ≤ 24 * C * ε * V := by
    intro ε hε
    obtain ⟨R₀, hR₀, hR₀b⟩ := hdecay ε hε
    refine ⟨R₀, hR₀, fun R hR => ?_⟩
    have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR
    rw [cutoff_parts T hT hstat (hχRC R) (hχRcs R hRpos) i j, abs_neg]
    have hterm : ∀ ℓ, |∫ x, fderiv ℝ (χR R) x (EuclideanSpace.single ℓ 1) *
        (EuclideanSpace.proj i x * T ℓ j x)| ≤ 8 * C * ε * V := by
      intro ℓ
      have hpt : ∀ x, ‖fderiv ℝ (χR R) x (EuclideanSpace.single ℓ 1) *
          (EuclideanSpace.proj i x * T ℓ j x)‖ ≤
          (closedBall (0 : E3) (2 * R)).indicator (fun _ => C * ε / R ^ 3) x := by
        intro x
        rw [hχR, fderiv_rescale (hχ.differentiable one_ne_zero)]
        by_cases hx1 : ‖x‖ < R
        · have : ‖R⁻¹ • x‖ < 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos, inv_mul_lt_iff₀ hRpos]
            linarith
          rw [hd0 _ this]
          simp only [zero_apply, mul_zero, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) x
        by_cases hx2 : 2 * R < ‖x‖
        · have hns : R⁻¹ • x ∉ tsupport χ := by
            intro hm
            have := hts hm
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos,
              inv_mul_le_iff₀ hRpos] at this
            linarith
          have : fderiv ℝ χ (R⁻¹ • x) = 0 := by
            by_contra hne
            exact hns (support_fderiv_subset ℝ hne)
          rw [this]
          simp only [zero_apply, mul_zero, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => by positivity) x
        push Not at hx1 hx2
        have hmem : x ∈ closedBall (0 : E3) (2 * R) := mem_closedBall_zero_iff.mpr hx2
        rw [Set.indicator_of_mem hmem]
        have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hRpos hx1
        have hD : |fderiv ℝ χ (R⁻¹ • x) (EuclideanSpace.single ℓ 1)| ≤ C := by
          have := (fderiv ℝ χ (R⁻¹ • x)).le_opNorm (EuclideanSpace.single ℓ 1)
          rw [show ‖EuclideanSpace.single ℓ (1 : ℝ)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at this
          exact this.trans (hC _)
        have hP : |EuclideanSpace.proj i x| ≤ ‖x‖ := by
          have := PiLp.norm_apply_le x i
          simpa [Real.norm_eq_abs] using this
        have hTb := hR₀b ℓ x (le_trans hR hx1)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hRpos]
        have hx3 : 0 < ‖x‖ ^ 3 := by positivity
        calc R⁻¹ * |fderiv ℝ χ (R⁻¹ • x) (EuclideanSpace.single ℓ 1)| *
              (|EuclideanSpace.proj i x| * |T ℓ j x|)
            ≤ R⁻¹ * C * (‖x‖ * (ε / ‖x‖ ^ 3)) := by gcongr
          _ = C * ε / (R * ‖x‖ ^ 2) := by field_simp
          _ ≤ C * ε / R ^ 3 := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity)
              rw [pow_succ']; gcongr
      calc |∫ x, fderiv ℝ (χR R) x (EuclideanSpace.single ℓ 1) *
              (EuclideanSpace.proj i x * T ℓ j x)|
          = ‖∫ x, fderiv ℝ (χR R) x (EuclideanSpace.single ℓ 1) *
              (EuclideanSpace.proj i x * T ℓ j x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, (closedBall (0 : E3) (2 * R)).indicator (fun _ => C * ε / R ^ 3) x :=
            norm_integral_le_of_norm_le
              ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
                measurableSet_closedBall)
              (Eventually.of_forall hpt)
        _ = 8 * C * ε * V := by
            rw [integral_indicator_const _ measurableSet_closedBall,
              Measure.addHaar_real_closedBall _ _ (by positivity), hdim, smul_eq_mul, ← hV]
            field_simp
            ring
    calc |∑ ℓ, ∫ x, fderiv ℝ (χR R) x (EuclideanSpace.single ℓ 1) *
          (EuclideanSpace.proj i x * T ℓ j x)|
        ≤ ∑ ℓ : Fin 3, |∫ x, fderiv ℝ (χR R) x (EuclideanSpace.single ℓ 1) *
          (EuclideanSpace.proj i x * T ℓ j x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ℓ : Fin 3, 8 * C * ε * V := Finset.sum_le_sum fun ℓ _ => hterm ℓ
      _ = 24 * C * ε * V := by simp; ring
  -- dominated convergence
  have hlim : Tendsto (fun R => ∫ x, χR R x * T i j x) atTop (𝓝 (∫ x, T i j x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |T i j x|)
    · exact Eventually.of_forall fun R =>
        ((hχRC R).continuous.mul (hT i j).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun R => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have := h01 (R⁻¹ • x)
      calc |χR R x| * |T i j x| ≤ 1 * |T i j x| := by
            gcongr; rw [abs_of_nonneg this.1]; exact this.2
        _ = |T i j x| := one_mul _
    · exact hint.abs
    · refine Eventually.of_forall fun x => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (‖x‖ + 1)] with R hR
      have hRpos : 0 < R := by linarith [norm_nonneg x]
      have : χR R x = 1 := by
        apply h1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRpos, inv_mul_le_iff₀ hRpos]
        linarith
      rw [this, one_mul]
  -- conclusion
  set L := ∫ x, T i j x
  have hbound : ∀ ε > 0, |L| ≤ 24 * C * ε * V := by
    intro ε hε
    obtain ⟨R₁, -, hR₁⟩ := hshell ε hε
    exact le_of_tendsto hlim.abs (eventually_atTop.mpr ⟨R₁, hR₁⟩)
  by_contra hL
  have hLpos : 0 < |L| := abs_pos.mpr hL
  set K := 24 * C * V
  have hK : 0 ≤ K := by positivity
  have := hbound (|L| / (K + 1)) (by positivity)
  rw [show 24 * C * (|L| / (K + 1)) * V = K / (K + 1) * |L| by ring] at this
  have hlt : K / (K + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

end QEG.PaperIII
