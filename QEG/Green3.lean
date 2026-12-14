module

public import QEG.Green2

@[expose] public section

/-!
# QEG, Paper I, Prop. 7.4: the fundamental solution `1/(4πr)` of `-Δ` (part 3)

Letting `ε → 0` in `green_eps`:

* right side: `∫ η_ε f → f(0)` (`tendsto_eta`), since `∫ η_ε = 1`, `∫ η_ε ‖x‖ = 2|ε|`
  and `f` is Lipschitz;
* left side: `∫ G_ε Δf → ∫ G Δf` with `G = 1/(4π‖x‖)` (dominated convergence; `G` is
  locally integrable in `ℝ³`).

**`fundamental_solution`**: `∫ G (-Δf) = f(0)` for every `C²` compactly supported `f`.
-/

namespace QEG.Green

open MeasureTheory Filter Topology Real Set InnerProductSpace

/-! ## Radial facts -/

/-- Antiderivative of `3ε² r³ / (s²√s)`: `H = -3ε²/√s + ε⁴/(s√s)`. -/
noncomputable def H (ε r : ℝ) : ℝ :=
  -3 * ε ^ 2 / √(r ^ 2 + ε ^ 2) + ε ^ 4 / ((r ^ 2 + ε ^ 2) * √(r ^ 2 + ε ^ 2))

theorem hasDerivAt_H {ε : ℝ} (hε : ε ≠ 0) (r : ℝ) :
    HasDerivAt (H ε) (3 * ε ^ 2 * r ^ 3 / ((r ^ 2 + ε ^ 2) ^ 2 * √(r ^ 2 + ε ^ 2))) r := by
  have hs : 0 < r ^ 2 + ε ^ 2 := by positivity
  have hq : 0 < √(r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hs
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).add_const (ε ^ 2)
  have h2 := h1.sqrt hs.ne'
  have h3 : HasDerivAt (H ε) _ r :=
    ((hasDerivAt_const r (-3 * ε ^ 2)).fun_div h2 hq.ne').fun_add
      ((hasDerivAt_const r (ε ^ 4)).fun_div (h1.fun_mul h2) (mul_pos hs hq).ne')
  refine h3.congr_deriv ?_
  have hsq : √(r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt hs.le
  field_simp
  linear_combination (-2 * r * ε ^ 4 - 3 * r ^ 3 * ε ^ 2) * hsq

theorem tendsto_H (ε : ℝ) : Tendsto (H ε) atTop (𝓝 0) := by
  have hs : Tendsto (fun r : ℝ => r ^ 2 + ε ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have hq : Tendsto (fun r : ℝ => √(r ^ 2 + ε ^ 2)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hs
  have h1 := (tendsto_const_nhds (x := -3 * ε ^ 2)).div_atTop hq
  have h2 := (tendsto_const_nhds (x := ε ^ 4)).div_atTop (hs.atTop_mul_atTop₀ hq)
  have := h1.add h2
  rw [add_zero] at this
  exact this

theorem H_zero {ε : ℝ} (hε : ε ≠ 0) : H ε 0 = -2 * |ε| := by
  have ha : 0 < |ε| := abs_pos.mpr hε
  have e2 : ε ^ 2 = |ε| ^ 2 := (sq_abs ε).symm
  simp only [H, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    Real.sqrt_sq_eq_abs]
  rw [show ε ^ 4 = (ε ^ 2) ^ 2 by ring, e2]
  field_simp
  ring

theorem integrableOn_r3eta {ε : ℝ} (hε : ε ≠ 0) :
    IntegrableOn (fun y : ℝ => 3 * ε ^ 2 * y ^ 3 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2)))
      (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hasDerivAt_H hε y)
    (fun y hy => by have : (0 : ℝ) < y := hy; positivity) (tendsto_H ε)

theorem integrableOn_r2eta {ε : ℝ} (hε : ε ≠ 0) :
    IntegrableOn (fun y : ℝ => 3 * ε ^ 2 * y ^ 2 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2)))
      (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hasDerivAt_F hε y)
    (fun y _ => by positivity) (tendsto_F ε)

/-- `η_ε(‖x‖)` is integrable on `ℝ³`. -/
theorem integrable_eta {ε : ℝ} (hε : ε ≠ 0) : Integrable (fun x : E3 => η ε ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume (f := η ε), finrank_euclideanSpace, Fintype.card_fin]
  have e : (fun y : ℝ => y ^ (3 - 1) • η ε y) = fun y => (1 / (4 * π)) *
      (3 * ε ^ 2 * y ^ 2 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2))) := by
    funext y; simp only [η, smul_eq_mul, show (3 - 1 : ℕ) = 2 from rfl]; field_simp
  rw [e]; exact (integrableOn_r2eta hε).const_mul _

/-- `η_ε(‖x‖) ‖x‖` is integrable on `ℝ³`. -/
theorem integrable_eta_norm {ε : ℝ} (hε : ε ≠ 0) :
    Integrable (fun x : E3 => η ε ‖x‖ * ‖x‖) := by
  rw [integrable_fun_norm_addHaar volume (f := fun y => η ε y * y), finrank_euclideanSpace,
    Fintype.card_fin]
  have e : (fun y : ℝ => y ^ (3 - 1) • (η ε y * y)) = fun y => (1 / (4 * π)) *
      (3 * ε ^ 2 * y ^ 3 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2))) := by
    funext y; simp only [η, smul_eq_mul, show (3 - 1 : ℕ) = 2 from rfl]; field_simp
  rw [e]; exact (integrableOn_r3eta hε).const_mul _

/-- **`∫_{ℝ³} η_ε ‖x‖ = 2|ε|`.** -/
theorem integral_eta_norm {ε : ℝ} (hε : ε ≠ 0) : ∫ x : E3, η ε ‖x‖ * ‖x‖ = 2 * |ε| := by
  rw [integral_fun_norm_addHaar volume (fun y => η ε y * y), finrank_euclideanSpace,
    Fintype.card_fin, volume_ball_three]
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ => hasDerivAt_H hε y)
    (integrableOn_r3eta hε) (tendsto_H ε)
  rw [H_zero hε] at hI
  have e : (fun y : ℝ => y ^ (3 - 1) • (η ε y * y)) = fun y => (1 / (4 * π)) *
      (3 * ε ^ 2 * y ^ 3 / ((y ^ 2 + ε ^ 2) ^ 2 * √(y ^ 2 + ε ^ 2))) := by
    funext y; simp only [η, smul_eq_mul, show (3 - 1 : ℕ) = 2 from rfl]; field_simp
  rw [e, integral_const_mul, hI]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem continuous_eta {ε : ℝ} (hε : ε ≠ 0) : Continuous (fun x : E3 => η ε ‖x‖) := by
  unfold η
  have hs : ∀ x : E3, 0 < ‖x‖ ^ 2 + ε ^ 2 := fun x => by positivity
  refine continuous_const.div (continuous_const.mul ?_) (fun x => ?_)
  · exact ((continuous_norm.pow 2).add continuous_const).pow 2 |>.mul
      ((continuous_norm.pow 2).add continuous_const).sqrt
  · exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) Real.pi_pos)
      (mul_pos (pow_pos (hs x) 2) (Real.sqrt_pos.mpr (hs x)))).ne'

/-- **The approximate identity.** `∫ η_ε f → f(0)` as `ε → 0`. -/
theorem tendsto_eta {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    Tendsto (fun ε => ∫ x, η ε ‖x‖ * f x) (𝓝[≠] 0) (𝓝 (f 0)) := by
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hcs (by norm_num)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun ε : ℝ => 2 * (L : ℝ) * |ε|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => 2 * (L : ℝ) * |ε|) (𝓝 0) (𝓝 (2 * L * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg ((∫ x, η ε ‖x‖ * f x) - f 0))
    ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : ε ≠ 0 := hε
  have hi1 : Integrable (fun x : E3 => η ε ‖x‖ * f x) :=
    ((continuous_eta hε).mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hi2 : Integrable (fun x : E3 => η ε ‖x‖ * f 0) := (integrable_eta hε).mul_const _
  have hrw : (∫ x, η ε ‖x‖ * f x) - f 0 = ∫ x, η ε ‖x‖ * (f x - f 0) := by
    have : f 0 = ∫ x : E3, η ε ‖x‖ * f 0 := by rw [integral_mul_const, integral_eta hε, one_mul]
    conv_lhs => rw [this]
    rw [← integral_sub hi1 hi2]
    congr 1; funext x; ring
  rw [hrw]
  have hbound : ∀ x : E3, ‖η ε ‖x‖ * (f x - f 0)‖ ≤ (L : ℝ) * (η ε ‖x‖ * ‖x‖) := by
    intro x
    have hη : 0 ≤ η ε ‖x‖ := by unfold η; positivity
    have hd : |f x - f 0| ≤ L * ‖x‖ := by
      have := hL.dist_le_mul x 0
      rwa [Real.dist_eq, dist_zero_right] at this
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη]
    nlinarith
  calc ‖∫ x, η ε ‖x‖ * (f x - f 0)‖ ≤ ∫ x, (L : ℝ) * (η ε ‖x‖ * ‖x‖) :=
        norm_integral_le_of_norm_le ((integrable_eta_norm hε).const_mul _)
          (Eventually.of_forall hbound)
    _ = 2 * L * |ε| := by rw [integral_const_mul, integral_eta_norm hε]; ring

/-! ## The left side -/

/-- The Newtonian kernel `G(x) = 1/(4π‖x‖)`. -/
noncomputable def G0 (x : E3) : ℝ := 1 / (4 * π * ‖x‖)

theorem lap_term_contDiff {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (v : E3) :
    ContDiff ℝ 1 (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem continuous_lap {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (lap f) := by
  unfold lap
  exact continuous_finsetSum _ fun i _ => continuous_fderiv_apply (lap_term_contDiff hf _) _

theorem hasCompactSupport_lap {f : E3 → ℝ} (hcs : HasCompactSupport f) :
    HasCompactSupport (lap f) := by
  have hT : ∀ i : Fin 3, HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ f y
      (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) :=
    fun i => (hcs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _
  have e : lap f = fun x => fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single 0 1)) x
      (EuclideanSpace.single 0 1) + fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single 1 1)) x
      (EuclideanSpace.single 1 1) + fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single 2 1)) x
      (EuclideanSpace.single 2 1) := by
    funext x; simp [lap, Fin.sum_univ_three]
  rw [e]
  exact ((hT 0).add (hT 1)).add (hT 2)

/-- `G` cut off at radius `R` is integrable on `ℝ³`. -/
theorem integrable_G0_cut (R : ℝ) :
    Integrable (fun x : E3 => if ‖x‖ ≤ R then G0 x else 0) := by
  have e1 : (fun x : E3 => if ‖x‖ ≤ R then G0 x else 0) =
      fun x => (fun y : ℝ => if y ≤ R then 1 / (4 * π * y) else 0) ‖x‖ := by
    funext x; simp [G0]
  rw [e1]
  refine (integrable_fun_norm_addHaar volume
    (f := fun y : ℝ => if y ≤ R then 1 / (4 * π * y) else 0)).2 ?_
  rw [finrank_euclideanSpace, Fintype.card_fin]
  have e2 : ∀ y ∈ Ioi (0 : ℝ), (fun y : ℝ => y ^ (3 - 1) • (if y ≤ R then 1 / (4 * π * y) else 0)) y
      = (Iic R).indicator (fun y => y / (4 * π)) y := by
    intro y hy
    have hy : (0 : ℝ) < y := hy
    simp only [smul_eq_mul, show (3 - 1 : ℕ) = 2 from rfl, Set.indicator, mem_Iic]
    split_ifs
    · field_simp
    · simp
  refine IntegrableOn.congr_fun ?_ (fun y hy => (e2 y hy).symm) measurableSet_Ioi
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
    Measure.restrict_restrict measurableSet_Iic]
  have : Iic R ∩ Ioi (0 : ℝ) ⊆ Icc 0 R := fun y hy => ⟨hy.2.le, hy.1⟩
  exact ((continuous_id.div_const _).integrableOn_Icc).mono_set this

theorem Geps_le {ε : ℝ} {x : E3} (hx : x ≠ 0) : |Geps ε x| ≤ G0 x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : ‖x‖ ≤ √(‖x‖ ^ 2 + ε ^ 2) := by
    have := Real.abs_le_sqrt (x := ‖x‖) (y := ‖x‖ ^ 2 + ε ^ 2) (by nlinarith [sq_nonneg ε])
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hq : 0 < √(‖x‖ ^ 2 + ε ^ 2) := lt_of_lt_of_le hn hle
  rw [Geps, G0, abs_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])

theorem tendsto_Geps {x : E3} (hx : x ≠ 0) :
    Tendsto (fun ε => Geps ε x) (𝓝[≠] 0) (𝓝 (G0 x)) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : Tendsto (fun ε : ℝ => √(‖x‖ ^ 2 + ε ^ 2)) (𝓝 0) (𝓝 (√(‖x‖ ^ 2 + 0 ^ 2))) :=
    ((continuous_const.add (continuous_pow 2)).sqrt).tendsto 0
  rw [show √(‖x‖ ^ 2 + (0 : ℝ) ^ 2) = ‖x‖ by simp [Real.sqrt_sq hn.le]] at h1
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div (h1.const_mul (4 * π))
    (by positivity)
  exact h2.mono_left nhdsWithin_le_nhds

/-- **The left side.** `∫ G_ε Δf → ∫ G Δf`. -/
theorem tendsto_left {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    Tendsto (fun ε => ∫ x, Geps ε x * lap f x) (𝓝[≠] 0) (𝓝 (∫ x, G0 x * lap f x)) := by
  have hc := continuous_lap hf
  have hcs' := hasCompactSupport_lap hcs
  obtain ⟨M, hM⟩ := hcs'.exists_bound_of_continuous hc
  obtain ⟨R, hR⟩ := hcs'.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ x : E3, R < ‖x‖ → lap f x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => M * (if ‖x‖ ≤ R then G0 x else 0)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (((contDiff_Geps hε).continuous).mul hc).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with x hx
    have hx : x ≠ 0 := hx
    have hG := Geps_le (ε := ε) hx
    have hG0 : 0 ≤ G0 x := by unfold G0; positivity
    rw [Real.norm_eq_abs, abs_mul]
    split_ifs with h
    · have := hM x
      rw [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (lap f x), abs_nonneg (Geps ε x)]
    · rw [hzero x (by linarith), abs_zero, mul_zero, mul_zero]
  · exact (integrable_G0_cut R).const_mul M
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with x hx
    exact (tendsto_Geps hx).mul_const _

/-- **`1/(4πr)` is the fundamental solution of `-Δ` in `ℝ³`.** For every `C²` compactly
supported `f`, `∫ G (-Δf) = f(0)`. -/
theorem fundamental_solution {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ x, G0 x * (-lap f x) = f 0 := by
  have h1 := tendsto_left hf hcs
  have h2 : Tendsto (fun ε => ∫ x, Geps ε x * lap f x) (𝓝[≠] 0) (𝓝 (-f 0)) := by
    refine (tendsto_eta hf hcs).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (green_eps hε hf hcs).symm
  have := tendsto_nhds_unique h1 h2
  simp only [mul_neg, integral_neg, this, neg_neg]

end QEG.Green
