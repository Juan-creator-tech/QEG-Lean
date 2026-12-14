module

public import QEG.Green3

@[expose] public section

/-!
# QEG, Paper I, Prop. 7.4: the static response is the Newtonian potential

* `fundamental_solution_at`: `∫ G(x - y) (-Δf)(x) dx = f(y)`.
* `potential_weak`: for a continuous compactly supported source `ρ`, the potential
  `u(x) = ∫ G(x - y) ρ(y) dy` solves `-Δu = ρ` weakly: `∫ u (-Δf) = ∫ ρ f` (Fubini).
* `static_potential_solves`: the static scalar of `static_tail`,
  `φ(x) = (1/(8πz)) ∫ ρ(y)/‖x - y‖ dy`, solves the static equation `-2zΔφ = ρ` weakly.
  This replaces the citation of the Fourier transform of `|k|⁻²` in the static tails.
-/

namespace QEG.Green

open MeasureTheory Filter Topology Real Set InnerProductSpace Function

theorem lap_translate {f : E3 → ℝ} (y : E3) :
    lap (fun z => f (z + y)) = fun z => lap f (z + y) := by
  funext z
  simp only [lap]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun y' => fderiv ℝ (fun z => f (z + y)) y' (EuclideanSpace.single i 1)) =
      fun y' => (fun w => fderiv ℝ f w (EuclideanSpace.single i 1)) (y' + y) := by
    funext y'; rw [fderiv_comp_add_right]
  rw [h1, fderiv_comp_add_right (f := fun w => fderiv ℝ f w (EuclideanSpace.single i 1))]

/-- **The fundamental solution, centred at `y`.** -/
theorem fundamental_solution_at {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f)
    (y : E3) : ∫ x, G0 (x - y) * (-lap f x) = f y := by
  have hf' : ContDiff ℝ 2 (fun z => f (z + y)) := hf.comp (contDiff_id.add contDiff_const)
  have hcs' : HasCompactSupport (fun z => f (z + y)) :=
    hcs.comp_homeomorph (Homeomorph.addRight y)
  have h := fundamental_solution hf' hcs'
  rw [lap_translate] at h
  simp only [zero_add] at h
  rw [← h, ← integral_sub_right_eq_self (fun x => G0 x * -lap f (x + y)) y]
  simp only [sub_add_cancel]

theorem measurable_G0 : Measurable G0 := by
  unfold G0; exact measurable_const.div (measurable_const.mul measurable_norm)

theorem G0_nonneg (x : E3) : 0 ≤ G0 x := by unfold G0; positivity

/-- `G` cut off at radius `R`. -/
noncomputable def Kcut (R : ℝ) (z : E3) : ℝ := if ‖z‖ ≤ R then G0 z else 0

theorem measurable_Kcut (R : ℝ) : Measurable (Kcut R) := by
  unfold Kcut
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_G0
    measurable_const

theorem Kcut_nonneg (R : ℝ) (z : E3) : 0 ≤ Kcut R z := by
  unfold Kcut; split_ifs
  · exact G0_nonneg z
  · exact le_rfl

/-- The dominating function on `ℝ³ × ℝ³` is integrable. -/
theorem integrable_dom (C R R1 : ℝ) :
    Integrable (fun p : E3 × E3 =>
      (C * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) p.2) * Kcut R (p.1 - p.2))
      (volume.prod volume) := by
  have hmeas : AEStronglyMeasurable (fun p : E3 × E3 =>
      (C * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) p.2) * Kcut R (p.1 - p.2))
      (volume.prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_const.mul ((measurable_const.indicator Metric.isClosed_closedBall.measurableSet).comp
      measurable_snd)).mul ((measurable_Kcut R).comp (measurable_fst.sub measurable_snd))
  rw [integrable_prod_iff' hmeas]
  have hK : Integrable (Kcut R) := by unfold Kcut; exact integrable_G0_cut R
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · exact (hK.comp_sub_right y).const_mul
      (C * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) y)
  have e : (fun y : E3 => ∫ x, ‖(C * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) y) *
      Kcut R (x - y)‖) = fun y => |C * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) y|
        * ∫ x, Kcut R x := by
    funext y
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Kcut_nonneg R _)]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => Kcut R x) y, abs_mul]
  rw [e]
  refine Integrable.mul_const ?_ _
  have e2 : (fun y : E3 => |C * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) y|) =
      (Metric.closedBall (0 : E3) R1).indicator (fun _ => |C|) := by
    funext y
    by_cases hy : y ∈ Metric.closedBall (0 : E3) R1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, abs_zero]
  rw [e2, integrable_indicator_iff Metric.isClosed_closedBall.measurableSet]
  exact integrableOn_const (measure_closedBall_lt_top).ne

/-- **The Newtonian potential solves `-Δu = ρ` weakly.** -/
theorem potential_weak {ρ : E3 → ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ x, (∫ y, G0 (x - y) * ρ y) * (-lap f x) = ∫ y, ρ y * f y := by
  have hc := continuous_lap hf
  have hcs' := hasCompactSupport_lap hcs
  obtain ⟨Mf, hMf⟩ := hcs'.exists_bound_of_continuous hc
  obtain ⟨Mr, hMr⟩ := hρs.exists_bound_of_continuous hρ
  obtain ⟨R2, hR2⟩ := hcs'.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R1, hR1⟩ := hρs.isCompact.isBounded.subset_closedBall 0
  have hz2 : ∀ x : E3, R2 < ‖x‖ → lap f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => by have := hR2 h; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
  have hz1 : ∀ y : E3, R1 < ‖y‖ → ρ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport
    fun h => by have := hR1 h; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
  set F : E3 → E3 → ℝ := fun x y => G0 (x - y) * ρ y * (-lap f x) with hF
  have hint : Integrable (uncurry F) (volume.prod volume) := by
    refine (integrable_dom (Mr * Mf) (R1 + R2) R1).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact ((measurable_G0.comp (measurable_fst.sub measurable_snd)).mul
        (hρ.measurable.comp measurable_snd)).mul (hc.measurable.comp measurable_fst).neg
    · obtain ⟨x, y⟩ := p
      simp only [uncurry_apply_pair, hF, norm_mul, norm_neg, Real.norm_eq_abs,
        abs_of_nonneg (G0_nonneg _)]
      by_cases hy : ‖y‖ ≤ R1
      · by_cases hx : ‖x‖ ≤ R2
        · have hxy : ‖x - y‖ ≤ R1 + R2 := by
            have := norm_sub_le x y; linarith
          have h1 := hMr y; have h2 := hMf x
          rw [Real.norm_eq_abs] at h1 h2
          simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_true, mul_one,
            Kcut, hxy]
          have := G0_nonneg (x - y)
          have hb : |ρ y| * |lap f x| ≤ Mr * Mf :=
            mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
          nlinarith [abs_nonneg (ρ y), abs_nonneg (lap f x)]
        · rw [hz2 x (by linarith), abs_zero, mul_zero]
          exact mul_nonneg (by
            simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_true, mul_one]
            exact (abs_nonneg _).trans (hMr y) |>.trans' le_rfl |> fun _ =>
              mul_nonneg ((abs_nonneg _).trans (by simpa using hMr y))
                ((abs_nonneg _).trans (by simpa using hMf x))) (Kcut_nonneg _ _)
      · rw [hz1 y (by linarith), abs_zero, mul_zero, zero_mul]
        simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_false, mul_zero,
          zero_mul, le_refl]
  calc ∫ x, (∫ y, G0 (x - y) * ρ y) * (-lap f x)
      = ∫ x, ∫ y, F x y := by
        congr 1; funext x; rw [← integral_mul_const]
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hint
    _ = ∫ y, ρ y * ∫ x, G0 (x - y) * (-lap f x) := by
        congr 1; funext y; rw [← integral_const_mul]; congr 1; funext x; simp only [hF]; ring
    _ = ∫ y, ρ y * f y := by
        congr 1; funext y; rw [fundamental_solution_at hf hcs]

/-- **The static scalar solves the static equation.** `φ(x) = (1/(8πz)) ∫ ρ(y)/‖x - y‖ dy`, the
expression of `static_tail` in `ℝ³`, satisfies `-2zΔφ = ρ` weakly. -/
theorem static_potential_solves {ρ : E3 → ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    {z : ℝ} (hz : z ≠ 0) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ x, ((1 / (8 * π * z)) * ∫ y, ρ y / ‖x - y‖) * (-2 * z * lap f x) = ∫ y, ρ y * f y := by
  rw [← potential_weak hρ hρs hf hcs]
  congr 1; funext x
  have e : ∫ y, ρ y / ‖x - y‖ = 4 * π * ∫ y, G0 (x - y) * ρ y := by
    rw [← integral_const_mul]; congr 1; funext y
    simp only [G0]; field_simp
  rw [e]; field_simp; ring

end QEG.Green
