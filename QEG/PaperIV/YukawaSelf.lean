module

public import Mathlib
public import QEG.PaperIV.YukawaGreen

/-!
# Paper IV: the self-energy of a mollified Yukawa source

For a continuous compactly supported profile `ρ` and its mollification
`ρ_ε(x) = ε⁻³ ρ(x/ε)`, the self-energy `E(ε) = ∬ ρ_ε(x) G_m(x - y) ρ_ε(y)` satisfies
`ε E(ε) → ∬ ρ(x) ρ(y)/(4π‖x - y‖)`, and the limit is positive for a nonzero nonnegative `ρ`:
the self-energy grows like the inverse mollification radius.

* `selfE_scaling`: the exact scaling identity.
* `tendsto_selfE`: the limit.
* `coulomb_self_pos`: positivity of the limit.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set InnerProductSpace QEG.Green

namespace QEG.PaperIV

/-- The mollified source `ρ_ε(x) = ε⁻³ ρ(x/ε)`. -/
noncomputable def moll (ρ : E3 → ℝ) (ε : ℝ) (x : E3) : ℝ := (ε ^ 3)⁻¹ * ρ (ε⁻¹ • x)

/-- The self-energy of the mollified source. -/
noncomputable def selfE (m : ℝ) (ρ : E3 → ℝ) (ε : ℝ) : ℝ :=
  ∫ p : E3 × E3, moll ρ ε p.1 * Gm m (p.1 - p.2) * moll ρ ε p.2

lemma finrank_E3E3 : Module.finrank ℝ (E3 × E3) = 6 := by
  rw [Module.finrank_prod, finrank_euclideanSpace, Fintype.card_fin]

lemma Gm_smul {m ε : ℝ} (hε : 0 < ε) (z : E3) :
    Gm m (ε • z) = ε⁻¹ * (Real.exp (-m * ε * ‖z‖) * G0 z) := by
  unfold Gm G0
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  field_simp

/-- **Scaling identity.** `E(ε) = ε⁻¹ ∬ ρ(x) ρ(y) e^{-m ε ‖x-y‖} G₀(x - y)`. -/
theorem selfE_scaling (m : ℝ) (ρ : E3 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    selfE m ρ ε = ε⁻¹ * ∫ p : E3 × E3,
      ρ p.1 * ρ p.2 * (Real.exp (-m * ε * ‖p.1 - p.2‖) * G0 (p.1 - p.2)) := by
  unfold selfE
  haveI : (volume : Measure (E3 × E3)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  set f : E3 × E3 → ℝ := fun p => moll ρ ε p.1 * Gm m (p.1 - p.2) * moll ρ ε p.2
  have h := Measure.integral_comp_smul (μ := (volume : Measure (E3 × E3))) f ε
  rw [finrank_E3E3] at h
  have hpos : 0 < ε ^ 6 := by positivity
  rw [abs_of_pos (inv_pos.mpr hpos), smul_eq_mul] at h
  have e : ∀ p : E3 × E3, f (ε • p) = (ε ^ 6)⁻¹ * (ε⁻¹ *
      (ρ p.1 * ρ p.2 * (Real.exp (-m * ε * ‖p.1 - p.2‖) * G0 (p.1 - p.2)))) := by
    intro p
    simp only [f, moll, Prod.smul_fst, Prod.smul_snd, smul_smul, inv_mul_cancel₀ hε.ne', one_smul,
      ← smul_sub, Gm_smul hε]
    ring
  simp only [e] at h
  rw [integral_const_mul, integral_const_mul] at h
  have : ∫ p, f p = ε⁻¹ * ∫ p : E3 × E3,
      ρ p.1 * ρ p.2 * (Real.exp (-m * ε * ‖p.1 - p.2‖) * G0 (p.1 - p.2)) := by
    have h6 : (ε ^ 6)⁻¹ ≠ 0 := inv_ne_zero hpos.ne'
    exact (mul_left_cancel₀ h6 h).symm
  exact this

/-- The Coulomb self-interaction `∬ ρ(x) ρ(y) G₀(x - y)` of the profile. -/
noncomputable def coulombSelf (ρ : E3 → ℝ) : ℝ :=
  ∫ p : E3 × E3, ρ p.1 * ρ p.2 * G0 (p.1 - p.2)

lemma integrable_coulomb_dom {ρ : E3 → ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ) :
    ∃ g : E3 × E3 → ℝ, Integrable g (volume.prod volume) ∧
      ∀ p : E3 × E3, |ρ p.1 * ρ p.2| * G0 (p.1 - p.2) ≤ g p := by
  obtain ⟨M, hM⟩ := hρs.exists_bound_of_continuous hρ
  obtain ⟨R1, hR1⟩ := hρs.isCompact.isBounded.subset_closedBall 0
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hz1 : ∀ y : E3, R1 < ‖y‖ → ρ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport
    fun h => by have := hR1 h; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
  refine ⟨fun p => (M * M * (Metric.closedBall (0 : E3) R1).indicator (fun _ => (1 : ℝ)) p.2) *
    Kcut (R1 + R1) (p.1 - p.2), integrable_dom (M * M) (R1 + R1) R1, fun ⟨x, y⟩ => ?_⟩
  simp only
  have hG := G0_nonneg (x - y)
  by_cases hy : ‖y‖ ≤ R1
  · by_cases hx : ‖x‖ ≤ R1
    · have hxy : ‖x - y‖ ≤ R1 + R1 := by have := norm_sub_le x y; linarith
      simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_true, mul_one,
        Kcut, hxy]
      have h1 := hM x; have h2 := hM y
      rw [Real.norm_eq_abs] at h1 h2
      have hb : |ρ x * ρ y| ≤ M * M := by
        rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hM0
      exact mul_le_mul_of_nonneg_right hb hG
    · rw [hz1 x (by linarith), zero_mul, abs_zero, zero_mul]
      exact mul_nonneg (by
        simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_true, mul_one]
        positivity) (Kcut_nonneg _ _)
  · rw [hz1 y (by linarith), mul_zero, abs_zero, zero_mul]
    simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_false, mul_zero,
      zero_mul, le_refl]

/-- **Growth of the self-energy.** `ε E(ε) → ∬ ρ(x) ρ(y) G₀(x - y)` as `ε → 0⁺` (`m ≥ 0`). -/
theorem tendsto_selfE {m : ℝ} (hm : 0 ≤ m) {ρ : E3 → ℝ} (hρ : Continuous ρ)
    (hρs : HasCompactSupport ρ) :
    Tendsto (fun ε => ε * selfE m ρ ε) (𝓝[>] 0) (𝓝 (coulombSelf ρ)) := by
  obtain ⟨g, hg, hbound⟩ := integrable_coulomb_dom hρ hρs
  have hmeasG : Measurable (fun p : E3 × E3 => G0 (p.1 - p.2)) :=
    measurable_G0.comp (measurable_fst.sub measurable_snd)
  have hlim : Tendsto (fun ε => ∫ p : E3 × E3,
      ρ p.1 * ρ p.2 * (Real.exp (-m * ε * ‖p.1 - p.2‖) * G0 (p.1 - p.2))) (𝓝[>] 0)
      (𝓝 (coulombSelf ρ)) := by
    unfold coulombSelf
    rw [Measure.volume_eq_prod]
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
    · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
      exact ((hρ.measurable.comp measurable_fst).mul (hρ.measurable.comp measurable_snd)).mul
        ((Real.measurable_exp.comp (measurable_const.mul
          (measurable_norm.comp (measurable_fst.sub measurable_snd)))).mul hmeasG)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun p => ?_
      have hε : 0 < ε := hε
      have he : Real.exp (-m * ε * ‖p.1 - p.2‖) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg (mul_nonneg hm hε.le) (norm_nonneg (p.1 - p.2)); linarith
      have he0 := (Real.exp_pos (-m * ε * ‖p.1 - p.2‖)).le
      have hG := G0_nonneg (p.1 - p.2)
      rw [Real.norm_eq_abs, abs_mul (ρ p.1 * ρ p.2), abs_of_nonneg (mul_nonneg he0 hG)]
      calc |ρ p.1 * ρ p.2| * (Real.exp (-m * ε * ‖p.1 - p.2‖) * G0 (p.1 - p.2))
          ≤ |ρ p.1 * ρ p.2| * (1 * G0 (p.1 - p.2)) := by gcongr
        _ = |ρ p.1 * ρ p.2| * G0 (p.1 - p.2) := by ring
        _ ≤ g p := hbound p
    · refine Eventually.of_forall fun p => ?_
      have hc : Tendsto (fun ε : ℝ => Real.exp (-m * ε * ‖p.1 - p.2‖)) (𝓝 0) (𝓝 1) := by
        have : Continuous (fun ε : ℝ => Real.exp (-m * ε * ‖p.1 - p.2‖)) := by fun_prop
        simpa using this.tendsto 0
      have := (hc.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).mul_const (G0 (p.1 - p.2))
      simpa using this.const_mul (ρ p.1 * ρ p.2)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [selfE_scaling m ρ hε, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- The limit is positive for a nonzero nonnegative continuous compactly supported profile. -/
theorem coulomb_self_pos {ρ : E3 → ℝ} (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    (h0 : 0 ≤ ρ) (hne : ρ ≠ 0) : 0 < coulombSelf ρ := by
  obtain ⟨g, hg, hbound⟩ := integrable_coulomb_dom hρ hρs
  have hF0 : 0 ≤ fun p : E3 × E3 => ρ p.1 * ρ p.2 * G0 (p.1 - p.2) := fun p =>
    mul_nonneg (mul_nonneg (h0 _) (h0 _)) (G0_nonneg _)
  have hmeas : Measurable (fun p : E3 × E3 => ρ p.1 * ρ p.2 * G0 (p.1 - p.2)) :=
    ((hρ.measurable.comp measurable_fst).mul (hρ.measurable.comp measurable_snd)).mul
      (measurable_G0.comp (measurable_fst.sub measurable_snd))
  have hint : Integrable (fun p : E3 × E3 => ρ p.1 * ρ p.2 * G0 (p.1 - p.2)) (volume.prod volume) :=
    hg.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (G0_nonneg _)]; exact hbound p)
  unfold coulombSelf
  rw [Measure.volume_eq_prod, integral_pos_iff_support_of_nonneg hF0 hint]
  -- two disjoint balls inside the positivity set of `ρ`
  obtain ⟨x0, hx0⟩ : ∃ x0, ρ x0 ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have hpos0 : 0 < ρ x0 := lt_of_le_of_ne (h0 x0) (Ne.symm hx0)
  have hopen : IsOpen {x | 0 < ρ x} := isOpen_lt continuous_const hρ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x0 hpos0
  set e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  set x1 := x0 + (r / 2) • e
  have hd : dist x1 x0 = r / 2 := by
    simp only [x1, dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), mul_one]
  have hsub : Metric.ball x0 (r / 4) ×ˢ Metric.ball x1 (r / 4) ⊆
      Function.support (fun p : E3 × E3 => ρ p.1 * ρ p.2 * G0 (p.1 - p.2)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Metric.mem_ball] at hx hy
    have hxr : 0 < ρ x := hball (by rw [Metric.mem_ball]; linarith)
    have hyr : 0 < ρ y := hball (by rw [Metric.mem_ball]; linarith [dist_triangle y x1 x0])
    have hxy : x ≠ y := by
      intro h; subst h
      have := dist_triangle x1 x x0
      rw [dist_comm] at hy; linarith
    have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hG : 0 < G0 (x - y) := by unfold G0; positivity
    exact (mul_pos (mul_pos hxr hyr) hG).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (Metric.measure_ball_pos _ _ (by positivity)).ne'
    (Metric.measure_ball_pos _ _ (by positivity)).ne'

end QEG.PaperIV
