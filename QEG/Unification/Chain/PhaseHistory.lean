module

public import QEG.Unification.Chain.PhaseSeed
public import QEG.PaperIII.ClosureAssembly

/-!
# The load of the phase loop over one history interval (Paper III, supplement, the finite-history load)

**Starting points**: the postulate, in the forms `World.no_uncaused_difference` and `one_factor`; the one-pass amplitude `z` of `PhaseSeed`.

* `history_unique`: the determination of a profile over the history interval is a bounded functional with value `1` on the constant profile `1`. Its two congruent halves carry one share
  (from the postulate), and then it is the Lebesgue integral.
* `survival_limit`: a subcell of depth `δ` leaves the fraction `(1 + δz)⁻¹` of the retained amplitude, and consecutive subcells compose; under refinement the survival at depth `t` is `e^{−zt}`.
* `loop_trace`: the kernel of the loop has one coefficient `g` in every physical direction of the phase and in the line itself (from the postulate), so its trace with the quarter-turn response `π/2` on the
  two transverse directions is `π g`.
* `history_load`: the load is `ε = 4π²(1 − e^{−z})`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperI Real

/-! ### the determination over the history interval -/

/-- the profile on the first and on the second half of the interval, brought to the whole interval -/
noncomputable def halfMap (b : Bool) : C(unitInterval, unitInterval) where
  toFun t := ⟨((t : ℝ) + if b then 1 else 0) / 2, by
    have h0 := t.2.1; have h1 := t.2.2; cases b <;> constructor <;> simp <;> linarith⟩
  continuous_toFun := by fun_prop

/-- **The history determination of the world `𝒲`** (Paper III, supplement): a bounded functional of the profile; it is the sum of the determinations of the two halves, each a copy of the whole with a share. -/
structure HistoryReading (𝒲 : World) where
  P : C(unitInterval, ℝ) →L[ℝ] ℝ
  one : P 1 = 1
  share : Bool → ℝ
  glue : ∀ f, P f = share false * P (f.comp (halfMap false)) + share true * P (f.comp (halfMap true))
  /-- no recorded datum distinguishes the two halves -/
  shares : (factorWorld 𝒲.B share).Part 𝒲

/-- the integral over the interval -/
noncomputable def meanP (f : C(unitInterval, ℝ)) : ℝ := ∫ t in (0 : ℝ)..1, f (Set.projIcc 0 1 zero_le_one t)

theorem meanP_half (f : C(unitInterval, ℝ)) : meanP f = 1 / 2 * meanP (f.comp (halfMap false)) + 1 / 2 * meanP (f.comp (halfMap true)) := by
  let g : ℝ → ℝ := fun t => f (Set.projIcc 0 1 zero_le_one t)
  have hg : Continuous g := f.continuous.comp continuous_projIcc
  have h : ∀ b : Bool, meanP (f.comp (halfMap b)) = ∫ t in (0 : ℝ)..1, g ((t + if b then 1 else 0) / 2) := by
    intro b
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    show f (halfMap b (Set.projIcc 0 1 zero_le_one t)) = f (Set.projIcc 0 1 zero_le_one ((t + if b then 1 else 0) / 2))
    congr 1
    have h2 : (t + if b then 1 else 0) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ := ht; cases b <;> constructor <;> simp <;> linarith
    rw [Set.projIcc_of_mem zero_le_one ht, Set.projIcc_of_mem zero_le_one h2]; rfl
  have e1 : ∫ t in (0 : ℝ)..1, g ((t + 0) / 2) = 2 * ∫ t in (0 : ℝ)..1 / 2, g t := by
    have := intervalIntegral.integral_comp_div (a := 0) (b := 1) g (c := 2) two_ne_zero
    simp
  have e2 : ∫ t in (0 : ℝ)..1, g ((t + 1) / 2) = 2 * ∫ t in (1 / 2 : ℝ)..1, g t := by
    have := intervalIntegral.integral_comp_div_add (a := 0) (b := 1) g (c := 2) two_ne_zero (1 / 2)
    have e : ∀ t : ℝ, (t + 1) / 2 = t / 2 + 1 / 2 := fun t => by ring
    simp_rw [e]
    rw [this]; norm_num
  rw [h, h]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [e1, e2]
  have := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 (1 / 2)) (hg.intervalIntegrable (1 / 2) 1)
  show ∫ t in (0 : ℝ)..1, g t = _
  rw [← this]; ring

theorem meanP_near (f : C(unitInterval, ℝ)) {η : ℝ} (h : ∀ s t, |f s - f t| ≤ η) : |meanP f - f 0| ≤ η := by
  have hc : Continuous fun t : ℝ => f (Set.projIcc 0 1 zero_le_one t) := f.continuous.comp continuous_projIcc
  have h1 : meanP f - f 0 = ∫ t in (0 : ℝ)..1, (f (Set.projIcc 0 1 zero_le_one t) - f 0) := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const]; simp [meanP]
  rw [h1]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun t => f (Set.projIcc 0 1 zero_le_one t) - f 0) (C := η) fun t _ => h _ _
  simpa using this

/-! ### the determination of a subcell -/

/-- the profile `1` on `[0, δ]`, `0` beyond `δ + 1/(n+1)` and linear between: continuous profiles that decrease
to the indicator of the subcell `[0, δ]` -/
noncomputable def ramp (δ : ℝ) (n : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => max 0 (min 1 (1 + ((n : ℝ) + 1) * (δ - (t : ℝ)))), by fun_prop⟩

/-- the ramp on the real line -/
noncomputable def rampR (δ : ℝ) (n : ℕ) (t : ℝ) : ℝ := max 0 (min 1 (1 + ((n : ℝ) + 1) * (δ - t)))

theorem meanP_ramp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) :
    δ ≤ meanP (ramp δ n) ∧ meanP (ramp δ n) ≤ δ + 1 / ((n : ℝ) + 1) := by
  have hc : Continuous (rampR δ n) := by unfold rampR; fun_prop
  have he : meanP (ramp δ n) = ∫ t in (0 : ℝ)..1, rampR δ n t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    show max 0 (min 1 (1 + ((n : ℝ) + 1) * (δ - ((Set.projIcc 0 1 zero_le_one t : unitInterval) : ℝ)))) = _
    rw [Set.projIcc_of_mem zero_le_one ht]; rfl
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnn : ∀ t, 0 ≤ rampR δ n t := fun t => le_max_left _ _
  have hle1 : ∀ t, rampR δ n t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have hI : ∀ a b, IntervalIntegrable (rampR δ n) MeasureTheory.volume a b := fun a b => hc.intervalIntegrable a b
  rw [he]
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 δ) (hI δ 1)]
    have e1 : ∫ t in (0 : ℝ)..δ, rampR δ n t = δ := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
      · simp
      · rw [Set.uIcc_of_le h0] at ht
        have : 1 ≤ 1 + ((n : ℝ) + 1) * (δ - t) := by nlinarith [ht.2]
        simp [rampR, min_eq_left this]
    have e2 : 0 ≤ ∫ t in δ..1, rampR δ n t := intervalIntegral.integral_nonneg h1 fun t _ => hnn t
    linarith
  · set c := min 1 (δ + 1 / ((n : ℝ) + 1)) with hcdef
    have hc0 : 0 ≤ c := le_min zero_le_one (by positivity)
    have hc1 : c ≤ 1 := min_le_left _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 c) (hI c 1)]
    have e1 : ∫ t in (0 : ℝ)..c, rampR δ n t ≤ c := by
      have := intervalIntegral.integral_mono_on hc0 (hI 0 c) (intervalIntegrable_const (c := (1 : ℝ)))
        fun t _ => hle1 t
      simpa using this
    have e2 : ∫ t in c..1, rampR δ n t ≤ 0 := by
      rcases eq_or_lt_of_le hc1 with h | h
      · rw [h]; simp
      · have hcv : c = δ + 1 / ((n : ℝ) + 1) := by
          rw [hcdef] at h ⊢; exact min_eq_right (by
            by_contra hh; push_neg at hh; rw [min_eq_left hh.le] at h; exact lt_irrefl _ h)
        have := intervalIntegral.integral_mono_on hc1 (hI c 1) (intervalIntegrable_const (c := (0 : ℝ)))
          fun t ht => by
            have hge : δ + 1 / ((n : ℝ) + 1) ≤ t := hcv ▸ ht.1
            have : 1 + ((n : ℝ) + 1) * (δ - t) ≤ 0 := by
              have h3 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
              nlinarith
            simp [rampR, max_eq_left (min_le_of_right_le this)]
        simpa using this
    have : c ≤ δ + 1 / ((n : ℝ) + 1) := min_le_right _ _
    linarith

theorem tendsto_meanP_ramp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Filter.Tendsto (fun n : ℕ => meanP (ramp δ n)) Filter.atTop (nhds δ) := by
  have hu : Filter.Tendsto (fun n : ℕ => δ + 1 / ((n : ℝ) + 1)) Filter.atTop (nhds δ) := by
    simpa using (tendsto_const_nhds (x := δ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (meanP_ramp h0 h1 n).1) fun n => (meanP_ramp h0 h1 n).2

/-- **The determination of a subcell** `[0, δ]`: the limit of the determinations of the continuous profiles that
decrease to its indicator. -/
noncomputable def subcellDet (Pm : C(unitInterval, ℝ) →L[ℝ] ℝ) (δ : ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun n : ℕ => Pm (ramp δ n)

theorem subcellDet_of_meanP {Pm : C(unitInterval, ℝ) →L[ℝ] ℝ} (hPm : ∀ f, Pm f = meanP f) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) : subcellDet Pm δ = δ := by
  unfold subcellDet; simp_rw [hPm]; exact (tendsto_meanP_ramp h0 h1).limUnder_eq

/-- **The history determination is the Lebesgue integral**, from the postulate. -/
theorem history_unique {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (H : HistoryReading 𝒲) (f : C(unitInterval, ℝ)) : H.P f = meanP f := by
  have hs : ∀ b, H.share b = 1 / 2 := by
    have h1 := one_factor (H.shares.single h𝒲) false true
    have h2 := H.glue 1
    have h3 : ∀ b, (1 : C(unitInterval, ℝ)).comp (halfMap b) = 1 := fun b => rfl
    rw [h3, h3, H.one, h1] at h2
    intro b; cases b <;> linarith
  -- the determination of a profile of small oscillation
  have key : ∀ (k : ℕ) (f : C(unitInterval, ℝ)) (η : ℝ), (∀ s t : unitInterval, |(s : ℝ) - t| ≤ (1 / 2) ^ k → |f s - f t| ≤ η) → |H.P f - meanP f| ≤ (‖H.P‖ + 1) * η := by
    intro k
    induction k with
    | zero =>
      intro f η h
      have h0 : ∀ s t, |f s - f t| ≤ η := fun s t => h s t (by
        have := s.2.1; have := s.2.2; have := t.2.1; have := t.2.2
        rw [pow_zero, abs_le]; constructor <;> linarith)
      have hη : 0 ≤ η := (abs_nonneg _).trans (h0 0 0)
      have h1 : H.P f - f 0 = H.P (f - f 0 • (1 : C(unitInterval, ℝ))) := by rw [map_sub, map_smul, H.one]; simp
      have h2 : ‖f - f 0 • (1 : C(unitInterval, ℝ))‖ ≤ η := (ContinuousMap.norm_le _ hη).2 fun t => by simpa using h0 t 0
      have h3 : |H.P f - f 0| ≤ ‖H.P‖ * η := by
        rw [h1]; exact (H.P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
      have h4 := meanP_near f h0
      calc |H.P f - meanP f| = |(H.P f - f 0) - (meanP f - f 0)| := by ring_nf
        _ ≤ |H.P f - f 0| + |meanP f - f 0| := abs_sub _ _
        _ ≤ (‖H.P‖ + 1) * η := by linarith
    | succ k ih =>
      intro f η h
      have h1 : ∀ b, |H.P (f.comp (halfMap b)) - meanP (f.comp (halfMap b))| ≤ (‖H.P‖ + 1) * η := fun b => ih _ _ fun s t hst => h _ _ (by
        show |((s : ℝ) + _) / 2 - ((t : ℝ) + _) / 2| ≤ _
        rw [show ((s : ℝ) + if b then 1 else 0) / 2 - ((t : ℝ) + if b then 1 else 0) / 2 = ((s : ℝ) - t) * (1 / 2) by ring, abs_mul, pow_succ, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        exact mul_le_mul_of_nonneg_right hst (by norm_num))
      have h2 : H.P f - meanP f = 1 / 2 * (H.P (f.comp (halfMap false)) - meanP (f.comp (halfMap false))) + 1 / 2 * (H.P (f.comp (halfMap true)) - meanP (f.comp (halfMap true))) := by
        rw [H.glue f, meanP_half f, hs, hs]; ring
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have a := h1 false; have b := h1 true
      linarith
  have hu := CompactSpace.uniformContinuous_of_continuous f.continuous
  have h0 : ∀ η > 0, |H.P f - meanP f| ≤ (‖H.P‖ + 1) * η := by
    intro η hη
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu η hη
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
    refine key k f η fun s t hst => ?_
    have := h (a := s) (b := t) (by rw [Subtype.dist_eq, Real.dist_eq]; exact hst.trans_lt hk)
    rw [Real.dist_eq] at this; exact this.le
  have hC : 0 < ‖H.P‖ + 1 := by positivity
  have : |H.P f - meanP f| ≤ 0 := le_of_forall_pos_le_add fun η hη => by
    have := h0 (η / (‖H.P‖ + 1)) (by positivity)
    rwa [mul_div_cancel₀ _ hC.ne', ← zero_add η] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))

/-- **The subdivision law** (Paper III, Supplementary Proposition «Subdivision law from homogeneous gluing»): the two
congruent halves carry the share `1/2` each, from the postulate, so `𝔓[f] = ½𝔓[f(t/2)] + ½𝔓[f((1+t)/2)]`. -/
theorem dyadic_law {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (H : HistoryReading 𝒲) (f : C(unitInterval, ℝ)) :
    H.P f = 1 / 2 * H.P (f.comp (halfMap false)) + 1 / 2 * H.P (f.comp (halfMap true)) := by
  have hs : ∀ b, H.share b = 1 / 2 := by
    have h1 := one_factor (H.shares.single h𝒲) false true
    have h2 := H.glue 1
    have h3 : ∀ b, (1 : C(unitInterval, ℝ)).comp (halfMap b) = 1 := fun b => rfl
    rw [h3, h3, H.one, h1] at h2
    intro b; cases b <;> linarith
  rw [H.glue f, hs, hs]

/-- **The determination of a subcell of the world is its depth**, from the postulate (`history_unique`). -/
theorem subcellDet_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (H : HistoryReading 𝒲) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    subcellDet H.P δ = δ :=
  subcellDet_of_meanP (history_unique h𝒲 H) h0 h1

/-! ### the survival of the retained amplitude -/

/-- **The survival character**: at fixed incoming amplitude a subcell of depth `δ`, whose one-pass element is `δ z`, retains the fraction `(1 + δ z)⁻¹`; the composition of `n` equal subcells of total
depth `t` tends to `e^{−zt}`. -/
theorem survival_limit (z t : ℝ) : Filter.Tendsto (fun n : ℕ => ((1 + t / n * z)⁻¹) ^ n) Filter.atTop (nhds (exp (-(z * t)))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (t * z)).inv₀ (Real.exp_ne_zero _)
  rw [← Real.exp_neg, mul_comm t z] at h
  refine h.congr fun n => ?_
  rw [inv_pow]; congr 3; ring

/-- the survival at depth `t`: the limit of the composed subcells under refinement -/
noncomputable def survives (z t : ℝ) : ℝ := Filter.limUnder Filter.atTop fun n : ℕ => ((1 + t / n * z)⁻¹) ^ n

theorem survives_eq (z t : ℝ) : survives z t = exp (-(z * t)) := (survival_limit z t).limUnder_eq

/-- the survival as a profile over the interval -/
noncomputable def survival (z : ℝ) : C(unitInterval, ℝ) := ⟨fun t => survives z t, by simp_rw [survives_eq]; fun_prop⟩

theorem survival_mean (z : ℝ) : z * meanP (survival z) = 1 - exp (-z) := by
  have h1 : meanP (survival z) = ∫ t in (0 : ℝ)..1, exp (-(z * t)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    show survives z (Set.projIcc 0 1 zero_le_one t : unitInterval) = _
    rw [survives_eq]
    rw [Set.projIcc_of_mem zero_le_one ht]
  have h2 : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => -exp (-(z * t))) (z * exp (-(z * t))) t := fun t _ => by
    have := (((hasDerivAt_id t).const_mul z).neg.exp).neg
    refine this.congr_deriv ?_
    simp; ring
  rw [h1, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt h2 (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring

/-! ### the loop -/

/-- **One phase direction of the loop** (Paper III, supplement, Proposition «Phase-loop coefficient and Jacobi
response»): a real phase direction with a positive quadratic Hamiltonian, in its normal form `½ ω (q² + p²)` (cited,
`CITED.md`), parametrized by the Haar parameter of its unit character, whose first return is at `2π`; the motion that
starts at the configuration `0`; and an interval `[0, x]` on which the second variation is positive (no conjugate
point in `(0, x]`). -/
structure QuarterTurn where
  ω : ℝ
  ω_pos : 0 < ω
  y : ℝ → ℝ
  v : ℝ → ℝ
  vel : ∀ t, HasDerivAt y (ω * v t) t
  acc : ∀ t, HasDerivAt v (-(ω * y t)) t
  start : y 0 = 0
  moves : v 0 ≠ 0
  period : y (2 * π) = y 0 ∧ v (2 * π) = v 0
  primitive : ∀ T, 0 < T → T < 2 * π → ¬ (y T = y 0 ∧ v T = v 0)
  x : ℝ
  x_pos : 0 < x
  noConj : ∀ t, 0 < t → t ≤ x → y t ≠ 0

/-- the marked points of the orbit in `(0, t]`: where the configuration or the momentum vanishes -/
def QuarterTurn.marks (q : QuarterTurn) (t : ℝ) : Set ℝ := {s | 0 < s ∧ s ≤ t ∧ (q.y s = 0 ∨ q.v s = 0)}

/-- the response of the interval `[0, t]`: the momentum injected at the source end over its value `y(t)/t` for the
free equation `y″ = 0` -/
noncomputable def QuarterTurn.responseAt (q : QuarterTurn) (t : ℝ) : ℝ := q.v 0 / (q.y t / t)

/-- the response of the interval of the loop -/
noncomputable def QuarterTurn.response (q : QuarterTurn) : ℝ := q.responseAt q.x

theorem QuarterTurn.solution (q : QuarterTurn) (t : ℝ) :
    q.y t = q.v 0 * sin (q.ω * t) ∧ q.v t = q.v 0 * cos (q.ω * t) := by
  have hE : ∀ t, HasDerivAt (fun t => (q.y t - q.v 0 * sin (q.ω * t)) ^ 2 + (q.v t - q.v 0 * cos (q.ω * t)) ^ 2) 0 t :=
    fun t => by
    have hs : HasDerivAt (fun t => sin (q.ω * t)) (cos (q.ω * t) * q.ω) t :=
      (hasDerivAt_sin _).comp t ((hasDerivAt_id t).const_mul q.ω |>.congr_deriv (by simp))
    have hc : HasDerivAt (fun t => cos (q.ω * t)) (-sin (q.ω * t) * q.ω) t :=
      (hasDerivAt_cos _).comp t ((hasDerivAt_id t).const_mul q.ω |>.congr_deriv (by simp))
    have h1 := ((q.vel t).sub (hs.const_mul (q.v 0))).pow 2
    have h2 := ((q.acc t).sub (hc.const_mul (q.v 0))).pow 2
    refine (h1.add h2).congr_deriv ?_
    simp; ring
  have h0 := fun t => (is_const_of_deriv_eq_zero (fun t => (hE t).differentiableAt) (fun t => (hE t).deriv) t 0)
  have h0' : (q.y t - q.v 0 * sin (q.ω * t)) ^ 2 + (q.v t - q.v 0 * cos (q.ω * t)) ^ 2 = 0 := by
    simpa [q.start] using h0 t
  have a := sq_nonneg (q.y t - q.v 0 * sin (q.ω * t))
  have b := sq_nonneg (q.v t - q.v 0 * cos (q.ω * t))
  constructor
  · nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm (by linarith) a)]
  · nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm (by linarith) b)]

/-- **The frequency in the Haar parameter is one**: the first return is at `2π`. -/
theorem QuarterTurn.omega_one (q : QuarterTurn) : q.ω = 1 := by
  have hπ := Real.pi_pos
  have hv := q.moves
  obtain ⟨-, hv2⟩ := q.period
  rw [(q.solution _).2, (q.solution 0).2, mul_zero, cos_zero, mul_one] at hv2
  have hc : cos (q.ω * (2 * π)) = 1 := by
    have := mul_left_cancel₀ hv (hv2.trans (mul_one _).symm); exact this
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hc
  have hω : q.ω = n := by
    have : (n : ℝ) * (2 * π) = q.ω * (2 * π) := hn
    exact (mul_right_cancel₀ (by positivity) this).symm
  have hn1 : (1 : ℝ) ≤ n := by
    have : (0 : ℝ) < n := hω ▸ q.ω_pos
    exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast this)
  by_contra hne
  have hn2 : (2 : ℝ) ≤ n := by
    have : (1 : ℤ) < n := by
      have : (1 : ℝ) < n := lt_of_le_of_ne hn1 (fun h => hne (hω.trans h.symm))
      exact_mod_cast this
    exact_mod_cast this
  refine q.primitive (2 * π / q.ω) (div_pos (by positivity) q.ω_pos) ?_ ⟨?_, ?_⟩
  · rw [div_lt_iff₀ q.ω_pos]; nlinarith
  · rw [(q.solution _).1, q.start, mul_div_cancel₀ _ q.ω_pos.ne', sin_two_pi, mul_zero]
  · rw [(q.solution _).2, mul_div_cancel₀ _ q.ω_pos.ne', cos_two_pi, mul_one]

theorem QuarterTurn.sol1 (q : QuarterTurn) (t : ℝ) : q.y t = q.v 0 * sin t ∧ q.v t = q.v 0 * cos t := by
  simpa [q.omega_one] using q.solution t

/-- on `(0, π)` the orbit is marked only at the quarter turn -/
theorem marked_iff {s : ℝ} (h0 : 0 < s) (h1 : s < π) : (sin s = 0 ∨ cos s = 0) ↔ s = π / 2 := by
  have hsin : 0 < sin s := sin_pos_of_pos_of_lt_pi h0 h1
  constructor
  · rintro (h | h)
    · exact absurd h hsin.ne'
    · rcases lt_trichotomy s (π / 2) with h' | h' | h'
      · exact absurd h (cos_pos_of_mem_Ioo ⟨by linarith, h'⟩).ne'
      · exact h'
      · exact absurd h (cos_neg_of_pi_div_two_lt_of_lt h' (by linarith)).ne
  · intro h; right; rw [h, cos_pi_div_two]

/-- **The phase loop of the world `𝒲`** (Paper III, supplement, phase-loop coefficient): the kernel of the loop on the two transverse directions of the phase, and the quarter turn of a direction. -/
structure PhaseLoop (𝒲 : World) (g : ℝ) where
  K : Matrix (Fin 2) (Fin 2) ℝ
  /-- the coefficient of the kernel in a physical direction, against the coefficient `g` of the line itself: one compact line carries one coefficient -/
  coefficient : (factorWorld 𝒲.B fun o : Option {v : Fin 2 → ℝ // v ⬝ᵥ v = 1} => o.elim g fun v => v.1 ⬝ᵥ K *ᵥ v.1).Part 𝒲
  quarter : QuarterTurn
  /-- **The interval is recorded only through the marked points of the orbit** (Paper III, supplement, proof of the
  phase-loop coefficient, (d); Paper I, Corollary 3.6): two intervals that contain the same marked points, and whose
  endpoints are both marked or both unmarked, are not distinguished by any record, and their responses are read as
  one. -/
  endpoint : (factorWorld 𝒲.B fun t : {t : ℝ // 0 < t ∧ quarter.marks t = quarter.marks quarter.x ∧
    (t ∈ quarter.marks t ↔ quarter.x ∈ quarter.marks quarter.x)} => quarter.responseAt t).Part 𝒲

theorem QuarterTurn.responseAt_eq (q : QuarterTurn) {t : ℝ} (ht : sin t ≠ 0) : q.responseAt t = t / sin t := by
  unfold QuarterTurn.responseAt
  rw [(q.sol1 t).1]
  have := q.moves
  field_simp

/-- **The interval of the loop is the quarter turn**, from the postulate: an endpoint inside `(0, π/2)` or `(π/2, π)`
would carry the same marked points as other endpoints with other responses, and the second variation is not positive
past `π`. -/
theorem quarter_x {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {g : ℝ} (L : PhaseLoop 𝒲 g) : L.quarter.x = π / 2 := by
  set q := L.quarter
  have hπ := Real.pi_pos
  have hv := q.moves
  have hxπ : q.x < π := by
    by_contra h
    exact q.noConj π hπ (not_lt.1 h) (by rw [(q.sol1 π).1, sin_pi, mul_zero])
  have hx0 := q.x_pos
  have hmarks : ∀ t, 0 < t → t < π → q.marks t = {s | 0 < s ∧ s ≤ t ∧ s = π / 2} := fun t ht0 htπ => by
    ext s
    simp only [QuarterTurn.marks, Set.mem_setOf_eq, (q.sol1 s).1, (q.sol1 s).2, mul_eq_zero, hv, false_or]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, (marked_iff h0 (by linarith)).1 h2⟩
    · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, (marked_iff h0 (by linarith)).2 h2⟩
  have hsame : ∀ t t', 0 < t → t < π → 0 < t' → t' < π → (t < π / 2 ↔ t' < π / 2) →
      q.marks t = q.marks t' := fun t t' h0 h1 h0' h1' hiff => by
    rw [hmarks t h0 h1, hmarks t' h0' h1']
    ext s; simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, b, c⟩; refine ⟨a, ?_, c⟩; subst c; by_contra hh; push_neg at hh
      exact absurd (hiff.2 hh) (not_lt.2 b)
    · rintro ⟨a, b, c⟩; refine ⟨a, ?_, c⟩; subst c; by_contra hh; push_neg at hh
      exact absurd (hiff.1 hh) (not_lt.2 b)
  have hone := fun (t t' : {t : ℝ // 0 < t ∧ q.marks t = q.marks q.x ∧ (t ∈ q.marks t ↔ q.x ∈ q.marks q.x)}) =>
    one_factor (L.endpoint.single h𝒲) t t'
  by_contra hne
  have hcx : cos q.x ≠ 0 := fun h => hne ((marked_iff hx0 hxπ).1 (Or.inr h))
  have hunm : ∀ t, 0 < t → t < π → t ≠ π / 2 → t ∉ q.marks t := fun t h0 h1 hne' hm => by
    obtain ⟨-, -, h⟩ := hm
    rw [(q.sol1 t).1, (q.sol1 t).2, mul_eq_zero, mul_eq_zero] at h
    simp only [hv, false_or] at h
    exact hne' ((marked_iff h0 h1).1 h)
  have hxu := hunm q.x hx0 hxπ hne
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs3 : 0 < Real.sqrt 3 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have a : 0 < π / 6 ∧ q.marks (π / 6) = q.marks q.x :=
      ⟨by positivity, hsame _ _ (by positivity) (by linarith) hx0 hxπ ⟨fun _ => hlt, fun _ => by linarith⟩⟩
    have b : 0 < π / 4 ∧ q.marks (π / 4) = q.marks q.x :=
      ⟨by positivity, hsame _ _ (by positivity) (by linarith) hx0 hxπ ⟨fun _ => hlt, fun _ => by linarith⟩⟩
    have a' := hunm (π / 6) (by positivity) (by linarith) (by intro h; linarith)
    have b' := hunm (π / 4) (by positivity) (by linarith) (by intro h; linarith)
    have e := hone ⟨_, a.1, a.2, iff_of_false a' hxu⟩ ⟨_, b.1, b.2, iff_of_false b' hxu⟩
    simp only at e
    rw [q.responseAt_eq (by rw [sin_pi_div_six]; norm_num), q.responseAt_eq (by rw [sin_pi_div_four]; positivity),
      sin_pi_div_six, sin_pi_div_four] at e
    field_simp at e
    nlinarith
  · have a : 0 < 2 * π / 3 ∧ q.marks (2 * π / 3) = q.marks q.x :=
      ⟨by positivity, hsame _ _ (by positivity) (by linarith) hx0 hxπ
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    have b : 0 < 3 * π / 4 ∧ q.marks (3 * π / 4) = q.marks q.x :=
      ⟨by positivity, hsame _ _ (by positivity) (by linarith) hx0 hxπ
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
    have a' := hunm (2 * π / 3) (by positivity) (by linarith) (by intro h; linarith)
    have b' := hunm (3 * π / 4) (by positivity) (by linarith) (by intro h; linarith)
    have e := hone ⟨_, a.1, a.2, iff_of_false a' hxu⟩ ⟨_, b.1, b.2, iff_of_false b' hxu⟩
    have s1 : sin (2 * π / 3) = Real.sqrt 3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
    have s2 : sin (3 * π / 4) = Real.sqrt 2 / 2 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
    simp only at e
    rw [q.responseAt_eq (by rw [s1]; positivity), q.responseAt_eq (by rw [s2]; positivity), s1, s2] at e
    field_simp at e
    nlinarith [mul_pos hs2 hs3]

/-- **The response of the quarter turn is `π/2`**, from the postulate: the interval is the quarter turn
(`quarter_x`), and its Jacobi factor `x/sin x` at `π/2` is `π/2` (Paper III, Theorem 8.7,
`QEG.PaperIII.quarter_orbit_jacobi`). -/
theorem quarter_response {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {g : ℝ} (L : PhaseLoop 𝒲 g) :
    L.quarter.response = π / 2 := by
  unfold QuarterTurn.response
  rw [quarter_x h𝒲 L, L.quarter.responseAt_eq (by rw [sin_pi_div_two]; norm_num)]
  exact QEG.PaperIII.quarter_orbit_jacobi.1

/-- **The trace of the loop**, from the postulate: with the coefficient `g` of the line and the response of the quarter turn in each direction it is `π g`. -/
theorem loop_trace {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {g : ℝ} (L : PhaseLoop 𝒲 g) :
    trace (L.K * (L.quarter.response • (1 : Matrix (Fin 2) (Fin 2) ℝ))) = π * g := by
  have h : ∀ i : Fin 2, L.K i i = g := fun i => by
    have h1 : (Pi.single i 1 : Fin 2 → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
    have := one_factor (L.coefficient.single h𝒲) (some ⟨Pi.single i 1, h1⟩) none
    have e : (Pi.single i 1 : Fin 2 → ℝ) ⬝ᵥ L.K *ᵥ Pi.single i 1 = L.K i i := by rw [single_one_dotProduct, mulVec_single_one]; rfl
    exact e.symm.trans this
  rw [Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_fin_two, h, h, quarter_response h𝒲 L, smul_eq_mul]
  ring

/-- **The load of the loop over one history interval** is `4π²(1 − e^{−z})` when the coefficient of the line is `4πz` (`PhaseCarrier.bare_stiffness`): the determination of the surviving amplitude times the
trace of the loop. -/
theorem history_load {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (H : HistoryReading 𝒲) {z g : ℝ} (hg : g = 4 * π * z) (L : PhaseLoop 𝒲 g) :
    H.P (trace (L.K * (L.quarter.response • (1 : Matrix (Fin 2) (Fin 2) ℝ))) • survival z) = 4 * π ^ 2 * (1 - exp (-z)) := by
  rw [map_smul, history_unique h𝒲, loop_trace h𝒲, hg, smul_eq_mul, ← survival_mean]; ring

end QEG.Unification.Chain
