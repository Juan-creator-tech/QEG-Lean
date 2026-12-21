module

public import Mathlib

/-!
# Paper I, Theorem «Sequential neutrality and the lifted action»: the single-valued global action

`history_action_exists` gives the action on star-shaped charts. On a whole connected open
configuration component `U` the paper glues the local primitives on the universal cover and shows
that the deck increments are the periods of the response, which vanish on the unmarked regime
(closed returns have zero circulation). Here the same conclusion is reached directly:

* `goodPath_all`: every point of `U` is reached from `x₀` by a curve-integrable path in `U`
  (segments in balls; `U` connected).
* `global_action`: if the continuous response one-form `ℰ` has zero integral around every closed
  curve-integrable path in `U` (vanishing periods), then `𝒮(x) := ∫_{x₀}^{x} ℰ` along any such path
  is well defined and `D𝒮 = ℰ` on `U`: the action is single valued on the component.
* `global_action_unique`: it is unique up to an additive constant.
-/

@[expose] public section

namespace QEG.PaperI

open Set Metric Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve-integrable path in `U`. -/
def GoodPath (ω : E → E →L[ℝ] ℝ) (U : Set E) (x y : E) : Prop :=
  ∃ γ : Path x y, (∀ t, γ t ∈ U) ∧ CurveIntegrable ω γ

theorem segment_good (ω : E → E →L[ℝ] ℝ) (U : Set E) (hω : ContinuousOn ω U) {y z : E} {r : ℝ}
    (hball : ball y r ⊆ U) (hz : z ∈ ball y r) (hy : y ∈ ball y r) :
    ∃ γ : Path y z, (∀ t, γ t ∈ U) ∧ CurveIntegrable ω γ := by
  have hseg : ∀ t ∈ unitInterval, AffineMap.lineMap y z t ∈ ball y r := fun t ht =>
    (convex_ball y r).lineMap_mem hy hz ⟨ht.1, ht.2⟩
  refine ⟨Path.segment y z, fun t => hball ?_, ?_⟩
  · have := hseg t t.2
    simpa [Path.segment_apply] using this
  · rw [curveIntegrable_segment]
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.clm_apply ?_ continuousOn_const
    refine hω.comp (AffineMap.lineMap_continuous.continuousOn) fun t ht => hball (hseg t ht)

/-- **Every point of a connected open set is reached by a curve-integrable path.** -/
theorem goodPath_all (ω : E → E →L[ℝ] ℝ) (U : Set E) (hU : IsOpen U) (hc : IsConnected U)
    (hω : ContinuousOn ω U) {x₀ : E} (hx₀ : x₀ ∈ U) : ∀ y ∈ U, GoodPath ω U x₀ y := by
  set u := {y | ∃ r > 0, ball y r ⊆ U ∧ ∀ z ∈ ball y r, GoodPath ω U x₀ z}
  set v := {y | ∃ r > 0, ball y r ⊆ U ∧ ∀ z ∈ ball y r, ¬GoodPath ω U x₀ z}
  have huo : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro y ⟨r, hr, hb, hg⟩
    obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ε = r / 2 := ⟨r / 2, by positivity, rfl⟩
    refine ⟨ε, hε, fun w hw => ⟨ε, hε, fun z hz => hb ?_, fun z hz => hg z ?_⟩⟩ <;>
    · simp only [mem_ball] at hw hz ⊢
      linarith [dist_triangle z w y]
  have hvo : IsOpen v := by
    rw [Metric.isOpen_iff]
    rintro y ⟨r, hr, hb, hg⟩
    refine ⟨r / 2, by positivity, fun w hw => ⟨r / 2, by positivity, fun z hz => hb ?_,
      fun z hz => hg z ?_⟩⟩ <;>
    · simp only [mem_ball] at hw hz ⊢
      linarith [dist_triangle z w y]
  -- every point of `U` lies in `u` or in `v`
  have hcover : U ⊆ u ∪ v := by
    intro y hy
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU y hy
    have hyb : y ∈ ball y r := mem_ball_self hr
    by_cases hgy : GoodPath ω U x₀ y
    · left
      refine ⟨r, hr, hb, fun z hz => ?_⟩
      obtain ⟨γ, hγU, hγi⟩ := hgy
      obtain ⟨σ, hσU, hσi⟩ := segment_good ω U hω hb hz hyb
      refine ⟨γ.trans σ, fun t => ?_, hγi.trans hσi⟩
      rw [Path.trans_apply]; split_ifs
      · exact hγU _
      · exact hσU _
    · right
      refine ⟨r, hr, hb, fun z hz hgz => hgy ?_⟩
      obtain ⟨γ, hγU, hγi⟩ := hgz
      obtain ⟨σ, hσU, hσi⟩ := segment_good ω U hω hb hz hyb
      refine ⟨γ.trans σ.symm, fun t => ?_, hγi.trans hσi.symm⟩
      rw [Path.trans_apply]; split_ifs
      · exact hγU _
      · exact hσU _
  have hx₀u : x₀ ∈ u := by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    rcases hcover hx₀ with h | h
    · exact h
    · exfalso
      obtain ⟨r', hr', -, hng⟩ := h
      exact hng x₀ (mem_ball_self hr') ⟨Path.refl x₀, fun _ => hx₀, CurveIntegrable.refl ω x₀⟩
  intro y hy
  by_contra hng
  have hyv : y ∈ v := by
    rcases hcover hy with h | h
    · obtain ⟨r, hr, -, hg⟩ := h; exact absurd (hg y (mem_ball_self hr)) hng
    · exact h
  obtain ⟨w, hwU, hwu, hwv⟩ := hc.isPreconnected u v huo hvo hcover ⟨x₀, hx₀, hx₀u⟩ ⟨y, hy, hyv⟩
  obtain ⟨r, hr, -, hg⟩ := hwu
  obtain ⟨r', hr', -, hng'⟩ := hwv
  exact hng' w (mem_ball_self hr') (hg w (mem_ball_self hr))

theorem trans_mem {U : Set E} {x y z : E} {γ₁ : Path x y} {γ₂ : Path y z} (h₁ : ∀ t, γ₁ t ∈ U)
    (h₂ : ∀ t, γ₂ t ∈ U) : ∀ t, (γ₁.trans γ₂) t ∈ U := fun t => by
  rw [Path.trans_apply]; split_ifs
  · exact h₁ _
  · exact h₂ _

theorem segment_mem {U : Set E} {y z : E} {r : ℝ} (hball : ball y r ⊆ U) (hz : z ∈ ball y r)
    (hy : y ∈ ball y r) : ∀ t, Path.segment y z t ∈ U := fun t => by
  have := (convex_ball y r).lineMap_mem hy hz ⟨t.2.1, t.2.2⟩
  exact hball (by simpa [Path.segment_apply] using this)

theorem segment_integrable (ω : E → E →L[ℝ] ℝ) {U : Set E} (hω : ContinuousOn ω U) {y z : E}
    {r : ℝ} (hball : ball y r ⊆ U) (hz : z ∈ ball y r) (hy : y ∈ ball y r) :
    CurveIntegrable ω (Path.segment y z) := by
  rw [curveIntegrable_segment]
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  refine ContinuousOn.clm_apply ?_ continuousOn_const
  exact hω.comp AffineMap.lineMap_continuous.continuousOn fun t ht =>
    hball ((convex_ball y r).lineMap_mem hy hz ⟨ht.1, ht.2⟩)

/-- Vanishing periods: every closed curve-integrable path in `U` has zero integral. -/
def ZeroPeriods (ω : E → E →L[ℝ] ℝ) (U : Set E) : Prop :=
  ∀ x (γ : Path x x), (∀ t, γ t ∈ U) → CurveIntegrable ω γ → ∫ᶜ z in γ, ω z = 0

/-- **Path independence** from vanishing periods. -/
theorem path_indep (ω : E → E →L[ℝ] ℝ) (U : Set E) (hper : ZeroPeriods ω U) {x y : E}
    (γ₁ γ₂ : Path x y) (h₁U : ∀ t, γ₁ t ∈ U) (h₂U : ∀ t, γ₂ t ∈ U) (h₁ : CurveIntegrable ω γ₁)
    (h₂ : CurveIntegrable ω γ₂) : ∫ᶜ z in γ₁, ω z = ∫ᶜ z in γ₂, ω z := by
  have hloop := hper x (γ₁.trans γ₂.symm)
    (trans_mem h₁U fun t => by simp only [Path.symm_apply]; exact h₂U _) (h₁.trans h₂.symm)
  rw [curveIntegral_trans h₁ h₂.symm, curveIntegral_symm] at hloop
  linarith

/-- The action: the integral of `ω` along a chosen curve-integrable path from `x₀`. -/
noncomputable def globalAction (ω : E → E →L[ℝ] ℝ) (U : Set E) (x₀ : E) (x : E) : ℝ := by
  classical
  exact if h : GoodPath ω U x₀ x then ∫ᶜ z in h.choose, ω z else 0

theorem globalAction_eq (ω : E → E →L[ℝ] ℝ) (U : Set E) (hper : ZeroPeriods ω U) {x₀ x : E}
    (γ : Path x₀ x) (hγU : ∀ t, γ t ∈ U) (hγ : CurveIntegrable ω γ) :
    globalAction ω U x₀ x = ∫ᶜ z in γ, ω z := by
  have h : GoodPath ω U x₀ x := ⟨γ, hγU, hγ⟩
  simp only [globalAction, dif_pos h]
  exact path_indep ω U hper _ _ h.choose_spec.1 hγU h.choose_spec.2 hγ

/-- **The single-valued global action**: `D𝒮 = ℰ` on the whole component. -/
theorem global_action [CompleteSpace E] (ω : E → E →L[ℝ] ℝ) (U : Set E) (hU : IsOpen U)
    (hc : IsConnected U) (hω : ContinuousOn ω U) (hper : ZeroPeriods ω U) {x₀ : E}
    (hx₀ : x₀ ∈ U) : ∀ y ∈ U, HasFDerivAt (globalAction ω U x₀) (ω y) y := by
  intro y hy
  obtain ⟨γ, hγU, hγi⟩ := goodPath_all ω U hU hc hω hx₀ y hy
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU y hy
  have hyb : y ∈ ball y r := mem_ball_self hr
  have hloc : ∀ h, ‖h‖ < r → globalAction ω U x₀ (y + h) - globalAction ω U x₀ y - ω y h =
      ∫ᶜ z in Path.segment y (y + h), (ω z - ω y) := by
    intro h hh
    have hz : y + h ∈ ball y r := by simpa [mem_ball, dist_eq_norm] using hh
    have hseg := segment_integrable ω hω hb hz hyb
    rw [globalAction_eq ω U hper (γ.trans (Path.segment y (y + h)))
        (trans_mem hγU (segment_mem hb hz hyb)) (hγi.trans hseg),
      curveIntegral_trans hγi hseg, globalAction_eq ω U hper γ hγU hγi,
      curveIntegral_fun_sub hseg (by
        rw [curveIntegrable_segment]; exact intervalIntegrable_const),
      curveIntegral_segment_const]
    simp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  -- continuity of `ω` at `y`
  have hωc : ContinuousAt ω y := hω.continuousAt (hU.mem_nhds hy)
  obtain ⟨δ, hδ, hδω⟩ := Metric.continuousAt_iff.mp hωc ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hδ hr)] with h hh
  have hh' : ‖h‖ < min δ r := by simpa using hh
  rw [hloc h (lt_of_lt_of_le hh' (min_le_right _ _))]
  have := norm_curveIntegral_segment_le (ω := fun z => ω z - ω y) (a := y) (b := y + h) (C := ε)
    (fun z hz => by
      have hzd : dist z y < δ := by
        have h1 : dist z y ≤ ‖h‖ := by
          rw [segment_eq_image_lineMap] at hz
          obtain ⟨t, ht, rfl⟩ := hz
          rw [dist_eq_norm, AffineMap.lineMap_apply]
          simp only [vadd_eq_add, vsub_eq_sub, add_sub_cancel_left, add_sub_cancel_right]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le hh' (min_le_left _ _))
      rw [← dist_eq_norm]; exact (hδω hzd).le)
  simpa using this

/-- **Uniqueness up to an additive constant.** -/
theorem global_action_unique (U : Set E) (hU : IsOpen U) (hc : IsConnected U) (S₁ S₂ : E → ℝ)
    (ω : E → E →L[ℝ] ℝ) (h₁ : ∀ y ∈ U, HasFDerivAt S₁ (ω y) y)
    (h₂ : ∀ y ∈ U, HasFDerivAt S₂ (ω y) y) : ∃ c : ℝ, ∀ y ∈ U, S₁ y = S₂ y + c := by
  obtain ⟨x₀, hx₀⟩ := hc.nonempty
  have hd : ∀ y ∈ U, HasFDerivAt (fun x => S₁ x - S₂ x) 0 y := fun y hy => by
    have := (h₁ y hy).fun_sub (h₂ y hy)
    rwa [sub_self] at this
  refine ⟨S₁ x₀ - S₂ x₀, fun y hy => ?_⟩
  have := hU.is_const_of_fderiv_eq_zero hc.isPreconnected
    (f := fun x => S₁ x - S₂ x) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).fderiv) hy hx₀
  linarith

end QEG.PaperI
