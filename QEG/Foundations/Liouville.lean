module

public import QEG.Green3

/-!
# Uniqueness of the static solution vanishing at infinity

A `C²` function on `ℝ³` with vanishing Laplacian (`lap`, the sum of second derivatives along
the coordinate vectors) that tends to zero at infinity is identically zero. The proof is the
maximum principle: `u + ε‖x‖²` would have an interior maximum, where its Laplacian `6ε > 0`
would have to be nonpositive.
-/

@[expose] public section

open Filter Topology Set InnerProductSpace
open QEG.Green

namespace QEG.Foundations

/-- Second-derivative test: at a local maximum the second derivative is nonpositive. -/
theorem second_deriv_nonpos_of_localMax (g g' g'' : ℝ → ℝ)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : ∀ t, HasDerivAt g' (g'' t) t)
    (hc : Continuous g'') (hmax : IsLocalMax g 0) : g'' 0 ≤ 0 := by
  by_contra hpos'
  have hpos := not_le.mp hpos'
  have hd0 : g' 0 = 0 := by
    have := hmax.deriv_eq_zero; rwa [(hg 0).deriv] at this
  obtain ⟨δ, hδ, hδpos⟩ : ∃ δ > 0, ∀ t, |t| < δ → 0 < g'' t := by
    have := hc.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨δ, hδ, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  obtain ⟨ε, hε, hle⟩ : ∃ ε > 0, ∀ t, |t| < ε → g t ≤ g 0 := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 hmax
    exact ⟨ε, hε, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
  set t := min δ ε / 2 with ht
  have htpos : 0 < t := by positivity
  have htδ : t < δ := by have := min_le_left δ ε; linarith
  have htε : t < ε := by have := min_le_right δ ε; linarith
  -- `g'` is strictly increasing on `[0, t]`, so positive on `(0, t]`.
  have hmono' : StrictMonoOn g' (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · exact fun s _ => (hg' s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg' s).deriv]
      exact hδpos s (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hgpos : ∀ s ∈ Ioo 0 t, 0 < g' s := by
    intro s hs
    have := hmono' ⟨le_rfl, htpos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
    linarith
  have hmono : StrictMonoOn g (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
    · exact fun s _ => (hg s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s).deriv]
      exact hgpos s hs
  have h1 := hmono ⟨le_rfl, htpos.le⟩ ⟨htpos.le, le_rfl⟩ htpos
  have h2 := hle t (by rw [abs_of_pos htpos]; exact htε)
  linarith

/-- Derivative along a line. -/
theorem hasDerivAt_line {f : E3 → ℝ} (hf : Differentiable ℝ f) (x e : E3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) (fderiv ℝ f (x + t • e) e) t := by
  have hl : HasDerivAt (fun s : ℝ => x + s • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  exact (hf (x + t • e)).hasFDerivAt.comp_hasDerivAt t hl

/-- At a local maximum of `u + ε‖·‖²`, each second directional derivative of `u` is at most
`-2ε‖e‖²`. -/
theorem dir_second_le {u : E3 → ℝ} (hu : ContDiff ℝ 2 u) (x : E3) (ε : ℝ)
    (hmax : IsLocalMax (fun y => u y + ε * ‖y‖ ^ 2) x) (e : E3) :
    fderiv ℝ (fun y => fderiv ℝ u y e) x e + 2 * ε * ‖e‖ ^ 2 ≤ 0 := by
  have hu1 : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hu2 : Differentiable ℝ (fun y => fderiv ℝ u y e) :=
    (lap_term_contDiff hu e).differentiable (by norm_num)
  set g : ℝ → ℝ := fun t => u (x + t • e) + ε * ‖x + t • e‖ ^ 2 with hg
  set g' : ℝ → ℝ := fun t => fderiv ℝ u (x + t • e) e + ε * (2 * ⟪x, e⟫_ℝ + 2 * t * ‖e‖ ^ 2)
  set g'' : ℝ → ℝ := fun t => fderiv ℝ (fun y => fderiv ℝ u y e) (x + t • e) e +
    ε * (2 * ‖e‖ ^ 2)
  have hq : ∀ t, HasDerivAt (fun s : ℝ => ε * ‖x + s • e‖ ^ 2)
      (ε * (2 * ⟪x, e⟫_ℝ + 2 * t * ‖e‖ ^ 2)) t := by
    intro t
    have := (hasDerivAt_quad' (‖x‖ ^ 2) ⟪x, e⟫_ℝ (‖e‖ ^ 2) t).const_mul ε
    convert this using 2
    rw [line_sq]
  have hgd : ∀ t, HasDerivAt g (g' t) t := fun t => (hasDerivAt_line hu1 x e t).add (hq t)
  have hgd' : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => ε * (2 * ⟪x, e⟫_ℝ + 2 * s * ‖e‖ ^ 2))
        (ε * (2 * ‖e‖ ^ 2)) t := by
      have := (((hasDerivAt_id t).const_mul (2 * ‖e‖ ^ 2)).const_add (2 * ⟪x, e⟫_ℝ)).const_mul ε
      convert this using 2
      · simp only [id]; ring
      · ring
    exact (hasDerivAt_line hu2 x e t).add h2
  have hcont : Continuous g'' := by
    have hl : Continuous (fun t : ℝ => x + t • e) := by fun_prop
    exact ((continuous_fderiv_apply (lap_term_contDiff hu e) e).comp hl).add continuous_const
  have hloc : IsLocalMax g 0 := by
    have hm : IsLocalMax (fun y => u y + ε * ‖y‖ ^ 2) ((fun t : ℝ => x + t • e) 0) := by
      simp only [zero_smul, add_zero]; exact hmax
    have hc : ContinuousAt (fun t : ℝ => x + t • e) 0 := by fun_prop
    exact IsLocalMax.comp_continuous (g := fun t : ℝ => x + t • e) (b := 0) hm hc
  have := second_deriv_nonpos_of_localMax g g' g'' hgd hgd' hcont hloc
  simp only [g'', zero_smul, add_zero] at this
  linarith

/-- Maximum principle: a harmonic function tending to zero at infinity is nonpositive. -/
theorem nonpos_of_harmonic_decay {u : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hlap : ∀ x, lap u x = 0)
    (hdec : Tendsto u (cocompact E3) (𝓝 0)) (x₀ : E3) : u x₀ ≤ 0 := by
  by_contra h0
  have hδ : 0 < u x₀ := not_le.mp h0
  set δ := u x₀
  have hev : ∀ᶠ x in cocompact E3, u x < δ / 2 := hdec.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨K, hK, hKsub⟩ := mem_cocompact.1 hev
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E3)).1 hK.isBounded
  have hout : ∀ x : E3, R < ‖x‖ → u x < δ / 2 := by
    intro x hx
    apply hKsub
    intro hxK
    have := hR hxK
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  set R' := max R ‖x₀‖ + 1 with hR'
  have hR'pos : 0 < R' := by have := le_max_right R ‖x₀‖; positivity
  set ε := δ / (4 * R' ^ 2) with hε
  have hεpos : 0 < ε := by positivity
  set v : E3 → ℝ := fun y => u y + ε * ‖y‖ ^ 2 with hv
  have hvc : Continuous v := hu.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  have hx₀ : x₀ ∈ Metric.closedBall (0 : E3) R' := by
    rw [Metric.mem_closedBall, dist_zero_right]; have := le_max_right R ‖x₀‖; linarith
  obtain ⟨xs, hxs, hmax⟩ := (isCompact_closedBall (0 : E3) R').exists_isMaxOn ⟨x₀, hx₀⟩
    hvc.continuousOn
  have hvx₀ : δ ≤ v x₀ := by
    have : 0 ≤ ε * ‖x₀‖ ^ 2 := by positivity
    simp only [v]; linarith
  have hvxs : δ ≤ v xs := le_trans hvx₀ (hmax hx₀)
  have hin : ‖xs‖ < R' := by
    by_contra hge
    have hge : R' ≤ ‖xs‖ := not_lt.mp hge
    have hxsn : ‖xs‖ ≤ R' := by
      have := hxs; rw [Metric.mem_closedBall, dist_zero_right] at this; exact this
    have hR'R : R < ‖xs‖ := by have := le_max_left R ‖x₀‖; linarith
    have hu' := hout xs hR'R
    have heq : ‖xs‖ = R' := le_antisymm hxsn hge
    have : ε * ‖xs‖ ^ 2 = δ / 4 := by
      rw [heq, hε]; field_simp
    simp only [v] at hvxs
    linarith
  have hloc : IsLocalMax v xs := by
    apply hmax.isLocalMax
    apply Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds
      (show xs ∈ Metric.ball (0 : E3) R' by rw [Metric.mem_ball, dist_zero_right]; exact hin))
    exact Metric.ball_subset_closedBall
  have hsum : ∑ i : Fin 3, (fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single i 1)) xs
      (EuclideanSpace.single i 1) + 2 * ε * ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => dir_second_le hu xs ε hloc _
  rw [Finset.sum_add_distrib] at hsum
  have hl := hlap xs
  unfold lap at hl
  rw [hl] at hsum
  have hn : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    fun i => (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i
  simp only [hn] at hsum
  simp at hsum
  linarith

/-- The Laplacian is additive on `C²` functions. -/
theorem lap_sub {u w : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w) (x : E3) :
    lap (fun z => u z - w z) x = lap u x - lap w x := by
  unfold lap
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set e := EuclideanSpace.single i (1 : ℝ)
  have hu1 := hu.differentiable (by norm_num)
  have hw1 := hw.differentiable (by norm_num)
  have h1 : (fun y => fderiv ℝ (fun z => u z - w z) y e) =
      fun y => fderiv ℝ u y e - fderiv ℝ w y e := by
    funext y; rw [fderiv_fun_sub (hu1 y) (hw1 y)]; rfl
  rw [h1, fderiv_fun_sub ((lap_term_contDiff hu e).differentiable (by norm_num) x)
    ((lap_term_contDiff hw e).differentiable (by norm_num) x)]
  rfl

theorem lap_const (c : ℝ) (x : E3) : lap (fun _ => c) x = 0 := by
  simp [lap]

/-- **Liouville / Weyl.** A `C²` function on `ℝ³` with vanishing Laplacian that tends to zero at
infinity vanishes identically: the static solution vanishing at infinity is unique. -/
theorem harmonic_decay_eq_zero {u : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hlap : ∀ x, lap u x = 0)
    (hdec : Tendsto u (cocompact E3) (𝓝 0)) (x : E3) : u x = 0 := by
  have h1 := nonpos_of_harmonic_decay hu hlap hdec x
  have hneg : ∀ y, lap (fun z => (fun _ => (0 : ℝ)) z - u z) y = 0 := by
    intro y; rw [lap_sub contDiff_const hu, lap_const, hlap]; ring
  have h2 := nonpos_of_harmonic_decay (contDiff_const.sub hu) hneg
    (by simpa using hdec.const_sub (0 : ℝ)) x
  simp at h2
  linarith

/-- Uniqueness: two `C²` solutions of the same Poisson equation `Δu = f` that both tend to zero
at infinity coincide. -/
theorem static_unique {u w f : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 2 w)
    (hlu : ∀ x, lap u x = f x) (hlw : ∀ x, lap w x = f x)
    (hdu : Tendsto u (cocompact E3) (𝓝 0)) (hdw : Tendsto w (cocompact E3) (𝓝 0)) :
    u = w := by
  have hsub : ∀ x, lap (fun z => u z - w z) x = 0 := by
    intro x; rw [lap_sub hu hw, hlu, hlw, sub_self]
  funext x
  have := harmonic_decay_eq_zero (hu.sub hw) hsub (by simpa using hdu.sub hdw) x
  linarith

end QEG.Foundations
