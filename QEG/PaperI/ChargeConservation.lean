module

public import Mathlib

/-!
# Paper I, Proposition «Covariant symplectic structure»: independence of the Cauchy slice

* `charge_conserved`: a conserved current `∂_t j⁰ + Σ_i ∂_i j^i = 0` whose components are supported
  in a fixed compact set of space has a constant charge `Q(t) = ∫ j⁰(t, x) dx`. Applied to the
  symplectic current `ω^μ` (conserved on solutions, `Symplectic.symplectic_current_closed`), the
  symplectic form `∫_Σ ω⁰` does not depend on the slice `Σ_t`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The charge of a conserved, spatially compactly supported current is constant.** The support is in a compact set `K τ` on every bounded time
interval `|t| ≤ τ`; one compact set for all times would exclude radiation. -/
theorem charge_conserved (K : ℝ → Set E) (hK : ∀ τ, IsCompact (K τ)) (J0 : ℝ → E → ℝ)
    (hJ0c : Continuous fun p : ℝ × E => J0 p.1 p.2) (hJ0K : ∀ τ t x, |t| ≤ τ → x ∉ K τ → J0 t x = 0)
    {ι : Type*} [Fintype ι] (v : ι → E) (Ji : ι → ℝ → E → ℝ)
    (hJi : ∀ i t, ContDiff ℝ 1 (Ji i t)) (hJiK : ∀ i τ t x, |t| ≤ τ → x ∉ K τ → Ji i t x = 0)
    (hJic : ∀ i, Continuous fun p : ℝ × E => fderiv ℝ (Ji i p.1) p.2 (v i))
    (hdiv : ∀ t x, HasDerivAt (fun s => J0 s x) (-(∑ i, fderiv ℝ (Ji i t) x (v i))) t) :
    ∀ t, ∫ x, J0 t x = ∫ x, J0 0 x := by
  set F' : ℝ → E → ℝ := fun t x => -(∑ i, fderiv ℝ (Ji i t) x (v i))
  have hF'c : Continuous fun p : ℝ × E => F' p.1 p.2 :=
    (continuous_finsetSum _ fun i _ => hJic i).neg
  -- the integral of each spatial divergence term vanishes
  have hzero : ∀ t, ∫ x, F' t x = 0 := by
    intro t
    have hterm : ∀ i, ∫ x, fderiv ℝ (Ji i t) x (v i) = 0 := by
      intro i
      have hcs : HasCompactSupport (Ji i t) :=
        HasCompactSupport.intro (hK |t|) fun x hx => hJiK i |t| t x le_rfl hx
      have hcd : Continuous fun x => fderiv ℝ (Ji i t) x (v i) :=
        ((hJi i t).continuous_fderiv (by norm_num)).clm_apply continuous_const
      have h1 : Integrable fun x => fderiv ℝ (fun _ : E => (1 : ℝ)) x (v i) * Ji i t x := by
        simp
      have h2 : Integrable fun x => (1 : ℝ) * fderiv ℝ (Ji i t) x (v i) := by
        simpa using hcd.integrable_of_hasCompactSupport (hcs.fderiv_apply (𝕜 := ℝ) (v i))
      have h3 : Integrable fun x => (1 : ℝ) * Ji i t x := by
        simpa using (hJi i t).continuous.integrable_of_hasCompactSupport hcs
      have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
        (fun x _ => differentiableAt_const _) (fun x _ => (hJi i t).differentiable (by norm_num) x)
      simpa using this
    have hint : ∀ i, Integrable fun x => fderiv ℝ (Ji i t) x (v i) := fun i =>
      (((hJi i t).continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport
        ((HasCompactSupport.intro (hK |t|) fun x hx => hJiK i |t| t x le_rfl hx).fderiv_apply (𝕜 := ℝ) (v i))
    simp only [F', integral_neg, integral_finsetSum _ fun i _ => hint i, hterm, Finset.sum_const_zero,
      neg_zero]
  -- differentiation under the integral sign
  have hder : ∀ t, HasDerivAt (fun s => ∫ x, J0 s x) 0 t := by
    intro t
    have hS : IsCompact (Metric.closedBall t 1 ×ˢ K (|t| + 1)) := (isCompact_closedBall t 1).prod (hK (|t| + 1))
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hF'c.continuousOn
    set bound : E → ℝ := (K (|t| + 1)).indicator fun _ => C
    have hKm : MeasurableSet (K (|t| + 1)) := (hK _).isClosed.measurableSet
    have hbi : Integrable bound := by
      refine (integrable_indicator_iff hKm).mpr ?_
      exact integrableOn_const ((hK _).measure_lt_top.ne)
    have hJ0t : ∀ s, Continuous (J0 s) := fun s => hJ0c.comp (Continuous.prodMk_right s)
    have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := J0) (F' := F')
      (x₀ := t) (bound := bound) (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s => (hJ0t s).aestronglyMeasurable)
      ((hJ0t t).integrable_of_hasCompactSupport (HasCompactSupport.intro (hK |t|) fun x hx => hJ0K |t| t x le_rfl hx))
      (hF'c.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (Eventually.of_forall fun x s hs => by
        by_cases hx : x ∈ K (|t| + 1)
        · simp only [bound, indicator_of_mem hx]
          exact hC (s, x) ⟨Metric.ball_subset_closedBall hs, hx⟩
        · have h0 : F' s x = 0 := by
            have hd := hdiv s x
            have hc : HasDerivAt (fun s => J0 s x) 0 s := by
              have hev : (fun s => J0 s x) =ᶠ[𝓝 s] fun _ => 0 := by
                filter_upwards [Metric.isOpen_ball.mem_nhds hs] with s' hs'
                refine hJ0K (|t| + 1) s' x ?_ hx
                have h1 := abs_sub_abs_le_abs_sub s' t
                rw [Metric.mem_ball, Real.dist_eq] at hs'
                linarith
              exact (hasDerivAt_const s 0).congr_of_eventuallyEq hev
            exact hd.unique hc
          simp [bound, indicator_of_notMem hx, h0])
      hbi (Eventually.of_forall fun x s _ => hdiv s x)
    rw [← hzero t]; exact this.2
  intro t
  exact is_const_of_deriv_eq_zero
    (fun s => (hder s).differentiableAt) (fun s => (hder s).deriv) t 0

end QEG.PaperI
