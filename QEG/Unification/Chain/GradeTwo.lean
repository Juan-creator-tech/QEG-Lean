module

public import QEG.Unification.Chain.JointDensity

/-!
# A response of refinement character `t²` is linear in the second grade and quadratic in the first

**Starting point**: `dens_character` (`JointDensity`). A function of the covariant jets that is twice differentiable at the
flat source-free vacuum and has the refinement character `t²` is `D φ(0)` on `(∇f, Riem)` plus `½ D²φ(0)` on `f`
(`grade_two`). No monomial of another grade survives: no constant term, nothing quadratic in the curvature, no `R f f`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix Filter Topology

variable {N : ℕ}

/-- The jets of grade one: `f`. -/
def P1 (j : Jets N) : Jets N := (fun k => (if (k : ℕ) = 0 then (1 : ℝ) else 0) • j.1 k, 0)

/-- The jets of grade two: `∇f` and `Riem`. -/
def P2 (j : Jets N) : Jets N :=
  (fun k => (if (k : ℕ) = 1 then (1 : ℝ) else 0) • j.1 k, fun k => (if (k : ℕ) = 0 then (1 : ℝ) else 0) • j.2 k)

/-- The velocity of the refinement. -/
def wt' (j : Jets N) (t : ℝ) : Jets N :=
  (fun k => ((((k : ℕ) + 1 : ℕ) : ℝ) * t ^ (k : ℕ)) • j.1 k, fun k => ((((k : ℕ) + 2 : ℕ) : ℝ) * t ^ ((k : ℕ) + 1)) • j.2 k)

theorem wt_zero (j : Jets N) : wt 0 j = 0 := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> simp [wt]

theorem wt_hasDerivAt (j : Jets N) (t : ℝ) : HasDerivAt (fun t => wt t j) (wt' j t) t := by
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun k => ?_) (hasDerivAt_pi.2 fun k => ?_)
  · have h := hasDerivAt_pow ((k : ℕ) + 1) t
    simpa using h.smul_const (j.1 k)
  · have h := hasDerivAt_pow ((k : ℕ) + 2) t
    simpa using h.smul_const (j.2 k)

theorem wt'_zero (j : Jets N) : wt' j 0 = P1 j := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · show ((((k : ℕ) + 1 : ℕ) : ℝ) * 0 ^ (k : ℕ)) • j.1 k = (if (k : ℕ) = 0 then (1 : ℝ) else 0) • j.1 k
    congr 1
    split_ifs with h
    · rw [h]; norm_num
    · rw [zero_pow h, mul_zero]
  · simp [wt', P1]

theorem wt'_hasDerivAt (j : Jets N) : HasDerivAt (wt' j) ((2 : ℝ) • P2 j) 0 := by
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun k => ?_) (hasDerivAt_pi.2 fun k => ?_)
  · have h := ((hasDerivAt_pow (k : ℕ) (0 : ℝ)).const_mul (((k : ℕ) + 1 : ℕ) : ℝ)).smul_const (j.1 k)
    refine h.congr_deriv ?_
    show _ = (2 : ℝ) • ((if (k : ℕ) = 1 then (1 : ℝ) else 0) • j.1 k)
    rw [smul_smul]
    congr 1
    split_ifs with h1
    · rw [h1]; norm_num
    · rcases Nat.lt_or_ge (k : ℕ) 1 with h2 | h2
      · rw [show (k : ℕ) = 0 by omega]; norm_num
      · rw [zero_pow (show (k : ℕ) - 1 ≠ 0 by omega)]; ring
  · have h := ((hasDerivAt_pow ((k : ℕ) + 1) (0 : ℝ)).const_mul (((k : ℕ) + 2 : ℕ) : ℝ)).smul_const (j.2 k)
    refine h.congr_deriv ?_
    show _ = (2 : ℝ) • ((if (k : ℕ) = 0 then (1 : ℝ) else 0) • j.2 k)
    rw [smul_smul]
    congr 1
    split_ifs with h1
    · rw [h1]; norm_num
    · rw [Nat.add_sub_cancel, zero_pow h1]; ring

/-- **The structure of a response of refinement character `t²`.** -/
theorem grade_two {φ : Jets N → ℝ} (hφ : ContDiffAt ℝ 2 φ 0) (h : ∀ t, 0 < t → ∀ j, φ (wt t j) = t ^ 2 * φ j) (j : Jets N) :
    φ j = fderiv ℝ φ 0 (P2 j) + 1 / 2 * fderiv ℝ (fderiv ℝ φ) 0 (P1 j) (P1 j) := by
  have hd : ∀ᶠ x in 𝓝 (0 : Jets N), DifferentiableAt ℝ φ x := by
    filter_upwards [hφ.eventually (by simp)] with x hx using hx.differentiableAt (by norm_num)
  have hc : ContinuousAt (fun t => wt t j) 0 := (wt_hasDerivAt j 0).continuousAt
  have hd' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (wt t j) := by
    have := hc.eventually (p := fun x => DifferentiableAt ℝ φ x) (by show ∀ᶠ x in 𝓝 (wt 0 j), _; rw [wt_zero]; exact hd)
    exact this
  -- the first derivative along the refinement
  let ψ : ℝ → ℝ := fun t => fderiv ℝ φ (wt t j) (wt' j t)
  have hψ : ∀ᶠ t in 𝓝[>] (0 : ℝ), ψ t = 2 * φ j * t := by
    filter_upwards [hd'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht h0
    have h1 : HasDerivAt (fun t => φ (wt t j)) (ψ t) t := ht.hasFDerivAt.comp_hasDerivAt t (wt_hasDerivAt j t)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * φ j) (2 * φ j * t) t := by
      refine ((hasDerivAt_pow 2 t).mul_const (φ j)).congr_deriv ?_
      simp; ring
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds h0] with s hs using h s hs j
  -- its derivative at the vacuum
  have h2 : DifferentiableAt ℝ (fderiv ℝ φ) 0 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h3 : HasDerivAt (fun t => fderiv ℝ φ (wt t j)) (fderiv ℝ (fderiv ℝ φ) 0 (P1 j)) 0 := by
    have h4 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) 0) (wt 0 j) := by rw [wt_zero]; exact h2.hasFDerivAt
    have h5 := h4.comp_hasDerivAt (0 : ℝ) (wt_hasDerivAt j 0)
    rwa [wt'_zero] at h5
  have hE : HasDerivAt ψ (fderiv ℝ (fderiv ℝ φ) 0 (P1 j) (P1 j) + fderiv ℝ φ 0 ((2 : ℝ) • P2 j)) 0 := by
    have := h3.clm_apply (wt'_hasDerivAt j)
    rwa [wt'_zero, wt_zero] at this
  have hψ0 : ψ 0 = 0 := by
    have l1 : Tendsto ψ (𝓝[>] 0) (𝓝 (ψ 0)) := hE.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have l2 : Tendsto (fun t : ℝ => 2 * φ j * t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => 2 * φ j * t) (𝓝 0) (𝓝 (2 * φ j * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique l1 (l2.congr' (hψ.mono fun _ h => h.symm))
  have e1 : HasDerivWithinAt ψ (2 * φ j) (Set.Ioi 0) 0 := by
    have : HasDerivWithinAt (fun t : ℝ => 2 * φ j * t) (2 * φ j) (Set.Ioi 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * φ j)).hasDerivWithinAt
    exact this.congr_of_eventuallyEq hψ (by rw [hψ0]; ring)
  have e2 := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ e1 hE.hasDerivWithinAt
  rw [map_smul, smul_eq_mul] at e2
  linarith

end QEG.Unification.Chain
