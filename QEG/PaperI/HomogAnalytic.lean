module

public import QEG.PaperI.ScaledRealization

/-!
# Paper I: a homogeneous analytic germ is a homogeneous polynomial

Corollary «The scale-free primitive Hessian is the local Fierz–Pauli form»: an analytic germ at
`k = 0` homogeneous of degree `s` under positive dilations is analytic everywhere
(`homog_analyticAt`), `s` is a natural number `N` and the germ is the homogeneous polynomial
`k ↦ (N!)⁻¹ D^N f(0)(k, …, k)` (`homog_analytic_poly`); on a line this is `homog_analytic_line`,
by the analytic order and the identity theorem.
-/

@[expose] public section
open Filter Topology

namespace QEG.PaperI

/-- **A homogeneous analytic germ on the line.** If `g` is analytic at `0` and `g t = t^s • A` for
every `t > 0`, then either `A = 0` or `s` is a natural number `N` and `g t = t^N • A` near `0`. -/
theorem homog_analytic_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    (hg : AnalyticAt ℝ g 0) (s : ℝ) (A : E) (hhom : ∀ t, 0 < t → g t = t ^ s • A) :
    A = 0 ∨ ∃ N : ℕ, (N : ℝ) = s ∧ ∀ᶠ t in 𝓝 0, g t = t ^ N • A := by
  by_cases hA : A = 0
  · exact Or.inl hA
  right
  have hnt : analyticOrderAt g 0 ≠ ⊤ := by
    intro htop
    have hev := (analyticOrderAt_eq_top.1 htop)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have h1 := hball (show dist (ε / 2) 0 < ε by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    rw [hhom _ (by linarith)] at h1
    exact hA ((smul_eq_zero.1 h1).resolve_left (Real.rpow_pos_of_pos (by linarith) s).ne')
  obtain ⟨u, hu, hu0, hgu⟩ := hg.analyticOrderAt_ne_top.1 hnt
  set N := analyticOrderNatAt g 0
  simp only [sub_zero] at hgu
  -- `u(λt) = λ^{s−N} u(t)` near `0⁺`
  have hscale : ∀ lam : ℝ, 0 < lam → u 0 = lam ^ (s - N) • u 0 := by
    intro lam hl
    have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), u (lam * t) = lam ^ (s - N) • u t := by
      have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t = t ^ N • u t := nhdsWithin_le_nhds hgu
      have hlt : Tendsto (fun t : ℝ => lam * t) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_id : Continuous fun t : ℝ => lam * t).tendsto' 0 0 (by simp)
      have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (lam * t) = (lam * t) ^ N • u (lam * t) :=
        nhdsWithin_le_nhds (hlt.eventually hgu)
      filter_upwards [e1, e2, self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
      have hg1 := hhom t ht
      have hg2 := hhom (lam * t) (mul_pos hl ht)
      rw [h1] at hg1; rw [h2] at hg2
      have htN : (t ^ N : ℝ) ≠ 0 := pow_ne_zero _ ht.ne'
      have hlN : (lam ^ N : ℝ) ≠ 0 := pow_ne_zero _ hl.ne'
      have eu : u t = (t ^ N)⁻¹ • (t ^ s • A) := by rw [← hg1, smul_smul, inv_mul_cancel₀ htN, one_smul]
      have eu' : u (lam * t) = ((lam * t) ^ N)⁻¹ • ((lam * t) ^ s • A) := by
        rw [← hg2, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_pos hl ht).ne'), one_smul]
      rw [eu, eu', smul_smul, smul_smul, smul_smul]
      congr 1
      rw [Real.mul_rpow hl.le ht.le, mul_pow, Real.rpow_sub hl, Real.rpow_natCast]
      field_simp
    have t1 : Tendsto (fun t => u (lam * t)) (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := by
      have : Tendsto (fun t : ℝ => lam * t) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id : Continuous fun t : ℝ => lam * t).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      exact hu.continuousAt.tendsto.comp this
    have t2 : Tendsto (fun t => lam ^ (s - N) • u t) (𝓝[>] (0 : ℝ)) (𝓝 (lam ^ (s - N) • u 0)) :=
      (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).const_smul _
    exact tendsto_nhds_unique t1 (t2.congr' (hev1.mono fun t ht => ht.symm))
  have hsN : (N : ℝ) = s := by
    have e := hscale (Real.exp 1) (Real.exp_pos 1)
    have h1 : Real.exp 1 ^ (s - N) = 1 := by
      by_contra hne
      have : (1 - Real.exp 1 ^ (s - N)) • u 0 = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
      exact hu0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne)))
    rw [Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp, one_mul, Real.exp_eq_one_iff] at h1
    linarith
  refine ⟨N, hsN, ?_⟩
  -- identity theorem
  have hpow : AnalyticAt ℝ (fun t : ℝ => t ^ N • A) 0 := (analyticAt_id.pow N).smul analyticAt_const
  rw [← hg.frequently_eq_iff_eventually_eq hpow]
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t = t ^ N • A := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hhom t ht, ← hsN, Real.rpow_natCast]
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t (ht : 0 < t) => ht.ne'
  exact this.frequently.filter_mono (nhdsWithin_mono _ hsub)

/-- **A homogeneous analytic germ is analytic everywhere.** -/
theorem homog_analyticAt {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : V → E) (hf : AnalyticAt ℝ f 0) (s : ℝ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ k, f (t • k) = t ^ s • f k) (k0 : V) : AnalyticAt ℝ f k0 := by
  obtain ⟨U, hU, hUa⟩ := (hf.eventually_analyticAt).exists_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨t, ht, htk⟩ : ∃ t : ℝ, 0 < t ∧ t • k0 ∈ Metric.ball (0 : V) ε := by
    refine ⟨ε / (2 * (‖k0‖ + 1)), by positivity, ?_⟩
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : ‖k0‖ < ‖k0‖ + 1 := by linarith
    calc ε / (2 * (‖k0‖ + 1)) * ‖k0‖ ≤ ε / (2 * (‖k0‖ + 1)) * (‖k0‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  have hfe : f = fun k => (t ^ s)⁻¹ • f (t • k) := by
    funext k; rw [hhom t ht k, smul_smul, inv_mul_cancel₀ (Real.rpow_pos_of_pos ht s).ne', one_smul]
  rw [hfe]
  have ha : AnalyticAt ℝ f (t • k0) := hUa _ (hball htk)
  exact (ha.comp (analyticAt_const.smul analyticAt_id)).const_smul

/-- **A homogeneous analytic germ is a homogeneous polynomial** (Corollary «The scale-free primitive
Hessian»: «an analytic germ at `k = 0` that is homogeneous of degree `n` is a homogeneous polynomial
of degree `n`, so `n ∈ ℕ`»). -/
theorem homog_analytic_poly {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : V → E) (hf : AnalyticAt ℝ f 0)
    (s : ℝ) (hhom : ∀ t : ℝ, 0 < t → ∀ k, f (t • k) = t ^ s • f k) :
    (∀ k, f k = 0) ∨ ∃ N : ℕ, (N : ℝ) = s ∧
      ∀ k, f k = ((N.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ N f 0 (fun _ => k) := by
  by_cases hz : ∀ k, f k = 0
  · exact Or.inl hz
  right
  push Not at hz
  obtain ⟨k0, hk0⟩ := hz
  have hline : ∀ k, AnalyticAt ℝ (fun t : ℝ => f (t • k)) 0 := fun k => by
    have h1 : AnalyticAt ℝ f ((fun t : ℝ => t • k) 0) := by
      show AnalyticAt ℝ f ((0 : ℝ) • k); rw [zero_smul]; exact hf
    have h2 : AnalyticAt ℝ (fun t : ℝ => t • k) 0 := analyticAt_id.smul analyticAt_const
    exact AnalyticAt.comp (g := f) (f := fun t : ℝ => t • k) h1 h2
  obtain ⟨N, hN, -⟩ := (homog_analytic_line _ (hline k0) s (f k0) fun t ht => hhom t ht k0).resolve_left hk0
  refine ⟨N, hN, fun k => ?_⟩
  -- `f(t k) = t^N f(k)` near `t = 0`
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f (t • k) = t ^ N • f k := by
    rcases homog_analytic_line _ (hline k) s (f k) (fun t ht => hhom t ht k) with h0 | ⟨N', hN', hev⟩
    · -- `f k = 0`: the line germ vanishes on `t > 0`, hence near `0`
      rw [h0]
      simp only [smul_zero]
      rw [← (hline k).frequently_eq_iff_eventually_eq analyticAt_const]
      have : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (t • k) = 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [hhom t ht, h0, smul_zero]
      have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t (ht : 0 < t) => ht.ne'
      exact this.frequently.filter_mono (nhdsWithin_mono _ hsub)
    · have : N' = N := by exact_mod_cast hN'.trans hN.symm
      rw [← this]; exact hev
  -- compare `N`-th derivatives at `0`
  have hcd : ContDiff ℝ ⊤ f := by
    have : AnalyticOnNhd ℝ f Set.univ := fun x _ => homog_analyticAt f hf s hhom x
    exact contDiffOn_univ.1 (this.contDiffOn uniqueDiffOn_univ)
  set L : ℝ →L[ℝ] V := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) k
  have hL : ∀ t, L t = t • k := fun t => by simp [L]
  have e1 : iteratedDeriv N (fun t : ℝ => f (t • k)) 0 = iteratedFDeriv ℝ N f 0 (fun _ => k) := by
    have hfun : (fun t : ℝ => f (t • k)) = f ∘ L := by funext t; simp [hL]
    rw [iteratedDeriv_eq_iteratedFDeriv, hfun,
      L.iteratedFDeriv_comp_right hcd 0 (by exact_mod_cast le_top)]
    simp [hL]
  have e2 : iteratedDeriv N (fun t : ℝ => f (t • k)) 0 = (N.factorial : ℝ) • f k := by
    have hev' : (fun t : ℝ => f (t • k)) =ᶠ[𝓝 0] fun t => t ^ N • f k := hev
    rw [hev'.iteratedDeriv_eq, iteratedDeriv_smul_const (contDiffAt_id.pow N), iteratedDeriv_fun_pow_zero]
    simp
  rw [← e1, e2, smul_smul, inv_mul_cancel₀ (by exact_mod_cast N.factorial_ne_zero), one_smul]

end QEG.PaperI
