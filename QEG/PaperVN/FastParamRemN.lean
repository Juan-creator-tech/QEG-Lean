module

public import QEG.PaperVN.FastParamVacN

/-!
# The quartic Taylor coefficients at complex block parameters (Paper V, Supplement, Lemma S1.44, step «Dependence
on the block parameters», tenth part)

* `slice_deriv_analytic`: if `h(x, s)` is jointly holomorphic on an open set `S`, every `s`-derivative
  `∂ₛᵏ h(x, s)` is again jointly holomorphic on `S`;
* `coeff_analytic`: hence the Taylor coefficients `(1/k!) ∂ₛᵏ h(p, 0)` are holomorphic in the parameters;
* `coeff4_rad`: the Cauchy estimate of the quartic coefficient on a circle of radius `ρ`.
-/

@[expose] public section

namespace QEG.PaperVN.FastParamRem

open Complex Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **`s`-derivatives of a jointly holomorphic function are jointly holomorphic.** -/
theorem slice_deriv_analytic {S : Set (E × ℂ)} (hS : IsOpen S) {h : E × ℂ → ℂ} (hh : AnalyticOnNhd ℂ h S)
    (k : ℕ) : ∃ hk : E × ℂ → ℂ, AnalyticOnNhd ℂ hk S ∧
      ∀ x ∈ S, deriv^[k] (fun s => h (x.1, s)) x.2 = hk x := by
  induction k with
  | zero => exact ⟨h, hh, fun x _ => rfl⟩
  | succ k ih =>
    obtain ⟨hk, hka, hke⟩ := ih
    refine ⟨fun x => fderiv ℂ hk x ((0 : E), (1 : ℂ)), ?_, ?_⟩
    · have hf := hka.fderiv
      intro x hx
      exact (ContinuousLinearMap.apply ℂ ℂ ((0 : E), (1 : ℂ))).analyticAt _ |>.comp (hf x hx)
    · intro x hx
      rw [Function.iterate_succ_apply']
      have hev : deriv^[k] (fun s => h (x.1, s)) =ᶠ[nhds x.2] fun t => hk (x.1, t) := by
        have hc : Continuous fun t : ℂ => (x.1, t) := by fun_prop
        have hm : ∀ᶠ t in nhds x.2, (x.1, t) ∈ S :=
          hc.continuousAt.preimage_mem_nhds (hS.mem_nhds (by simpa using hx))
        filter_upwards [hm] with t ht
        exact hke (x.1, t) ht
      rw [hev.deriv_eq]
      have hd : HasDerivAt (fun t : ℂ => ((x.1, t) : E × ℂ)) ((0 : E), (1 : ℂ)) x.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have hF : HasFDerivAt hk (fderiv ℂ hk (x.1, x.2)) (x.1, x.2) :=
        ((hka x hx).differentiableAt).hasFDerivAt
      exact (hF.comp_hasDerivAt x.2 hd).deriv

/-- **The Taylor coefficients in `s` are holomorphic in the parameters.** If `h` is jointly holomorphic on an open
set `S` and `(p, 0) ∈ S` for `p ∈ U` (open), then `p ↦ ∂ₛᵏ h(p, 0)` is holomorphic on `U`. -/
theorem coeff_analytic {S : Set (E × ℂ)} (hS : IsOpen S) {h : E × ℂ → ℂ} (hh : AnalyticOnNhd ℂ h S)
    {U : Set E} (hU : IsOpen U) (hUS : ∀ p ∈ U, (p, (0 : ℂ)) ∈ S) (k : ℕ) :
    AnalyticOnNhd ℂ (fun p => iteratedDeriv k (fun s => h (p, s)) 0) U := by
  obtain ⟨hk, hka, hke⟩ := slice_deriv_analytic hS hh k
  have he : ∀ p ∈ U, iteratedDeriv k (fun s => h (p, s)) 0 = hk (p, 0) := by
    intro p hp
    rw [iteratedDeriv_eq_iterate]
    exact hke (p, 0) (hUS p hp)
  intro p hp
  have hev : (fun p => iteratedDeriv k (fun s => h (p, s)) 0) =ᶠ[nhds p] fun p => hk (p, 0) := by
    filter_upwards [hU.mem_nhds hp] with q hq using he q hq
  refine (AnalyticAt.congr ?_ hev.symm)
  have hi : AnalyticAt ℂ (fun q : E => ((q, (0 : ℂ)) : E × ℂ)) p := analyticAt_id.prod analyticAt_const
  exact AnalyticAt.comp (g := hk) (f := fun q : E => ((q, (0 : ℂ)) : E × ℂ)) (hka (p, 0) (hUS p hp)) hi

/-- **The Cauchy estimate of the quartic coefficient on a circle of radius `ρ`.** -/
theorem coeff4_rad {f : ℂ → ℂ} {K ρ : ℝ} (hρ : 0 < ρ) (hf : DiffContOnCl ℂ f (ball 0 ρ))
    (hK : ∀ z ∈ sphere (0 : ℂ) ρ, ‖f z‖ ≤ K) :
    ‖iteratedDeriv 4 f 0 / 24‖ ≤ K / ρ ^ 4 := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 4 hρ hf hK
  rw [norm_div]
  have : ‖(24 : ℂ)‖ = 24 := by norm_num
  rw [this]
  have e : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [e] at h
  rw [div_le_iff₀ (by norm_num)]
  calc ‖iteratedDeriv 4 f 0‖ ≤ 24 * K / ρ ^ 4 := h
    _ = K / ρ ^ 4 * 24 := by ring

section Remainder

open QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastParam QEG.PaperVN.EtaRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.FastComplex QEG.PaperVN.FastFeshbach QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastSecond QEG.PaperVN.FastPoly

/-- the three directions of the chart (trace, shear, mixed) -/
noncomputable def pdir (e : Fin 3) : Fin 6 → ℝ :=
  ![pt 1 0, pt 0 1, pt (1 / Real.sqrt 2) (1 / Real.sqrt 2)] e

variable {m0τ m0S : ℝ} (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ m0S)) (hb0 : b 0 = vacOne m0τ m0S)
  (hr : Rec b)

/-- **The frozen-frame remainder at complex block parameters**: `r = ⟨ψ, R₀φ⟩ − ⟨ψ, Gφ⟩`. -/
noncomputable def rP (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ) (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : ℂ :=
  S2P b hb0 hr p z - TofP b hb0 hr G Ef p z

/-- its quartic Taylor coefficient along the direction `e` -/
noncomputable def cP (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ) (e : Fin 3) (p : Fin 5 → ℂ) : ℂ :=
  iteratedDeriv 4 (fun s : ℂ => rP b hb0 hr G Ef p (s • cpx (pdir e))) 0 / 24

/-- **The chart remainder of the block step at complex parameters** (the combinations of the step identification). -/
noncomputable def FP (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ) : Fin 3 → (Fin 5 → ℂ) → ℂ :=
  ![fun p => 32 * cP b hb0 hr G Ef 0 p,
    fun p => 32 * (4 * cP b hb0 hr G Ef 2 p - cP b hb0 hr G Ef 0 p - cP b hb0 hr G Ef 1 p),
    fun p => 32 * cP b hb0 hr G Ef 1 p]

theorem isOpen_dom {U : Set (Fin 5 → ℂ)} (hU : IsOpen U) :
    IsOpen {ps : (Fin 5 → ℂ) × ℂ | ps.1 ∈ U ∧ ‖ps.2‖ < 1} :=
  (hU.preimage continuous_fst).inter (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

include hb0 hr in
/-- **The chart remainder is holomorphic in the five block parameters.** -/
theorem FP_analytic {U : Set (Fin 5 → ℂ)} (hU : IsOpen U) (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ)
    (hT : ∀ X : Fin 6 → ℝ, AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => TofP b hb0 hr G Ef ps.1 (ps.2 • cpx X))
      {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1})
    (hS : ∀ X : Fin 6 → ℝ, AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => S2P b hb0 hr ps.1 (ps.2 • cpx X))
      {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1}) (i : Fin 3) :
    AnalyticOnNhd ℂ (FP b hb0 hr G Ef i) U := by
  have hc : ∀ e, AnalyticOnNhd ℂ (cP b hb0 hr G Ef e) U := by
    intro e
    have hh : AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => rP b hb0 hr G Ef ps.1 (ps.2 • cpx (pdir e)))
        {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1} := (hS (pdir e)).sub (hT (pdir e))
    have := coeff_analytic (isOpen_dom hU) hh hU (fun p hp => ⟨hp, by simp⟩) 4
    exact this.div analyticOnNhd_const (fun _ _ => by norm_num)
  fin_cases i
  · exact analyticOnNhd_const.mul (hc 0)
  · exact analyticOnNhd_const.mul (((analyticOnNhd_const.mul (hc 2)).sub (hc 0)).sub (hc 1))
  · exact analyticOnNhd_const.mul (hc 1)

end Remainder

end QEG.PaperVN.FastParamRem
