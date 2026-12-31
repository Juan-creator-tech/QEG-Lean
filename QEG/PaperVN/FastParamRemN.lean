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

section Conj

open QEG.PaperVN.FastComplexS QEG.PaperVN.FastCell QEG.PaperVN.FastComplex QEG.PaperVN.EtaRemainder
  QEG.N.Gravity.QuarticBeta

theorem Lam_neg (a b c : ℝ) (i j k l : Fin 6) : Lam (-a) (-b) (-c) i j k l = -Lam a b c i j k l := by
  unfold Lam; split_ifs <;> push_cast <;> ring

theorem conj_T4c (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (a : Fin 6 → ℂ) :
    (starRingEnd ℂ) (T4c T a a a a) = T4c T (fun i => (starRingEnd ℂ) (a i)) (fun i => (starRingEnd ℂ) (a i))
      (fun i => (starRingEnd ℂ) (a i)) (fun i => (starRingEnd ℂ) (a i)) := by
  unfold T4c; simp [map_sum, map_mul, Complex.conj_ofReal]

theorem T4c_negT (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (a : Fin 6 → ℂ) :
    T4c (fun i j k l => -T i j k l) a a a a = -T4c T a a a a := by
  unfold T4c; simp only [Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]

theorem fastEmb_neg (v : Fin 42 → ℝ) (c : Fin 8) (i : Fin 6) :
    fastEmb (fun j => -v j) c i = -fastEmb v c i := by
  unfold fastEmb; simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem conj_xiS (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) (g : Fin 42 → ℝ) (c : Fin 8) :
    (fun i => (starRingEnd ℂ) (xiS α β w g c i)) =
      xiS α (fun j => -β j) (fun i => (starRingEnd ℂ) (w i)) g c := by
  funext i
  have ha : amp (fun j => -β j) g = fun j => -amp β g j := by funext j; simp [amp]
  simp only [xiS, ha, cpx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, fastEmb_neg, Complex.ofReal_neg]
  ring

/-- **The conjugate vertex**: `conj V(u, α + iβ, w) = V(ū, α − iβ, w̄)`. -/
theorem conj_vertS (u : Fin 3 → ℂ) (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) (g : Fin 42 → ℝ) :
    (starRingEnd ℂ) (vertS u α β w g) =
      vertS (fun k => (starRingEnd ℂ) (u k)) α (fun j => -β j) (fun i => (starRingEnd ℂ) (w i)) g := by
  unfold vertS
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hre : ∀ k, ((starRingEnd ℂ) (u k)).re = (u k).re := fun k => Complex.conj_re _
  have him : ∀ k, ((starRingEnd ℂ) (u k)).im = -(u k).im := fun k => Complex.conj_im _
  simp only [hre, him]
  have hL : Lam (-(u 0).im) (-(u 1).im) (-(u 2).im) = fun i j k l => -Lam (u 0).im (u 1).im (u 2).im i j k l := by
    funext i j k l; exact Lam_neg _ _ _ i j k l
  rw [hL, T4c_negT, map_add, map_mul, map_mul, map_mul, conj_T4c, conj_T4c, conj_xiS, Complex.conj_I]
  simp only [map_div₀, map_one, map_ofNat]
  ring

end Conj

section Remainder

open QEG.PaperVN.FastFock QEG.PaperVN.FastLadder QEG.PaperVN.FastParam QEG.PaperVN.EtaRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.FastComplex QEG.PaperVN.FastFeshbach QEG.PaperVN.FastHermite
  QEG.PaperVN.FastCell QEG.PaperVN.FastMult QEG.PaperVN.FastSecond QEG.PaperVN.FastPoly QEG.PaperVN.FastComplexBound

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

/-- **The Feshbach fixed point at complex block parameters**, wherever it exists in the disc. -/
noncomputable def EfixP (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock) (p : Fin 5 → ℂ)
    (z : Fin 6 → ℂ) : ℂ :=
  Classical.epsilon fun E : ℂ => ‖E‖ ≤ 1 / 4 ∧
    E = v0P b hb0 hr p z - inner ℂ (psiP b hb0 hr p z) (G p z E (phiP b hb0 hr p z))

/-- the norm of the resolvent of the family from its numerical range -/
theorem GP_norm {c : ℝ} (hc : c ≤ 0.01) (G : Fock →L[ℂ] Fock) {E : ℂ} (hE : ‖E‖ ≤ 1 / 4)
    (h : ∀ y, (0.86 - c - ‖E‖) * ‖G y‖ ^ 2 ≤ (inner ℂ (G y) y).re) : ‖G‖ ≤ 1.67 := by
  have hm : 0.6 ≤ 0.86 - c - ‖E‖ := by linarith
  calc ‖G‖ ≤ 1 / (0.86 - c - ‖E‖) := QEG.PaperVN.FastResolvent.num_norm G (by linarith) h
    _ ≤ 1 / 0.6 := one_div_le_one_div_of_le (by norm_num) hm
    _ ≤ 1.67 := by norm_num

include hb0 hr in
/-- **The fixed point exists and is `EfixP`** on `U`, when the vacuum vectors are bounded by `A ≤ 3·10³γ`. -/
theorem EfixP_spec' {U : Set (Fin 5 → ℂ)} {A c : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1e-80) (hc : c ≤ 0.01)
    (hvac : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ‖psiP b hb0 hr p z‖ ≤ A ∧ ‖phiP b hb0 hr p z‖ ≤ A ∧
      ‖v0P b hb0 hr p z‖ ≤ A)
    (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (hnum : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ∀ y,
      (0.86 - c - ‖E‖) * ‖G p z E y‖ ^ 2 ≤ (inner ℂ (G p z E y) y).re)
    (hres : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 →
      G p z E - G p z E' = (E - E') • (G p z E).comp (G p z E')) :
    IsFixP b hb0 hr G (EfixP b hb0 hr G) U := by
  intro p hp z hz
  obtain ⟨hψ, hφ, hv⟩ := hvac p hp z hz
  obtain ⟨E, hE, -⟩ := QEG.PaperVN.FastFeshbach.feshbach_fixed' A hA0 hA _ _ _ hψ hφ hv (G p z)
    (fun E hE => GP_norm hc (G p z E) hE (hnum p hp z hz E hE)) (hres p hp z hz)
  exact Classical.epsilon_spec (p := fun E : ℂ => ‖E‖ ≤ 1 / 4 ∧
    E = v0P b hb0 hr p z - inner ℂ (psiP b hb0 hr p z) (G p z E (phiP b hb0 hr p z))) ⟨E, hE⟩

include hb0 hr in
/-- the fixed point for vacuum vectors bounded by `3·10³γ` -/
theorem EfixP_spec {U : Set (Fin 5 → ℂ)} {γ A c : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hA0 : 0 ≤ A)
    (hA : A ≤ 3e3 * γ) (hc : c ≤ 0.01)
    (hvac : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ‖psiP b hb0 hr p z‖ ≤ A ∧ ‖phiP b hb0 hr p z‖ ≤ A ∧
      ‖v0P b hb0 hr p z‖ ≤ A)
    (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (hnum : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ∀ y,
      (0.86 - c - ‖E‖) * ‖G p z E y‖ ^ 2 ≤ (inner ℂ (G p z E y) y).re)
    (hres : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 →
      G p z E - G p z E' = (E - E') • (G p z E).comp (G p z E')) :
    IsFixP b hb0 hr G (EfixP b hb0 hr G) U :=
  EfixP_spec' b hb0 hr hA0 (by nlinarith) hc hvac G hnum hres

/-- the conjugate block parameters' vertex -/
theorem conj_vertP (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) (y : Fin 42 → ℝ) :
    (starRingEnd ℂ) (vertP m0τ m0S p z y) =
      QEG.PaperVN.FastComplexS.vertS (fun k => (starRingEnd ℂ) (uP p k)) (fun j => (kapP m0τ m0S p j).re)
        (fun j => -(kapP m0τ m0S p j).im) (fun i => (starRingEnd ℂ) (wz z i)) y := by
  unfold vertP; exact conj_vertS _ _ _ _ _

include hb0 hr in
/-- **`ψ` has at most four quanta**, and is represented by the conjugate vertex. -/
theorem psiP_rep (p : Fin 5 → ℂ) (z : Fin 6 → ℂ) : HasDeg 4 (psiP b hb0 hr p z) ∧
    ∀ᵐ y ∂vac m0τ m0S, (starRingEnd ℂ) (vertP m0τ m0S p z y) =
      (b.repr.symm (psiP b hb0 hr p z) : (Fin 42 → ℝ) → ℂ) y := by
  obtain ⟨c, hc, he⟩ := rep_of_raises b hb0 (QEG.PaperVN.FastComplexChi.raises_vertS b hr
    (fun k => (starRingEnd ℂ) (uP p k)) (fun j => (kapP m0τ m0S p j).re) (fun j => -(kapP m0τ m0S p j).im)
    (fun i => (starRingEnd ℂ) (wz z i)))
  have hm := memLp_conj (memLp_vertP b hb0 hr p z)
  have e : hm.toLp _ = b.repr.symm c := by
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hm.coeFn_toLp, he] with y h1 h2
    rw [h1, ← h2]; exact conj_vertP p z y
  have hpsi : psiP b hb0 hr p z = c := by
    unfold psiP; rw [e, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨hpsi ▸ hc, ?_⟩
  rw [hpsi]
  filter_upwards [he] with y hy
  rw [← hy]; exact conj_vertP p z y

theorem nc_conj (w : Fin 6 → ℂ) : nc (fun i => (starRingEnd ℂ) (w i)) = nc w := by
  unfold nc absv; simp only [Complex.norm_conj]

/-- the reduced free resolvent where the frequencies and `E` are admissible -/
theorem REP_eq {p : Fin 5 → ℂ} {E : ℂ} (hω : ∀ j, (0.86 : ℝ) ≤ (omgP p j).re) (hE : ‖E‖ < 0.86) :
    REP p E = QEG.PaperVN.FastComplexRE.REc (by norm_num) hω hE := by
  unfold REP; rw [dif_pos ⟨hω, hE⟩]

theorem REPa_eq {p : Fin 5 → ℂ} {E : ℂ} (hω : ∀ j, (0.86 : ℝ) ≤ ((starRingEnd ℂ) (omgP p j)).re)
    (hE : ‖E‖ < 0.86) :
    REPa p E = QEG.PaperVN.FastComplexRE.REc (ω := fun j => (starRingEnd ℂ) (omgP p j)) (by norm_num) hω hE := by
  unfold REPa; rw [dif_pos ⟨hω, hE⟩]

set_option allowUnsafeReducibility true in
attribute [local irreducible] REP REPa psiP phiP v0P S2P TofP EfixP in
set_option maxHeartbeats 2000000 in
include hb0 hr in
/-- **The remainder on the circles at complex block parameters.** On a set `U` of block parameters with chart
coordinates in the factor-two window up to imaginary parts `≤ ε ≤ γ/50`, mode amplitudes `|Re κ| ≤ κ`,
`|Im κ| ≤ δ Re κ` with `(1+δ)⁴κ⁴ ≤ 7.9`, frequencies with real part at least `0.86` and vacuum vectors at most
`A ≤ 3·10³γ`, the remainder along a fixed point of the cited family obeys `|r| ≤ 3.3·10¹⁵γ³` on the closed unit
ball of retained fields. -/
theorem sphereP {U : Set (Fin 5 → ℂ)} (hμ : -(1 / 4) ≤ min m0τ m0S) {γ A κ δ ε : ℝ} (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 5.228e-96) (hA0 : 0 ≤ A) (hA : A ≤ 3e3 * γ) (hε0 : 0 ≤ ε) (hε : ε ≤ γ / 50) (hδ : 0 < δ)
    (hκ0 : 0 ≤ κ) (hK8 : (1 + δ) ^ 4 * κ ^ 4 ≤ 7.9)
    (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (hnum : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E : ℂ, ‖E‖ ≤ 1 / 4 → ∀ y,
      (0.86 - 1e7 * γ - ‖E‖) * ‖G p z E y‖ ^ 2 ≤ (inner ℂ (G p z E y) y).re)
    (hres : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ∀ E E' : ℂ, ‖E‖ ≤ 1 / 4 → ‖E'‖ ≤ 1 / 4 →
      G p z E - G p z E' = (E - E') • (G p z E).comp (G p z E'))
    (hres2 : ∀ p ∈ U, ∀ (X : Fin 6 → ℝ) (s : ℂ), nc (s • cpx X) ≤ 1 → ∀ (E : ℂ), ‖E‖ ≤ 1 / 4 →
      ∀ (c' χ : Fock),
      (∀ᵐ y ∂vac m0τ m0S, (starRingEnd ℂ) (vertP m0τ m0S p (s • cpx X) y) *
          (b.repr.symm (REPa p ((starRingEnd ℂ) E) (psiP b hb0 hr p (s • cpx X))) : (Fin 42 → ℝ) → ℂ) y =
          (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) y) →
      χ = QEG.PaperVN.FastRE.Qop c' →
      inner ℂ (psiP b hb0 hr p (s • cpx X)) (G p (s • cpx X) E (phiP b hb0 hr p (s • cpx X))) =
        inner ℂ (psiP b hb0 hr p (s • cpx X)) (REP p E (phiP b hb0 hr p (s • cpx X))) -
          inner ℂ χ (G p (s • cpx X) E (phiP b hb0 hr p (s • cpx X))))
    (hvac : ∀ p ∈ U, ∀ z, nc z ≤ 1 → ‖psiP b hb0 hr p z‖ ≤ A ∧ ‖phiP b hb0 hr p z‖ ≤ A ∧
      ‖v0P b hb0 hr p z‖ ≤ A)
    (hω : ∀ p ∈ U, ∀ j, (0.86 : ℝ) ≤ (omgP p j).re)
    (hu : ∀ p ∈ U, |(p 0).re| ≤ 9 * (2 * γ) ∧ |(p 1).re| ≤ 6 * (2 * γ) ∧ |(p 2).re| ≤ 2 * γ ∧
      |(p 0).im| ≤ 9 * ε ∧ |(p 1).im| ≤ 6 * ε ∧ |(p 2).im| ≤ ε)
    (hk : ∀ p ∈ U, ∀ j, |(kapP m0τ m0S p j).re| ≤ κ ∧ |(kapP m0τ m0S p j).im| ≤ δ * (kapP m0τ m0S p j).re)
    {p : Fin 5 → ℂ} (hp : p ∈ U) (X : Fin 6 → ℝ) (s : ℂ) (hs : nc (s • cpx X) ≤ 1) :
    ‖rP b hb0 hr G (EfixP b hb0 hr G) p (s • cpx X)‖ ≤ 3.3e15 * γ ^ 3 := by
  have hc : 1e7 * γ ≤ 0.01 := by linarith
  have hfix := EfixP_spec b hb0 hr hγ hγ1 hA0 hA hc hvac G hnum hres
  have hres2' := hres2 p hp X s hs
  clear hres2
  set z := s • cpx X with hz
  set E := EfixP b hb0 hr G p z with hEdef
  obtain ⟨hE4, hfz⟩ := hfix p hp z hs
  simp only [TofP] at hfz
  rw [← hEdef] at hE4 hfz
  obtain ⟨hψ, hφ, hv⟩ := hvac p hp z hs
  have hE86 : ‖E‖ < 0.86 := by linarith
  have hEc : ‖(starRingEnd ℂ) E‖ < 0.86 := by rw [Complex.norm_conj]; exact hE86
  have hωp := hω p hp
  have hωc : ∀ j, (0.86 : ℝ) ≤ ((starRingEnd ℂ) (omgP p j)).re := fun j => by
    rw [Complex.conj_re]; exact hωp j
  have h00 : ‖(0 : ℂ)‖ < 0.86 := by norm_num
  -- the sector vector
  set Ra := REPa p ((starRingEnd ℂ) E) (psiP b hb0 hr p z) with hRa
  have hRadeg : HasDeg 4 Ra := by
    rw [hRa, REPa_eq hωc hEc]
    exact QEG.PaperVN.FastComplexRE.REc_deg _ _ _ (psiP_rep b hb0 hr p z).1
  have hRan : ‖Ra‖ ≤ 1.64 * A := by
    rw [hRa, REPa_eq hωc hEc]
    have hn := QEG.PaperVN.FastComplexRE.REc_norm (ω := fun j => (starRingEnd ℂ) (omgP p j))
      (by norm_num : (0 : ℝ) < 0.86) hωc hEc
    rw [Complex.norm_conj] at hn
    have h1 : 1 / (0.86 - ‖E‖) ≤ 1.64 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    calc ‖_‖ ≤ ‖QEG.PaperVN.FastComplexRE.REc (ω := fun j => (starRingEnd ℂ) (omgP p j)) (by norm_num) hωc hEc‖ *
          ‖psiP b hb0 hr p z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1.64 * A := mul_le_mul (hn.trans h1) hψ (norm_nonneg _) (by norm_num)
  obtain ⟨u0r, u1r, u2r, u0i, u1i, u2i⟩ := hu p hp
  have hcu : ∀ k : Fin 3, ((starRingEnd ℂ) (uP p k)).re = (uP p k).re ∧
      ((starRingEnd ℂ) (uP p k)).im = -(uP p k).im := fun k => ⟨Complex.conj_re _, Complex.conj_im _⟩
  have e0 : uP p 0 = p 0 := rfl
  have e1 : uP p 1 = p 1 := rfl
  have e2 : uP p 2 = p 2 := rfl
  have hwz : nc (fun i => (starRingEnd ℂ) (wz z i)) ≤ 1 / Real.sqrt 8 := by
    rw [nc_conj]; exact nc_wz hs
  obtain ⟨c', -, hae, hc'⟩ := QEG.PaperVN.FastComplexChi.vertexS_on_four b hr hμ (g := 2 * γ) (ε := ε)
    (by linarith) hε0 hδ hκ0 (fun k => (starRingEnd ℂ) (uP p k))
    (by rw [(hcu 0).1, e0]; exact u0r) (by rw [(hcu 1).1, e1]; exact u1r) (by rw [(hcu 2).1, e2]; exact u2r)
    (by rw [(hcu 0).2, abs_neg, e0]; exact u0i) (by rw [(hcu 1).2, abs_neg, e1]; exact u1i)
    (by rw [(hcu 2).2, abs_neg, e2]; exact u2i)
    (fun j => (kapP m0τ m0S p j).re) (fun j => -(kapP m0τ m0S p j).im) (fun j => (hk p hp j).1)
    (fun j => by rw [abs_neg]; exact (hk p hp j).2) hwz hRadeg
  set χ := QEG.PaperVN.FastRE.Qop c' with hχ
  have hK0 : (0 : ℝ) ≤ (42 * 24 / 1.72) * (42 * 32 / 1.72) := by norm_num
  have hχn : ‖χ‖ ≤ 36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * A := by
    refine (QEG.PaperVN.FastRE.Qop_norm_le c').trans (hc'.trans ?_)
    set K0 : ℝ := (42 * 24 / 1.72) * (42 * 32 / 1.72)
    have hKb : (1 + δ) ^ 4 * κ ^ 4 * K0 + 2 ≤ 7.9 * K0 + 2 := by nlinarith
    have hK1 : 1 ≤ K0 := by norm_num [K0]
    have hcoef : 18 * (2 * γ + ε) * ((1 + δ) ^ 4 * κ ^ 4 * K0 + 2) ≤ 36 * γ * 8 * (K0 + 1 / 4) := by
      have h1 : 18 * (2 * γ + ε) * ((1 + δ) ^ 4 * κ ^ 4 * K0 + 2) ≤ 18 * (2 * γ + ε) * (7.9 * K0 + 2) :=
        mul_le_mul_of_nonneg_left hKb (by linarith)
      refine h1.trans ?_
      nlinarith
    have hRa0 := norm_nonneg Ra
    calc 18 * (2 * γ + ε) * ((1 + δ) ^ 4 * κ ^ 4 * K0 + 2) * ‖Ra‖
        ≤ 36 * γ * 8 * (K0 + 1 / 4) * ‖Ra‖ := mul_le_mul_of_nonneg_right hcoef hRa0
      _ ≤ 36 * γ * 8 * (K0 + 1 / 4) * (1.64 * A) :=
          mul_le_mul_of_nonneg_left hRan (by positivity)
      _ = 36 * γ * 8 * (K0 + 1 / 4) * 1.64 * A := by ring
  have hae' : ∀ᵐ y ∂vac m0τ m0S, (starRingEnd ℂ) (vertP m0τ m0S p z y) *
      (b.repr.symm Ra : (Fin 42 → ℝ) → ℂ) y = (b.repr.symm c' : (Fin 42 → ℝ) → ℂ) y := by
    filter_upwards [hae] with y hy
    rw [conj_vertP]; exact hy
  have h2 : inner ℂ (psiP b hb0 hr p z) (G p z E (phiP b hb0 hr p z)) =
      inner ℂ (psiP b hb0 hr p z) (REP p E (phiP b hb0 hr p z)) - inner ℂ χ (G p z E (phiP b hb0 hr p z)) :=
    hres2' E hE4 c' χ hae' hχ
  have hrw : rP b hb0 hr G (EfixP b hb0 hr G) p z =
      inner ℂ (psiP b hb0 hr p z) (REP p 0 (phiP b hb0 hr p z)) -
        inner ℂ (psiP b hb0 hr p z) (G p z E (phiP b hb0 hr p z)) := by
    simp only [rP, S2P, TofP, hEdef]
  have hr1 : REP p E - REP p 0 = E • (REP p E).comp (REP p 0) := by
    rw [REP_eq hωp hE86, REP_eq hωp h00]
    exact QEG.PaperVN.FastComplexRE.REc_sub _ _ _ h00
  have hGn := hnum p hp z hs E hE4
  have hb0' : (0 : ℝ) ≤ 36 * γ * 8 * ((42 * 24 / 1.72) * (42 * 32 / 1.72) + 1 / 4) * 1.64 * A := by positivity
  clear_value χ Ra E z
  rw [hrw]
  refine remainder_sphere γ hγ hγ1 (psiP b hb0 hr p z) (phiP b hb0 hr p z) χ (REP p 0) (REP p E) (G p z E) E
    (v0P b hb0 hr p z) A _ 0.86 (by norm_num) hA0 hA hb0' le_rfl hψ hφ hχn hv hE4 hfz hGn ?_ ?_ h2 hr1
  · intro y; rw [REP_eq hωp hE86]
    exact QEG.PaperVN.FastComplexRE.REc_numrange _ _ _ y
  · intro y; rw [REP_eq hωp h00]
    have := QEG.PaperVN.FastComplexRE.REc_numrange (by norm_num : (0 : ℝ) < 0.86) hωp h00 y
    simpa using this

include hb0 hr in
/-- **The chart remainder is bounded on `U`.** From the bound `|r| ≤ K` on the closed unit ball of retained fields
(`sphereP`) and the joint holomorphy of `r` in the parameters and the line coordinate, Cauchy on the circle of radius
`9/10` bounds each quartic coefficient by `K/0.9⁴`, and the step combinations by `192 K/0.9⁴`. -/
theorem FP_bound {U : Set (Fin 5 → ℂ)} (G : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ → Fock →L[ℂ] Fock)
    (Ef : (Fin 5 → ℂ) → (Fin 6 → ℂ) → ℂ) {K : ℝ}
    (hT : ∀ X : Fin 6 → ℝ, AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => TofP b hb0 hr G Ef ps.1 (ps.2 • cpx X))
      {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1})
    (hS : ∀ X : Fin 6 → ℝ, AnalyticOnNhd ℂ (fun ps : (Fin 5 → ℂ) × ℂ => S2P b hb0 hr ps.1 (ps.2 • cpx X))
      {ps | ps.1 ∈ U ∧ ‖ps.2‖ < 1})
    (hK : ∀ p ∈ U, ∀ (X : Fin 6 → ℝ) (s : ℂ), nc (s • cpx X) ≤ 1 → ‖rP b hb0 hr G Ef p (s • cpx X)‖ ≤ K)
    {p : Fin 5 → ℂ} (hp : p ∈ U) (i : Fin 3) :
    ‖FP b hb0 hr G Ef i p‖ ≤ 192 * (K / (9 / 10) ^ 4) := by
  have hc : ∀ e, ‖cP b hb0 hr G Ef e p‖ ≤ K / (9 / 10) ^ 4 := by
    intro e
    have hdir : pdir e = QEG.PaperVN.FastStep.dir e := rfl
    have han : ∀ s : ℂ, ‖s‖ < 1 → AnalyticAt ℂ (fun s : ℂ => rP b hb0 hr G Ef p (s • cpx (pdir e))) s := by
      intro s hs
      have h := ((hS (pdir e)).sub (hT (pdir e))) (p, s) ⟨hp, hs⟩
      have hi : AnalyticAt ℂ (fun t : ℂ => ((p, t) : (Fin 5 → ℂ) × ℂ)) s := analyticAt_const.prod analyticAt_id
      exact AnalyticAt.comp (g := fun ps : (Fin 5 → ℂ) × ℂ => S2P b hb0 hr ps.1 (ps.2 • cpx (pdir e)) -
        TofP b hb0 hr G Ef ps.1 (ps.2 • cpx (pdir e))) (f := fun t : ℂ => ((p, t) : (Fin 5 → ℂ) × ℂ)) h hi
    have hdc : DiffContOnCl ℂ (fun s : ℂ => rP b hb0 hr G Ef p (s • cpx (pdir e))) (ball 0 (9 / 10)) := by
      refine DifferentiableOn.diffContOnCl fun s hs => (han s ?_).differentiableAt.differentiableWithinAt
      rw [closure_ball _ (by norm_num), mem_closedBall, dist_zero_right] at hs
      linarith
    have hsph : ∀ s ∈ sphere (0 : ℂ) (9 / 10), ‖rP b hb0 hr G Ef p (s • cpx (pdir e))‖ ≤ K := by
      intro s hs
      rw [mem_sphere, dist_zero_right] at hs
      refine hK p hp _ s ?_
      rw [hdir, QEG.PaperVN.FastStep.nc_line, hs]; norm_num
    exact coeff4_rad (by norm_num) hdc hsph
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  set k := K / (9 / 10) ^ 4
  have hk0 : 0 ≤ k := le_trans (norm_nonneg _) h0
  fin_cases i
  · show ‖32 * cP b hb0 hr G Ef 0 p‖ ≤ 192 * k
    rw [norm_mul]; norm_num; linarith
  · show ‖32 * (4 * cP b hb0 hr G Ef 2 p - cP b hb0 hr G Ef 0 p - cP b hb0 hr G Ef 1 p)‖ ≤ 192 * k
    rw [norm_mul]
    have : ‖4 * cP b hb0 hr G Ef 2 p - cP b hb0 hr G Ef 0 p - cP b hb0 hr G Ef 1 p‖ ≤ 6 * k := by
      calc _ ≤ ‖4 * cP b hb0 hr G Ef 2 p - cP b hb0 hr G Ef 0 p‖ + ‖cP b hb0 hr G Ef 1 p‖ := norm_sub_le _ _
        _ ≤ (‖4 * cP b hb0 hr G Ef 2 p‖ + ‖cP b hb0 hr G Ef 0 p‖) + ‖cP b hb0 hr G Ef 1 p‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ 6 * k := by rw [norm_mul]; norm_num; linarith
    norm_num; linarith
  · show ‖32 * cP b hb0 hr G Ef 1 p‖ ≤ 192 * k
    rw [norm_mul]; norm_num; linarith

end Remainder

end QEG.PaperVN.FastParamRem
