module

public import QEG.PaperIV.Recovery
public import QEG.PaperIV.CriticalVortex
public import QEG.PaperIV.VortexEnergy
public import QEG.PaperIV.VortexSpectrum

/-!
# Paper IV, Theorem 4.34: the recovery estimates for the physical critical vortex

`Recovery` works on `EuclideanSpace ℝ (Fin 2)` with `Y : E2 → ℂ`, `a : E2 → Fin 2 → ℝ`; the vortex
of `QEG.Cited.AHField` lives on `ℝ × ℝ`. This module transports the vortex by the measure-preserving
linear map `φ x = (x 0, x 1)` and derives every hypothesis of `recovery_cost` for it:

* `φ_mp`, `norm_le_φ`, `tr_integral`, `tr_integrable`: the change of model;
* `Ytr_normsq`, `covD_tr`: `|Y|² = q`, `D_iY = D_ir + I D_ii`;
* `tr_decay`: the cited Jaffe–Taubes decay as `ε_L, η_L = O(e^{−cL/(2√2)})`;
* `vortex_compensator`: `d_L, m_{k,L} > 0` and the unique positive root `s_L` of the norm
  condition, for every `L > 0` (cited `JaffeTaubesZerosFinite`);
* `vortex_recovery_cost`: `L²(𝒯[Y_L] − 𝒯[Y_*]) → c₄(4πnK/κ_Π)²Ψ₂/Ψ₁²`.
-/

@[expose] public section

open MeasureTheory Filter Topology QEG.Cited QEG.PaperIV.Recovery

namespace QEG.PaperIV.RecoveryBridge

local notation "R2" => EuclideanSpace ℝ (Fin 2)

noncomputable def φ : R2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

lemma φ_apply (x : R2) : φ x = (x 0, x 1) := rfl

lemma φ_mp : MeasurePreserving φ volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ)

noncomputable def φL : R2 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

lemma φL_apply (x : R2) : φL x = (x 0, x 1) := rfl

lemma φ_eq : (φ : R2 → ℝ × ℝ) = φL := by funext x; rfl

lemma norm_le_φ (x : R2) : ‖x‖ ≤ Real.sqrt 2 * ‖φ x‖ := by
  rw [φ_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two, Prod.norm_def]
  have h0 : |x 0| ≤ max ‖x 0‖ ‖x 1‖ := le_max_left _ _
  have h1 : |x 1| ≤ max ‖x 0‖ ‖x 1‖ := le_max_right _ _
  set m := max ‖x 0‖ ‖x 1‖
  have hm : 0 ≤ m := (norm_nonneg _).trans (le_max_left _ _)
  rw [show Real.sqrt 2 * m = Real.sqrt (2 * m ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hm]]
  apply Real.sqrt_le_sqrt
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]

section
variable (G : AHField)

noncomputable def Ytr (x : R2) : ℂ := (G.y₁ (φ x) : ℂ) + (G.y₂ (φ x) : ℂ) * Complex.I
noncomputable def atr (x : R2) : Fin 2 → ℝ := ![G.a₁ (φ x), G.a₂ (φ x)]
noncomputable def Btr (x : R2) : ℝ := G.B (φ x)

lemma Ytr_normsq (x : R2) : ‖Ytr G x‖ ^ 2 = G.q (φ x) := by
  rw [← Complex.normSq_eq_norm_sq]; simp [Ytr, Complex.normSq_apply, AHField.q]; ring

lemma comp_hasFDeriv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (x : R2) :
    HasFDerivAt (fun y : R2 => (f (φ y) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ f (φ x)).comp φL)) x := by
  have h1 : HasFDerivAt (fun y : R2 => f (φL y)) ((fderiv ℝ f (φL x)).comp φL) x :=
    (hf (φL x)).hasFDerivAt.comp x φL.hasFDerivAt
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp x h1
  rw [φ_eq]; exact h2

lemma covD_tr (hG : G.Regular) (x : R2) :
    covD (Ytr G) (atr G) 0 x = (G.D1r (φ x) : ℂ) + (G.D1i (φ x) : ℂ) * Complex.I ∧
    covD (Ytr G) (atr G) 1 x = (G.D2r (φ x) : ℂ) + (G.D2i (φ x) : ℂ) * Complex.I := by
  obtain ⟨h1, h2, -, -⟩ := hG
  have d1 : Differentiable ℝ G.y₁ := h1.differentiable (by norm_num)
  have d2 : Differentiable ℝ G.y₂ := h2.differentiable (by norm_num)
  have hY : HasFDerivAt (Ytr G)
      (Complex.ofRealCLM.comp ((fderiv ℝ G.y₁ (φ x)).comp φL) +
        Complex.I • Complex.ofRealCLM.comp ((fderiv ℝ G.y₂ (φ x)).comp φL)) x := by
    have := (comp_hasFDeriv d1 x).add ((comp_hasFDeriv d2 x).mul_const Complex.I)
    have e : Ytr G = (fun y => (G.y₁ (φ y) : ℂ)) + fun y => (G.y₂ (φ y) : ℂ) * Complex.I := by
      funext y; simp [Ytr]
    rw [e]; exact this
  have e0 : φL (EuclideanSpace.single 0 1) = e₁ := by
    simp [φL_apply, e₁]
  have e1 : φL (EuclideanSpace.single 1 1) = e₂ := by
    simp [φL_apply, e₂]
  refine ⟨?_, ?_⟩
  · simp only [covD, hY.fderiv, atr, Ytr]
    simp only [add_apply, ContinuousLinearMap.comp_apply, e0,
      smul_apply, Complex.ofRealCLM_apply, Matrix.cons_val_zero]
    simp only [AHField.D1r, AHField.D1i, pd]
    apply Complex.ext <;> simp
  · simp only [covD, hY.fderiv, atr, Ytr]
    simp only [add_apply, ContinuousLinearMap.comp_apply, e1,
      smul_apply, Complex.ofRealCLM_apply, Matrix.cons_val_one]
    simp only [AHField.D2r, AHField.D2i, pd]
    apply Complex.ext <;> simp
end

open QEG.PaperIV.Recovery QEG.PaperIV.Vortex

/-- Decay transported to the Euclidean model: outside `B_L`, with `k = c/(2√2)`. -/
lemma tr_decay (hJD : JaffeTaubesDecay) (P : CriticalData) {G : AHField} (hG : G.Smooth)
    (hE : Integrable (P.density G)) (hB : P.BogomolnyPlus G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L, 0 < L → ∀ x : R2, L ≤ ‖x‖ →
      |‖Ytr G x‖ ^ 2 - P.v ^ 2| ≤ P.v ^ 2 * C * Real.exp (-(P.c / (2 * Real.sqrt 2)) * L) ∧
      ∀ i, ‖covD (Ytr G) (atr G) i x‖ ≤ P.v * P.c * C * Real.exp (-(P.c / (2 * Real.sqrt 2)) * L) := by
  obtain ⟨C, hC⟩ := P.vortex_decay hJD hG hE hB (ε := 1 / 2) (by norm_num) (by norm_num)
  have hv := P.hv; have hc := P.hc
  have hC0 : 0 ≤ C := by
    have h := (hC 0).1
    have : 0 ≤ P.v ^ 2 * C * Real.exp (-(1 - 1 / 2) * P.c * ‖(0 : ℝ × ℝ)‖) := (abs_nonneg _).trans h
    have hp : 0 < P.v ^ 2 * Real.exp (-(1 - 1 / 2) * P.c * ‖(0 : ℝ × ℝ)‖) := by positivity
    nlinarith [this]
  refine ⟨C, hC0, fun L hL x hx => ?_⟩
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hφ : L / Real.sqrt 2 ≤ ‖φ x‖ := by
    rw [div_le_iff₀ hs2]; have := norm_le_φ x; linarith
  have hexp : Real.exp (-(1 - 1 / 2) * P.c * ‖φ x‖) ≤ Real.exp (-(P.c / (2 * Real.sqrt 2)) * L) := by
    apply Real.exp_le_exp.mpr
    have : P.c / (2 * Real.sqrt 2) * L = (1 - 1 / 2) * P.c * (L / Real.sqrt 2) := by
      field_simp; ring
    nlinarith [this, mul_le_mul_of_nonneg_left hφ (by positivity : (0:ℝ) ≤ (1 - 1/2) * P.c)]
  obtain ⟨h1, -, h3⟩ := hC (φ x)
  refine ⟨?_, fun i => ?_⟩
  · rw [Ytr_normsq, abs_sub_comm]
    calc _ ≤ _ := h1
      _ ≤ _ := by gcongr
  · have hcv := covD_tr G hG.regular x
    have hn : ∀ r i : ℝ, ‖(r : ℂ) + (i : ℂ) * Complex.I‖ ^ 2 = r ^ 2 + i ^ 2 := by
      intro r i; rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
    have hb : ‖covD (Ytr G) (atr G) i x‖ ^ 2 ≤ (P.v * P.c * (C * Real.exp (-(1 - 1 / 2) * P.c * ‖φ x‖))) ^ 2 := by
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; rw [hcv.1, hn]; nlinarith [sq_nonneg (G.D2r (φ x)), sq_nonneg (G.D2i (φ x))]
      · simp only [Fin.mk_one, Fin.isValue]; rw [hcv.2, hn]; nlinarith [sq_nonneg (G.D1r (φ x)), sq_nonneg (G.D1i (φ x))]
    have hnn : 0 ≤ P.v * P.c * (C * Real.exp (-(1 - 1 / 2) * P.c * ‖φ x‖)) := by positivity
    have := abs_le_of_sq_le_sq' hb hnn |>.2
    calc _ ≤ _ := this
      _ = P.v * P.c * C * Real.exp (-(1 - 1 / 2) * P.c * ‖φ x‖) := by ring
      _ ≤ _ := by gcongr

lemma tr_integral (f : ℝ × ℝ → ℝ) : ∫ x : R2, f (φ x) = ∫ y, f y := φ_mp.integral_comp' f

lemma tr_integrable {f : ℝ × ℝ → ℝ} : Integrable (fun x : R2 => f (φ x)) ↔ Integrable f :=
  φ_mp.integrable_comp_emb φ.measurableEmbedding

lemma Ytr_cont {G : AHField} (hG : G.Regular) : Continuous (Ytr G) := by
  obtain ⟨-, -, -, -, -, -⟩ := AHField.continuous_parts G hG
  obtain ⟨h1, h2, -, -⟩ := hG
  have hφc : Continuous (φ : R2 → ℝ × ℝ) := by rw [φ_eq]; exact φL.continuous
  unfold Ytr
  exact (Complex.continuous_ofReal.comp (h1.continuous.comp hφc)).add
    ((Complex.continuous_ofReal.comp (h2.continuous.comp hφc)).mul continuous_const)

lemma Ytr_diff {G : AHField} (hG : G.Regular) : Differentiable ℝ (Ytr G) := by
  obtain ⟨h1, h2, -, -⟩ := hG
  intro x
  have d1 : Differentiable ℝ G.y₁ := h1.differentiable (by norm_num)
  have d2 : Differentiable ℝ G.y₂ := h2.differentiable (by norm_num)
  have := ((comp_hasFDeriv d1 x).add ((comp_hasFDeriv d2 x).mul_const Complex.I)).differentiableAt
  have e : Ytr G = (fun y => (G.y₁ (φ y) : ℂ)) + fun y => (G.y₂ (φ y) : ℂ) * Complex.I := by
    funext y; simp [Ytr]
  rw [e]; exact this

lemma covD_cont {G : AHField} (hG : G.Regular) (i : Fin 2) :
    Continuous (covD (Ytr G) (atr G) i) := by
  obtain ⟨c1, c2, c3, c4, -, -⟩ := AHField.continuous_parts G hG
  have hφc : Continuous (φ : R2 → ℝ × ℝ) := by rw [φ_eq]; exact φL.continuous
  have e := fun x => covD_tr G hG x
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [show covD (Ytr G) (atr G) 0 = fun x => (G.D1r (φ x) : ℂ) + (G.D1i (φ x) : ℂ) * Complex.I from
      funext fun x => (e x).1]
    exact (Complex.continuous_ofReal.comp (c1.comp hφc)).add
      ((Complex.continuous_ofReal.comp (c2.comp hφc)).mul continuous_const)
  · simp only [Fin.mk_one]
    rw [show covD (Ytr G) (atr G) 1 = fun x => (G.D2r (φ x) : ℂ) + (G.D2i (φ x) : ℂ) * Complex.I from
      funext fun x => (e x).2]
    exact (Complex.continuous_ofReal.comp (c3.comp hφc)).add
      ((Complex.continuous_ofReal.comp (c4.comp hφc)).mul continuous_const)

lemma covD_comp_cont {G : AHField} (hG : G.Regular) {ψ : R2 → ℝ} (hψ : ContDiff ℝ 1 ψ) (L s : ℝ)
    (i : Fin 2) : Continuous (covD (compField ψ L s (Ytr G)) (atr G) i) := by
  set f : R2 → ℝ := fun y => 1 + s * profileL ψ L y
  have hf : ContDiff ℝ 1 f := contDiff_const.add (contDiff_const.mul
    (hψ.comp (contDiff_const_smul L⁻¹)))
  have e : covD (compField ψ L s (Ytr G)) (atr G) i =
      fun x => (f x : ℂ) * covD (Ytr G) (atr G) i x +
        (fderiv ℝ f x (EuclideanSpace.single i 1) : ℂ) * Ytr G x := by
    funext x
    exact covD_real_mul (Ytr G) (atr G) f i x (Ytr_diff hG x) (hf.differentiable (by norm_num) x)
  rw [e]
  have hfd : Continuous fun x => fderiv ℝ f x (EuclideanSpace.single i 1) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact ((Complex.continuous_ofReal.comp hf.continuous).mul (covD_cont hG i)).add
    ((Complex.continuous_ofReal.comp hfd).mul (Ytr_cont hG))

lemma pow_mul_exp_neg (k : ℝ) (hk : 0 < k) (n : ℕ) :
    Tendsto (fun L : ℝ => L ^ n * Real.exp (-k * L)) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.const_mul_atTop hk)
  have h2 := h.const_mul ((k ^ n)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr (fun L => ?_)
  simp only [Function.comp, id]
  rw [mul_pow, neg_mul]; field_simp

/-- **Fixed-norm recovery cost for the critical vortex** (Thm 4.34), with every hypothesis of
`recovery_cost` derived for the physical vortex `Y_* = vΦ(cx)` transported to the Euclidean plane. -/
theorem vortex_recovery_cost (hJS : JaffeTaubesSubunit) (hJD : JaffeTaubesDecay) (P : CriticalData)
    (F : AHField) (hs : F.Smooth) (hE : F.FiniteEnergy) (hB : F.BogomolnyPlus) (n : ℤ) (hn : 0 < n)
    (hq : F.FluxQuantized n) (ψ : R2 → ℝ) (hψ : ContDiff ℝ 1 ψ)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hψ0 : ∀ z, 0 ≤ ψ z) (hψne : ∃ z, ψ z ≠ 0) :
    let G := scale P.c P.v F
    let Y := Ytr G
    let d := fun L : ℝ => ∫ x in Metric.ball (0 : R2) (3 * L), (P.v ^ 2 - ‖Y x‖ ^ 2)
    let m₁ := fun L : ℝ => ∫ x in Metric.ball (0 : R2) (3 * L), profileL ψ L x ^ 1 * ‖Y x‖ ^ 2
    let m₂ := fun L : ℝ => ∫ x in Metric.ball (0 : R2) (3 * L), profileL ψ L x ^ 2 * ‖Y x‖ ^ 2
    let sL := fun L : ℝ => compensator (d L) (m₁ L) (m₂ L)
    Tendsto (fun L => L ^ 2 * ((∫ x in Metric.ball (0 : R2) (3 * L),
        ahDensity P.K P.κ P.c₄ P.v (Btr G) (atr G) (compField ψ L (sL L) Y) x) -
        ∫ x in Metric.ball (0 : R2) (3 * L), ahDensity P.K P.κ P.c₄ P.v (Btr G) (atr G) Y x)) atTop
      (𝓝 (P.c₄ * (4 * Real.pi * n * P.K / P.κ) ^ 2 * (∫ z, ψ z ^ 2) / (∫ z, ψ z ^ 1) ^ 2)) := by
  intro G Y d m₁ m₂ sL
  have hr := hs.regular
  have hGs : G.Smooth := P.smooth_scale hs
  have hGr := hGs.regular
  have hGE : Integrable (P.density G) := (P.integrable_scale_iff hr).mpr hE
  have hGB : P.BogomolnyPlus G := (P.bogomolny_scale hr).mpr hB
  have hv := P.hv; have hc := P.hc
  have hφc : Continuous (φ : R2 → ℝ × ℝ) := by rw [φ_eq]; exact φL.continuous
  -- the profile bounds
  have hcs : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall (0 : R2) 2)
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (by simpa using (hsupp h).2)))
  obtain ⟨Mψ, hMψ⟩ := hψ.continuous.bounded_above_of_compact_support hcs
  obtain ⟨Cψ, hCψ⟩ := (hψ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  -- the amplitude bound
  have hlt : ∀ x : R2, ‖Y x‖ ^ 2 < P.v ^ 2 := by
    intro x
    show ‖Ytr G x‖ ^ 2 < _
    rw [Ytr_normsq]
    exact QEG.PaperIV.VortexEnergy.norm_below hJS P F hs hE hB n hn.ne' hq (φ x)
  -- the deficit
  have hdefE : ∀ y, P.v ^ 2 - G.q y = P.v ^ 2 * (2 * F.B (P.c • y)) := by
    intro y
    have e6 : G.q y = P.v ^ 2 * F.q (P.c • y) := by
      simp only [G, AHField.q, scale]; ring
    have := (hB (P.c • y)).2.2
    rw [e6, this]; ring
  have hdefI : Integrable (fun y => P.v ^ 2 - G.q y) := by
    simp_rw [hdefE]
    exact ((integrable_comp_smul_E2 hq.1 hc.ne').const_mul 2).const_mul _
  have eY : (fun x : R2 => P.v ^ 2 - ‖Y x‖ ^ 2) = fun x => (fun y => P.v ^ 2 - G.q y) (φ x) := by
    funext x; simp only [Y, Ytr_normsq]
  have hdef : Integrable (fun x : R2 => P.v ^ 2 - ‖Y x‖ ^ 2) := by
    rw [eY]; exact (tr_integrable (f := fun y => P.v ^ 2 - G.q y)).mpr hdefI
  have hMval : ∫ x : R2, (P.v ^ 2 - ‖Y x‖ ^ 2) = 4 * Real.pi * n * P.K / P.κ := by
    rw [eY, tr_integral (fun y => P.v ^ 2 - G.q y)]
    exact QEG.PaperIV.LimitingFlux.total_deficit P F hB n hq
  have hM : 0 < ∫ x : R2, (P.v ^ 2 - ‖Y x‖ ^ 2) := by
    rw [hMval]; have := P.hK; have := P.hκ
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  -- the decay
  obtain ⟨C, hC0, hCd⟩ := tr_decay hJD P hGs hGE hGB
  set k := P.c / (2 * Real.sqrt 2)
  have hk : 0 < k := by positivity
  -- continuity of the densities
  have hB' : Continuous (Btr G) := (AHField.continuous_parts G hGr).2.2.2.2.1.comp hφc
  have hdens : ∀ Z : R2 → ℂ, Continuous Z → (∀ i, Continuous (covD Z (atr G) i)) →
      Continuous (ahDensity P.K P.κ P.c₄ P.v (Btr G) (atr G) Z) := by
    intro Z hZ hD
    unfold ahDensity
    exact ((continuous_const.mul (hB'.pow 2)).add (continuous_const.mul
      (((hD 0).norm.pow 2).add ((hD 1).norm.pow 2)))).add
      (continuous_const.mul ((hZ.norm.pow 2).sub continuous_const |>.pow 2))
  have io : ∀ {f : R2 → ℝ}, Continuous f → ∀ L, IntegrableOn f (Metric.ball 0 (3 * L)) :=
    fun hf L => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (3 * L))).mono_set
      Metric.ball_subset_closedBall
  have hcompc : ∀ L s, Continuous (compField ψ L s Y) := by
    intro L s
    exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul
      (hψ.continuous.comp (continuous_const_smul L⁻¹))))).mul (Ytr_cont hGr)
  have := recovery_cost P.K P.κ P.c₄ P.v (Btr G) (atr G) Y ψ Mψ Cψ (P.v ^ 2)
    (fun L => P.v ^ 2 * C * Real.exp (-k * L)) (fun L => P.v * P.c * C * Real.exp (-k * L))
    hv (by have := P.hK; have := P.hκ; have := P.hcrit; nlinarith [sq_nonneg P.κ]) P.hκ.le
    hsupp (Ytr_diff hGr) (hψ.differentiable (by norm_num)) hψ0
    (fun z => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMψ z)) hCψ hψne
    (fun x => (hlt x).le) (fun L => by positivity) (fun L => by positivity)
    (fun L hL x hx => hCd L hL x hx)
    (by
      have := (pow_mul_exp_neg k hk 2).const_mul (P.v ^ 2 * C)
      rw [mul_zero] at this
      exact this.congr (fun L => by ring))
    (by
      have := (pow_mul_exp_neg k hk 1).const_mul (P.v * P.c * C)
      rw [mul_zero] at this
      exact this.congr (fun L => by ring))
    hdef hM
    (fun L hL s => ⟨io (hdens Y (Ytr_cont hGr) (covD_cont hGr)) L,
      io (hdens _ (hcompc L s) (covD_comp_cont hGr hψ L s)) L⟩)
  rw [hMval] at this
  exact this

/-- **Positivity of the compensator data and the unique positive root** (Thm 4.34, first
assertion), for the physical vortex in the Euclidean model. -/
theorem vortex_compensator (hJS : JaffeTaubesSubunit) (hZF : JaffeTaubesZerosFinite) (P : CriticalData)
    (F : AHField) (hs : F.Smooth) (hE : F.FiniteEnergy) (hB : F.BogomolnyPlus) (n : ℤ) (hn : 0 < n)
    (hq : F.FluxQuantized n) (ψ : R2 → ℝ) (hψc : Continuous ψ)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hψ0 : ∀ z, 0 ≤ ψ z) (hψne : ∃ z, ψ z ≠ 0)
    (L : ℝ) (hL : 0 < L) :
    let Y := Ytr (scale P.c P.v F)
    let d := ∫ x in Metric.ball (0 : R2) (3 * L), (P.v ^ 2 - ‖Y x‖ ^ 2)
    let m₁ := ∫ x in Metric.ball (0 : R2) (3 * L), profileL ψ L x * ‖Y x‖ ^ 2
    let m₂ := ∫ x in Metric.ball (0 : R2) (3 * L), profileL ψ L x ^ 2 * ‖Y x‖ ^ 2
    0 < d ∧ 0 < m₁ ∧ 0 < m₂ ∧ 0 < compensator d m₁ m₂ ∧
      (∫ x in Metric.ball (0 : R2) (3 * L), ‖compField ψ L (compensator d m₁ m₂) Y x‖ ^ 2) =
        P.v ^ 2 * volume.real (Metric.ball (0 : R2) (3 * L)) ∧
      ∀ s, 0 < s → (∫ x in Metric.ball (0 : R2) (3 * L), ‖compField ψ L s Y x‖ ^ 2) =
        P.v ^ 2 * volume.real (Metric.ball (0 : R2) (3 * L)) → s = compensator d m₁ m₂ := by
  intro Y d m₁ m₂
  set G := scale P.c P.v F
  have hr := hs.regular
  have hGr := (P.smooth_scale hs).regular
  have hv := P.hv; have hc := P.hc
  have hYc : Continuous Y := Ytr_cont hGr
  have hφc : Continuous (φ : R2 → ℝ × ℝ) := by rw [φ_eq]; exact φL.continuous
  have hlt : ∀ x : R2, ‖Y x‖ ^ 2 < P.v ^ 2 := by
    intro x; show ‖Ytr G x‖ ^ 2 < _; rw [Ytr_normsq]
    exact QEG.PaperIV.VortexEnergy.norm_below hJS P F hs hE hB n hn.ne' hq (φ x)
  set Ω := Metric.ball (0 : R2) (3 * L)
  have hΩpos : 0 < volume Ω := Metric.measure_ball_pos _ _ (by positivity)
  have hΩfin : volume Ω ≠ ⊤ := measure_ball_lt_top.ne
  have io : ∀ {f : R2 → ℝ}, Continuous f → IntegrableOn f Ω :=
    fun hf => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (3 * L))).mono_set
      Metric.ball_subset_closedBall
  -- d > 0
  have hd : 0 < d := by
    have hw : IntegrableOn (fun x => ‖Y x‖ ^ 2) Ω := io (hYc.norm.pow 2)
    have := QEG.PaperIV.VortexSpectrum.mean_below volume hlt hw hΩfin hΩpos
    show 0 < ∫ x in Ω, (P.v ^ 2 - ‖Y x‖ ^ 2)
    rw [integral_sub (integrableOn_const hΩfin) hw, setIntegral_const, smul_eq_mul, Measure.real]
    linarith
  -- the zero set is finite
  have hfin : {x : R2 | Y x = 0}.Finite := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hF0 := hZF F hs hE hB (by rw [hq.2.2.2]; positivity)
    have hinj : Function.Injective (fun x : R2 => P.c • φ x) := by
      intro x y h
      have := smul_right_injective _ hc.ne' h
      exact φ.injective this
    refine (hF0.preimage hinj.injOn).subset (fun x hx => ?_)
    have h0 : ‖Y x‖ ^ 2 = 0 := by simp [show Y x = 0 from hx]
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have : ‖Ytr G x‖ ^ 2 = P.v ^ 2 * F.q (P.c • φ x) := by
      rw [Ytr_normsq]; simp only [G, AHField.q, scale]; ring
    have hv2 : P.v ^ 2 ≠ 0 := by positivity
    have := this.symm.trans h0
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hv2
    · exact h
  -- m₁, m₂ > 0
  have hm : ∀ k : ℕ, 0 < k → 0 < ∫ x in Ω, profileL ψ L x ^ k * ‖Y x‖ ^ 2 := by
    intro k hk
    have hψL : Continuous (profileL ψ L) := hψc.comp (continuous_const_smul L⁻¹)
    set f := fun x => profileL ψ L x ^ k * ‖Y x‖ ^ 2
    have hfc : Continuous f := (hψL.pow k).mul (hYc.norm.pow 2)
    have hf0 : ∀ x, 0 ≤ f x := fun x => mul_nonneg (pow_nonneg (hψ0 _) _) (sq_nonneg _)
    rw [integral_pos_iff_support_of_nonneg hf0 (io hfc), Measure.restrict_apply' measurableSet_ball]
    set U := {x : R2 | profileL ψ L x ≠ 0}
    have hUo : IsOpen U := isOpen_ne_fun hψL continuous_const
    obtain ⟨z0, hz0⟩ := hψne
    have hUne : U.Nonempty := ⟨L • z0, by
      show ψ (L⁻¹ • L • z0) ≠ 0; rwa [smul_smul, inv_mul_cancel₀ hL.ne', one_smul]⟩
    have hUpos : 0 < volume U := hUo.measure_pos volume hUne
    have hsub : U \ {x | Y x = 0} ⊆ Function.support f ∩ Ω := by
      rintro x ⟨hxU, hxZ⟩
      refine ⟨?_, ?_⟩
      · simp only [Function.mem_support, f]
        exact mul_ne_zero (pow_ne_zero _ hxU) (by
          have : Y x ≠ 0 := hxZ
          positivity)
      · have := (QEG.PaperIV.Recovery.profileL_zero_outside ψ L hL hsupp x)
        by_contra hxΩ
        apply hxU
        refine (this (fun h => hxΩ ?_)).1
        simp only [Ω, Metric.mem_ball, dist_zero_right]; linarith [h.2]
    have : volume (U \ {x | Y x = 0}) = volume U := measure_sdiff_null (hfin.measure_zero volume)
    exact lt_of_lt_of_le (this ▸ hUpos) (measure_mono hsub)
  have hm1 : 0 < m₁ := by simpa using hm 1 one_pos
  have hm2 : 0 < m₂ := hm 2 two_pos
  obtain ⟨hs0, hroot, huniq⟩ := compensator_root d m₁ m₂ hd hm1 hm2
  have hnc := fun s => norm_condition Y ψ L s P.v hYc hψc
  refine ⟨hd, hm1, hm2, hs0, (hnc _).mpr hroot, fun s hs hs' => huniq s hs ((hnc s).mp hs')⟩

end QEG.PaperIV.RecoveryBridge
