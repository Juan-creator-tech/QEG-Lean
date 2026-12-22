module

public import QEG.PaperI.EHInvariant
public import QEG.PaperI.EHSpace
public import QEG.PaperI.Superposition

/-!
# Paper I, consistency: the action on the configuration space

`act h = ∫ 𝓛(G, ∂G)` for the comparison `G = mat h` of a configuration, on the open cone `RegS` of the configurations
nondegenerate at every point. It is smooth there (`act_contDiffOn`), invariant under the relabellings (`act_natural`), of
degree one under a common dilation in `D = 4` (`act_dil`), and stationary at the constant comparisons
(`act_stationary`).
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.TT QEG.PaperI.Symbol Hann QEG.FPGeneral Witness Density BoundedContinuousFunction Set MeasureTheory QEG.Connection

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- the comparison of a tensor: its real symmetric part -/
noncomputable def mat (v : Comp n) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of fun a b => ((v (eP (a, b))).re + (v (eP (b, a))).re) / 2

theorem mat_symm (v : Comp n) : (mat v)ᵀ = mat v := by ext a b; simp [mat, add_comm]
theorem mat_smul (c : ℝ) (v : Comp n) : mat (c • v) = c • mat v := by ext a b; simp [mat]; ring
theorem mat_zero : mat (0 : Comp n) = 0 := by ext a b; simp [mat]
theorem mat_vecF (H : (W n) → Matrix (Idx n) (Idx n) ℝ) (x) (hs : (H x)ᵀ = H x) : mat (vecF H x) = H x := by
  ext a b
  have : H x b a = H x a b := congrFun (congrFun hs a) b
  simp [mat, vecF, this]

theorem mat_apply_cd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : WithTop ℕ∞} {f : X → Comp n} {x : X}
    (hf : ContDiffAt ℝ k f x) (a b) : ContDiffAt ℝ k (fun y => mat (f y) a b) x := by
  have h : ∀ i, ContDiffAt ℝ k (fun y => (f y i).re) x := fun i =>
    Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.1 hf i)
  exact ((h _).add (h _)).div_const 2

/-- the comparison of a pulled-back tensor -/
theorem mat_pull (B : Matrix (Idx n) (Idx n) ℝ) (v : Comp n) : mat (Pt B *ᵥ v) = Bᵀ * mat v * B := by
  have e : ∀ a b, ((Pt B *ᵥ v) (eP (a, b))).re = ∑ p, ∑ q, B p a * B q b * (v (eP (p, q))).re := fun a b => by
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Pt, tmat, Complex.re_ofReal_mul]
    rw [← Equiv.sum_comp eP, Fintype.sum_prod_type]
    simp
  ext a b
  simp only [mat, Matrix.of_apply, e, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun p q => B p b * B q a * _), ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_comm (γ := Idx n)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- the density on jets -/
noncomputable def Fj (e : Jet n) : ℝ := Ld (mat e.1) fun μ => mat (e.2 μ)

/-- the nondegenerate jets -/
def Uj (n : ℕ) : Set (Jet n) := {e | (mat e.1).det ≠ 0}

theorem mat_cont : Continuous fun v : Comp n => (mat v).det := by
  have h : ContDiff ℝ 0 fun v : Comp n => (mat v).det := contDiff_iff_contDiffAt.2 fun x => cd_det fun a b => mat_apply_cd contDiffAt_id a b
  exact h.continuous

theorem Uj_open : IsOpen (Uj n) := isOpen_ne_fun (mat_cont.comp continuous_fst) continuous_const

theorem Fj_contDiffOn (k : WithTop ℕ∞) : ContDiffOn ℝ k (Fj (n := n)) (Uj n) := fun e he =>
  (cd_Ld (fun a b => mat_apply_cd contDiffAt_fst a b) he fun μ a b =>
    mat_apply_cd ((contDiffAt_pi.1 contDiffAt_snd μ)) a b).contDiffWithinAt

/-- the field of comparisons of a configuration -/
noncomputable def cmp (h : Cf n) : (W n) → Matrix (Idx n) (Idx n) ℝ := fun x => mat (h.fld x)

/-- **The regular locus**: nondegenerate at every point. -/
def RegS (n : ℕ) : Set (Cf n) := {h | ∀ x, (cmp h x).det ≠ 0}

theorem jt_mem {h : Cf n} (hh : h ∈ RegS n) (x : W n) : jt h.fld x ∈ Uj n := hh x

theorem reg_eq : RegS n = JtL ⁻¹' Dom (W n) (Uj n) := by
  ext h
  constructor
  · intro hh
    obtain ⟨v, hv⟩ := id h.mem
    let K := tsupport (fun x => h.fld x - v) ∪ ⋃ μ, tsupport (dfield h.fld μ)
    have hK : IsCompact K := hv.2.isCompact.union (isCompact_iUnion fun μ => (dfield_mem h.mem μ).2.isCompact)
    refine ⟨jt h.fld '' K ∪ range (fun x => jt h.fld x) ∩ {((v, 0) : Jet n)}, ?_, ?_, fun x => ?_⟩
    · exact (hK.image (jt_cont h.mem)).union ((finite_singleton _).inter_of_right _).isCompact
    · rintro _ (⟨x, -, rfl⟩ | ⟨⟨x, rfl⟩, -⟩) <;> exact jt_mem hh x
    · by_cases hx : x ∈ K
      · exact Or.inl ⟨x, hx, rfl⟩
      · right
        refine ⟨⟨x, rfl⟩, ?_⟩
        simp only [K, mem_union, mem_iUnion, not_or, not_exists] at hx
        have h1 := image_eq_zero_of_notMem_tsupport (f := fun x => h.fld x - v) hx.1
        refine Prod.ext (sub_eq_zero.1 h1) (funext fun μ => ?_)
        show wt x • dfield h.fld μ x = 0
        rw [image_eq_zero_of_notMem_tsupport (hx.2 μ), smul_zero]
  · rintro ⟨K, -, hKU, hK⟩ x
    exact hKU (hK x)

theorem reg_open : IsOpen (RegS n) := by
  rw [reg_eq]; exact (dom_open Uj_open).preimage JtL.continuous

/-- the integral against the inverse square of the weight -/
theorem wt_int : Integrable fun x : W n => (wt x ^ 2)⁻¹ := by
  have h := integrable_one_add_norm (E := W n) (μ := volume) (r := 2 * (n + 2)) (by simp; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  show (1 + ‖x‖) ^ (-(2 * ((n : ℝ) + 2))) = (((1 + ‖x‖) ^ (n + 2)) ^ 2)⁻¹
  have h0 : 0 ≤ 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg h0, ← pow_mul, ← Real.rpow_natCast]
  congr 2; push_cast; ring

theorem int_mul (f : (W n) →ᵇ ℝ) : Integrable fun x => (wt x ^ 2)⁻¹ * f x :=
  (wt_int.bdd_mul f.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)).congr
    (Filter.Eventually.of_forall fun x => mul_comm _ _)

noncomputable def intW : ((W n) →ᵇ ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
  { toFun := fun f => ∫ x, (wt x ^ 2)⁻¹ * f x
    map_add' := fun f g => by
      rw [← integral_add (int_mul f) (int_mul g)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_add _ _ _)
    map_smul' := fun c f => by
      rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show _ * (c * f x) = c * _
      ring } (∫ x : W n, (wt x ^ 2)⁻¹) fun f => by
    refine (norm_integral_le_of_norm_le (wt_int.mul_const ‖f‖) (Filter.Eventually.of_forall fun x => ?_)).trans (integral_mul_const _ _).le
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (inv_nonneg.2 (sq_nonneg _))

theorem intW_apply (f : (W n) →ᵇ ℝ) : intW f = ∫ x, (wt x ^ 2)⁻¹ * f x := rfl

/-- **The action.** -/
noncomputable def act (h : Cf n) : ℝ := ∫ x, Ld (cmp h x) fun μ => mat (dfield h.fld μ x)

theorem Fj_jt (h : Fld n) (x : W n) : (wt x ^ 2)⁻¹ * Fj (jt h x) = Ld (mat (h x)) fun μ => mat (dfield h μ x) := by
  have e : Fj (jt h x) = Ld (mat (h x)) fun μ => wt x • mat (dfield h μ x) := by
    simp only [Fj, jt, mat_smul]
  rw [e, Ld_smul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (wt_pos x).ne'), one_mul]

theorem act_eq {h : Cf n} (hh : h ∈ RegS n) : act h = intW (nem (Uj n) Fj (JtL h)) := by
  rw [intW_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show Ld _ _ = _ * _
  rw [nem_apply Uj_open (Fj_contDiffOn 0).continuousOn (by rw [reg_eq] at hh; exact hh), JtL_apply, Fj_jt]; rfl

/-- the action is smooth on the regular locus -/
theorem act_contDiffOn (m : ℕ) : ContDiffOn ℝ m (act (n := n)) (RegS n) := by
  have h1 : ContDiffOn ℝ m (fun h : Cf n => intW (nem (Uj n) Fj (JtL h))) (RegS n) :=
    intW.contDiff.comp_contDiffOn ((nem_contDiffOn Uj_open m (Fj_contDiffOn m)).comp JtL.contDiff.contDiffOn
      (by rw [reg_eq]; exact fun _ h => h))
  exact h1.congr fun h hh => act_eq hh

/-! ### dilations -/

theorem reg_cone {s : ℝ} (hs : 0 < s) {h : Cf n} (hh : h ∈ RegS n) : s • h ∈ RegS n := fun x => by
  have : cmp (s • h) x = s • cmp h x := mat_smul s _
  rw [this, det_smul]; exact mul_ne_zero (pow_ne_zero _ hs.ne') (hh x)

/-- in `D = 4` the action has degree one -/
theorem act_dil {s : ℝ} (hs : 0 < s) {h : Cf 2} (hh : h ∈ RegS 2) : act (s • h) = s * act h := by
  rw [act, act, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e1 : cmp (s • h) x = s • cmp h x := mat_smul s _
  have e2 : (fun μ => mat (dfield (s • h).fld μ x)) = fun μ => s • mat (dfield h.fld μ x) := funext fun μ => by
    rw [Cf.fld_smul, dfield_smul h.diff, mat_smul]
  show Ld (cmp (s • h) x) (fun μ => mat (dfield (s • h).fld μ x)) = s * _
  rw [e1, e2, Ld_dil hs _ (hh x)]
  congr 1
  have : Fintype.card (Idx 2) = 4 := by simp
  rw [this, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]; field_simp

/-! ### relabellings -/

theorem cmp_symm (h : Cf n) (x) : (cmp h x)ᵀ = cmp h x := mat_symm _

theorem metric_cmp {h : Cf n} (hh : h ∈ RegS n) : MetricField (toPi (cmp h)) :=
  ⟨fun a b => contDiff_iff_contDiffAt.2 fun y => mat_apply_cd (((smooth_of_mem h.mem).comp (eW n).symm.contDiff).contDiffAt) a b,
    fun _ => cmp_symm h _, fun _ => hh _⟩

theorem constOff_cmp (h : Cf n) : ConstOff (toPi (cmp h)) := by
  obtain ⟨v, hv⟩ := id h.mem
  refine ⟨eW n '' tsupport (fun x => h.fld x - v), mat v, hv.2.isCompact.image (eW n).continuous, fun y hy => ?_⟩
  have h1 : (eW n).symm y ∉ tsupport (fun x => h.fld x - v) := fun h => hy ⟨_, h, (eW n).apply_symm_apply y⟩
  show mat (h.fld _) = _
  rw [sub_eq_zero.1 (image_eq_zero_of_notMem_tsupport (f := fun x => h.fld x - v) h1)]

theorem dG_cmp (h : Cf n) (y : Idx n → ℝ) (μ : Idx n) : dG (toPi (cmp h)) y μ = mat (dfield h.fld μ ((eW n).symm y)) := by
  have hd : ∀ i, HasFDerivAt (fun y => (h.fld ((eW n).symm y) i).re) (Complex.reCLM.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp
      ((fderiv ℝ h.fld ((eW n).symm y)).comp ((eW n).symm : (Idx n → ℝ) →L[ℝ] (W n))))) y := fun i =>
    Complex.reCLM.hasFDerivAt.comp y ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).hasFDerivAt.comp y
      ((h.diff _).hasFDerivAt.comp y (eW n).symm.hasFDerivAt))
  ext a b
  have h1 : HasFDerivAt (fun y => toPi (cmp h) y a b) _ y := ((hd (eP (a, b))).add (hd (eP (b, a)))).mul_const (1 / 2 : ℝ) |>.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => by
      show ((h.fld ((eW n).symm y) (eP (a, b))).re + (h.fld ((eW n).symm y) (eP (b, a))).re) / 2 =
        ((h.fld ((eW n).symm y) (eP (a, b))).re + (h.fld ((eW n).symm y) (eP (b, a))).re) * (1 / 2)
      ring)
  have h2 : (eW n).symm (Pi.single μ 1) = EuclideanSpace.single μ (1 : ℝ) := rfl
  simp only [dG, Matrix.of_apply, Connection.pd, h1.fderiv]
  simp [mat, dfield]; ring

theorem act_pi (h : Cf n) : act h = ∫ y, Ld (toPi (cmp h) y) (dG (toPi (cmp h)) y) := by
  have hm := (PiLp.volume_preserving_ofLp (Idx n)).symm (MeasurableEquiv.toLp 2 (Idx n → ℝ)).symm
  have h1 := hm.integral_comp (MeasurableEquiv.measurableEmbedding _) fun x => Ld (cmp h x) fun μ => mat (dfield h.fld μ x)
  rw [act, ← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show _ = Ld (toPi (cmp h) y) fun μ => dG (toPi (cmp h)) y μ
  simp only [dG_cmp]; rfl

theorem cmp_pull {φ : (W n) → (W n)} (h : Cf n) (hm : pullT φ h.fld ∈ ChartField n) (x) :
    cmp (Cf.mk _ hm) x = (jacW φ x)ᵀ * cmp h (φ x) * jacW φ x := mat_pull _ _

theorem reg_pull {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) {h : Cf n} (hh : h ∈ RegS n) (hm : pullT φ h.fld ∈ ChartField n) :
    Cf.mk _ hm ∈ RegS n := fun x => by
  rw [cmp_pull, det_mul, det_mul, det_transpose]
  exact mul_ne_zero (mul_ne_zero (jacW_det_ne hd x) (hh _)) (jacW_det_ne hd x)

/-- **The action is invariant under the relabellings.** -/
theorem act_natural (hCN : Cited.CurvatureNatural) {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) {h : Cf n} (hh : h ∈ RegS n)
    (hm : pullT φ h.fld ∈ ChartField n) : act (Cf.mk _ hm) = act h := by
  rw [act_pi, act_pi]
  refine action_natural hCN (φ := mapPi φ) (metric_cmp (reg_pull hd hh hm)) (metric_cmp hh) ?_ (constOff_cmp _) (constOff_cmp _)
  obtain ⟨hφ, hψ, hφψ, hψφ⟩ := hd
  refine ⟨(eW n).contDiff.comp (hφ.comp (eW n).symm.contDiff),
    ⟨mapPi ψ, (eW n).contDiff.comp (hψ.comp (eW n).symm.contDiff), fun y => ?_, fun y => ?_⟩, fun y => ?_⟩
  · simp only [mapPi, ContinuousLinearEquiv.symm_apply_apply, hφψ, ContinuousLinearEquiv.apply_symm_apply]
  · simp only [mapPi, ContinuousLinearEquiv.symm_apply_apply, hψφ, ContinuousLinearEquiv.apply_symm_apply]
  · rw [jac_mapPi (hφ.differentiable (by simp) _)]
    simp only [toPi, mapPi, ContinuousLinearEquiv.symm_apply_apply]
    exact (cmp_pull h hm _).symm

/-! ### first and second derivatives at a constant comparison -/

/-- the derivative of the density vanishes on the jets without derivatives -/
theorem Fj_stat {v : Comp n} (hv : ((v, 0) : Jet n) ∈ Uj n) : fderiv ℝ (Fj (n := n)) (v, 0) = 0 := by
  have hd : HasFDerivAt (Fj (n := n)) (fderiv ℝ Fj (v, 0)) (v, 0) :=
    (((Fj_contDiffOn 1).contDiffAt (Uj_open.mem_nhds hv)).differentiableAt one_ne_zero).hasFDerivAt
  have line : ∀ e : Jet n, HasDerivAt (fun t : ℝ => Fj ((v, 0) + t • e)) (fderiv ℝ Fj (v, 0) e) 0 := fun e => by
    have h1 : HasDerivAt (fun t : ℝ => ((v, 0) : Jet n) + t • e) e 0 := by
      exact (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add _).congr_deriv (one_smul ℝ e)
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd h1 (by simp)
  refine ContinuousLinearMap.ext fun e => ?_
  have e1 : e = (e.1, 0) + (0, e.2) := by ext <;> simp
  rw [e1, map_add]
  have a1 : fderiv ℝ Fj ((v, 0) : Jet n) (e.1, 0) = 0 := (line (e.1, 0)).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => by
      show Ld _ _ = 0
      exact Ld_zero _ _ fun μ => by simp [mat_zero]))
  have a2 : fderiv ℝ Fj ((v, 0) : Jet n) (0, e.2) = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 * Fj ((v, e.2) : Jet n)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (Fj ((v, e.2) : Jet n))
    refine (line (0, e.2)).unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    show Ld (mat (v + t • (0 : Comp n))) (fun μ => mat ((0 : Idx n → Comp n) μ + t • e.2 μ)) = _
    simp only [smul_zero, add_zero, Pi.zero_apply, zero_add, mat_smul]
    exact Ld_smul _ _ _
  rw [a1, a2, add_zero]; rfl

/-- composition of a bilinear map with two linear ones -/
noncomputable def sandwich {A X Y C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup C] [NormedSpace ℝ C] (I : Y →L[ℝ] ℝ) (J : C →L[ℝ] X)
    (B : A →L[ℝ] X →L[ℝ] Y) : A →L[ℝ] C →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ C Y ℝ) I).comp (((ContinuousLinearMap.compL ℝ C X Y).flip J).comp B)

theorem sandwich_eq {A X Y C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup C] [NormedSpace ℝ C] (I : Y →L[ℝ] ℝ) (J : C →L[ℝ] X)
    (B : A →L[ℝ] X →L[ℝ] Y) (a : A) : sandwich I J B a = I.comp ((B a).comp J) := rfl

theorem sandwich_deriv {A X Y C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup C] [NormedSpace ℝ C] (I : Y →L[ℝ] ℝ) (J : C →L[ℝ] X)
    (B : A →L[ℝ] X →L[ℝ] Y) {N : C → A} {N' : C →L[ℝ] A} {h : C} (hN : HasFDerivAt N N' h) (a b : C) {E : C → C →L[ℝ] ℝ}
    (hE : ∀ᶠ k in nhds h, E k = I.comp ((B (N k)).comp J)) : fderiv ℝ E h a b = I (B (N' a) (J b)) := by
  have h1 : HasFDerivAt (fun k => sandwich I J B (N k)) ((sandwich I J B).comp N') h := (sandwich I J B).hasFDerivAt.comp h hN
  rw [(h1.congr_of_eventuallyEq hE).fderiv]; rfl

theorem act_hasFDerivAt {h : Cf n} (hh : h ∈ RegS n) : HasFDerivAt (act (n := n)) (intW.comp ((app (nem (Uj n) (fderiv ℝ Fj) (JtL h))).comp JtL)) h := by
  have hD : JtL h ∈ Dom (W n) (Uj n) := by rw [reg_eq] at hh; exact hh
  have h1 : HasFDerivAt (fun h : Cf n => intW (nem (Uj n) Fj (JtL h))) _ h :=
    intW.hasFDerivAt.comp h ((nem_hasFDerivAt Uj_open (Fj_contDiffOn 1) hD).comp h JtL.hasFDerivAt)
  exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem (reg_open.mem_nhds hh) fun k hk => act_eq hk)

/-- **Constant comparisons are stationary.** -/
theorem act_stationary {h : Cf n} (hh : h ∈ RegS n) (v : Comp n) (hv : h.fld = fun _ => v) : fderiv ℝ (act (n := n)) h = 0 := by
  rw [(act_hasFDerivAt hh).fderiv]
  have hj : ∀ x, jt h.fld x = (v, 0) := fun x => by
    refine Prod.ext (congrFun hv x) (funext fun μ => ?_)
    show wt x • dfield h.fld μ x = 0
    rw [hv]; simp [dfield]
  have hD : JtL h ∈ Dom (W n) (Uj n) := by rw [reg_eq] at hh; exact hh
  refine ContinuousLinearMap.ext fun k => ?_
  show intW (app (nem (Uj n) (fderiv ℝ Fj) (JtL h)) (JtL k)) = 0
  rw [intW_apply]
  simp only [app_apply]
  have : ∀ x, nem (Uj n) (fderiv ℝ Fj) (JtL h) x = 0 := fun x => by
    rw [nem_apply Uj_open ((Fj_contDiffOn 1).continuousOn_fderiv_of_isOpen Uj_open le_rfl) hD, JtL_apply, hj,
      Fj_stat (by rw [← hj x]; exact jt_mem hh x)]
  simp [this]

/-- the second derivative of the density, on pairs of derivatives -/
noncomputable def bet (v : Comp n) (p q : Idx n → Comp n) : ℝ := fderiv ℝ (fderiv ℝ (Fj (n := n))) (v, 0) (0, p) (0, q)

theorem Fj_hess {v : Comp n} (hv : ((v, 0) : Jet n) ∈ Uj n) (a b : Jet n) :
    fderiv ℝ (fderiv ℝ (Fj (n := n))) (v, 0) a b = bet v a.2 b.2 := by
  have hc : ContDiffAt ℝ 2 (Fj (n := n)) (v, 0) := (Fj_contDiffOn 2).contDiffAt (Uj_open.mem_nhds hv)
  have hd : HasFDerivAt (fderiv ℝ (Fj (n := n))) (fderiv ℝ (fderiv ℝ Fj) (v, 0)) (v, 0) :=
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hsy : IsSymmSndFDerivAt ℝ (Fj (n := n)) (v, 0) := hc.isSymmSndFDerivAt (by simp)
  have z : ∀ u : Comp n, fderiv ℝ (fderiv ℝ (Fj (n := n))) (v, 0) (u, 0) = 0 := fun u => by
    have h1 : HasDerivAt (fun t : ℝ => ((v, 0) : Jet n) + t • ((u, 0) : Jet n)) (u, 0) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const ((u, 0) : Jet n)).const_add _).congr_deriv (one_smul ℝ _)
    have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd h1 (by simp)
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : Jet n →L[ℝ] ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [h1.continuousAt.eventually_mem (Uj_open.mem_nhds (by simpa using hv))] with t ht
    have e : ((v, 0) : Jet n) + t • ((u, 0) : Jet n) = (v + t • u, 0) := by ext <;> simp
    show fderiv ℝ Fj (((v, 0) : Jet n) + t • ((u, 0) : Jet n)) = 0
    rw [e] at ht ⊢; exact Fj_stat ht
  have e : ∀ c : Jet n, c = (c.1, 0) + (0, c.2) := fun c => by ext <;> simp
  rw [e a, map_add, z, zero_add, e b, map_add, hsy (0, a.2) (b.1, 0), z]
  simp [bet]

/-- `bet v p p = 2 𝓛(v, p)` -/
theorem bet_diag {v : Comp n} (hv : ((v, 0) : Jet n) ∈ Uj n) (p : Idx n → Comp n) : bet v p p = 2 * Fj (v, p) := by
  have hc : ContDiffAt ℝ 2 (Fj (n := n)) (v, 0) := (Fj_contDiffOn 2).contDiffAt (Uj_open.mem_nhds hv)
  have hd : HasFDerivAt (fderiv ℝ (Fj (n := n))) (fderiv ℝ (fderiv ℝ Fj) (v, 0)) (v, 0) :=
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((v, 0) : Jet n) + t • ((0, p) : Jet n)) (0, p) t := fun t =>
    (((hasDerivAt_id t).smul_const ((0, p) : Jet n)).const_add _).congr_deriv (one_smul ℝ _)
  have hU : ∀ t : ℝ, ((v, 0) : Jet n) + t • ((0, p) : Jet n) ∈ Uj n := fun t => by
    show (mat (v + t • (0 : Comp n))).det ≠ 0
    rw [smul_zero, add_zero]; exact hv
  have h1 : ∀ t : ℝ, fderiv ℝ Fj (((v, 0) : Jet n) + t • ((0, p) : Jet n)) (0, p) = 2 * t * Fj (v, p) := fun t => by
    have h2 := (((Fj_contDiffOn 1).contDiffAt (Uj_open.mem_nhds (hU t))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hl t)
    have h3 : HasDerivAt (fun t : ℝ => t ^ 2 * Fj ((v, p) : Jet n)) (2 * t * Fj (v, p)) t := by
      simpa using ((hasDerivAt_id t).pow 2).mul_const (Fj ((v, p) : Jet n))
    refine h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    show Ld (mat (v + t • (0 : Comp n))) (fun μ => mat ((0 : Idx n → Comp n) μ + t • p μ)) = _
    simp only [smul_zero, add_zero, Pi.zero_apply, zero_add, mat_smul]
    exact Ld_smul _ _ _
  have h4 := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd (hl 0) (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) ((0, p) : Jet n))
  have h5 : HasDerivAt (fun t : ℝ => 2 * t * Fj ((v, p) : Jet n)) (2 * Fj (v, p)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (Fj ((v, p) : Jet n))
  have h6 := h4.unique (h5.congr_of_eventuallyEq (Filter.Eventually.of_forall h1))
  simpa [bet] using h6

theorem bet_smul (v : Comp n) (c : ℝ) (p q : Idx n → Comp n) : bet v (c • p) (c • q) = c ^ 2 * bet v p q := by
  have e : ∀ p : Idx n → Comp n, ((0, c • p) : Jet n) = c • ((0, p) : Jet n) := fun p => by ext <;> simp
  have h1 : ∀ (L : Jet n →L[ℝ] Jet n →L[ℝ] ℝ) (a b : Jet n), L (c • a) (c • b) = c ^ 2 * L a b := fun L a b => by
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  unfold bet
  rw [e, e]; exact h1 _ _ _

/-- **The Hessian of the action at a constant comparison** is a density in the first derivatives. -/
theorem act_hess {h : Cf n} (hh : h ∈ RegS n) (v : Comp n) (hv : h.fld = fun _ => v) (a b : Cf n) :
    fderiv ℝ (fderiv ℝ (act (n := n))) h a b = ∫ x, bet v (fun μ => dfield a.fld μ x) fun μ => dfield b.fld μ x := by
  have hj : ∀ x, jt h.fld x = (v, 0) := fun x => by
    refine Prod.ext (congrFun hv x) (funext fun μ => ?_)
    show wt x • dfield h.fld μ x = 0
    rw [hv]; simp [dfield]
  have hD : JtL h ∈ Dom (W n) (Uj n) := by rw [reg_eq] at hh; exact hh
  have hU : ((v, 0) : Jet n) ∈ Uj n := by
    have h0 := jt_mem hh 0; have h1 := congrArg (fun e : Jet n => (mat e.1).det ≠ 0) (hj 0); exact h1.mp h0
  have hf : ContDiffOn ℝ 1 (fderiv ℝ (Fj (n := n))) (Uj n) := (Fj_contDiffOn 2).fderiv_of_isOpen Uj_open (by norm_num)
  obtain ⟨N', hN', hNv⟩ : ∃ N' : Cf n →L[ℝ] ((W n) →ᵇ (Jet n →L[ℝ] ℝ)),
      HasFDerivAt (fun k : Cf n => nem (Uj n) (fderiv ℝ (Fj (n := n))) (JtL k)) N' h ∧
      ∀ a x, N' a x = nem (Uj n) (fderiv ℝ (fderiv ℝ Fj)) (JtL h) x (jt a.fld x) :=
    ⟨_, (nem_hasFDerivAt Uj_open hf hD).comp h JtL.hasFDerivAt, fun _ _ => rfl⟩
  have hE : ∀ᶠ k in nhds h, fderiv ℝ (act (n := n)) k = intW.comp ((app (nem (Uj n) (fderiv ℝ (Fj (n := n))) (JtL k))).comp JtL) :=
    Filter.eventually_of_mem (reg_open.mem_nhds hh) fun k hk => (act_hasFDerivAt hk).fderiv
  refine (sandwich_deriv (N := fun k : Cf n => nem (Uj n) (fderiv ℝ (Fj (n := n))) (JtL k)) (E := fderiv ℝ (act (n := n)))
    intW JtL app hN' a b hE).trans ((intW_apply _).trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have e0 : nem (Uj n) (fderiv ℝ (fderiv ℝ Fj)) (JtL h) x = fderiv ℝ (fderiv ℝ Fj) (v, 0) :=
    (nem_apply Uj_open (hf.continuousOn_fderiv_of_isOpen Uj_open le_rfl) hD x).trans (congrArg _ (hj x))
  have e1 : nem (Uj n) (fderiv ℝ (fderiv ℝ Fj)) (JtL h) x (jt a.fld x) (jt b.fld x) =
      bet v (jt a.fld x).2 (jt b.fld x).2 :=
    (congrArg (fun L : Jet n →L[ℝ] Jet n →L[ℝ] ℝ => L (jt a.fld x) (jt b.fld x)) e0).trans (Fj_hess hU _ _)
  have e2 : bet v (jt a.fld x).2 (jt b.fld x).2 = wt x ^ 2 * bet v (fun μ => dfield a.fld μ x) fun μ => dfield b.fld μ x :=
    bet_smul v (wt x) _ _
  have e3 : N' a x (jt b.fld x) = nem (Uj n) (fderiv ℝ (fderiv ℝ Fj)) (JtL h) x (jt a.fld x) (jt b.fld x) :=
    congrArg (fun L : Jet n →L[ℝ] ℝ => L (jt b.fld x)) (hNv a x)
  refine (congrArg ((wt x ^ 2)⁻¹ * ·) (e3.trans (e1.trans e2))).trans ?_
  exact inv_mul_cancel_left₀ (pow_ne_zero 2 (wt_pos x).ne') _

end QEG.PaperI.EH
