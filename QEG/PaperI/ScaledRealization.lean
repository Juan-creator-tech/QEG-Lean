module

public import QEG.PaperI.DensitySymbol

/-!
# Paper I: the refinement dilation and the scale exponent of the Hessian, from the model

`ScaledRealization` is a flat realization with the consequences of Lemma «Refinement dilation of
carrier states»; it adds no field: clause (f) on the value line of the response (a common dilation `G ↦ λ²G` changes
the response pairing by a common positive factor, `CarrierModel.dil`) and the dilation `δ_λ` of flat coordinates as a
relabelling (`δ_λ^*Ḡ = λ²Ḡ`, `δ_λ^*h = λ² h∘δ_λ`). From them: the factor is continuous and
multiplicative, hence `λ^p` (`mult_pos_power`); the Hessian obeys `D(h,k) = λ^p D(h∘δ_λ, k∘δ_λ)`
(`D_scale`, via `hessian_natural_scaled`); and its symbol is homogeneous of degree `D − p`
(`symbol_homogeneous`).
-/

@[expose] public section
open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann

namespace QEG.PaperI

/-- **A continuous positive multiplicative function on `(0,∞)` is a power.** -/
theorem mult_pos_power (c : ℝ → ℝ) (hpos : ∀ t, 0 < t → 0 < c t)
    (hmul : ∀ s t, 0 < s → 0 < t → c (s * t) = c s * c t)
    (hcont : ContinuousOn c (Set.Ioi 0)) : ∃ p : ℝ, ∀ t, 0 < t → c t = t ^ p := by
  set g : ℝ → ℝ := fun u => Real.log (c (Real.exp u)) with hg
  have gadd : ∀ u v, g (u + v) = g u + g v := by
    intro u v
    simp only [hg, Real.exp_add]
    rw [hmul _ _ (Real.exp_pos u) (Real.exp_pos v),
      Real.log_mul (hpos _ (Real.exp_pos u)).ne' (hpos _ (Real.exp_pos v)).ne']
  have gcont : Continuous g := by
    refine Real.continuousOn_log.comp_continuous (hcont.comp_continuous Real.continuous_exp
      fun u => Real.exp_pos u) fun u => (hpos _ (Real.exp_pos u)).ne'
  let G : ℝ →+ ℝ := AddMonoidHom.mk' g gadd
  have hlin : ∀ u, g u = u * g 1 := by
    intro u
    have := map_real_smul G gcont u 1
    simpa [G, smul_eq_mul] using this
  refine ⟨g 1, fun t ht => ?_⟩
  have e := hlin (Real.log t)
  simp only [hg, Real.exp_log ht] at e
  rw [Real.rpow_def_of_pos ht, ← e, Real.exp_log (hpos t ht)]

/-- **Naturality of a second derivative under a linear map scaling the first derivative.** -/
theorem hessian_natural_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (DS : E → E →L[ℝ] ℝ) (D2S : E →L[ℝ] E →L[ℝ] ℝ) (T : E →L[ℝ] E) (a : ℝ) {xbar : E}
    (hnat : ∀ᶠ x in nhds xbar, ∀ h, DS (T x) (T h) = a * DS x h) (hfix : T xbar = xbar)
    (hD2 : HasFDerivAt DS D2S xbar) (h k : E) : D2S (T h) (T k) = a * D2S h k := by
  have heq : (fun x => (DS (T x)).comp T) =ᶠ[nhds xbar] fun x => a • DS x := by
    filter_upwards [hnat] with x hx
    ext v; simp [hx v]
  have hD2' : HasFDerivAt DS D2S (T xbar) := by rw [hfix]; exact hD2
  have h1 : HasFDerivAt (fun x => (DS (T x)).comp T) ((ContinuousLinearMap.compL ℝ E E ℝ).flip T
      |>.comp (D2S.comp T)) xbar := by
    have hc : HasFDerivAt (fun x => DS (T x)) (D2S.comp T) xbar := hD2'.comp xbar T.hasFDerivAt
    exact (((ContinuousLinearMap.compL ℝ E E ℝ).flip T).hasFDerivAt).comp xbar hc
  have h2 := h1.congr_of_eventuallyEq heq.symm
  have := congrArg (fun L => L h k) (h2.unique (hD2.const_smul a))
  simpa using this

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **A flat realization with refinement dilation.** It adds no field: the behaviour under dilations
is the theorem `CarrierModel.dil`, derived from the postulate. Clause (f) on the value line of the
response:
a common dilation of all increments, `G ↦ λ² G` (the comparison is quadratic), changes the response
pairing at most by a common positive factor; and the dilation `δ_λ(x) = λx` of flat carrier
coordinates is a relabelling, pulling `Ḡ` back to `λ² Ḡ` and fields back by `h ↦ λ² h∘δ_λ`. -/
structure ScaledRealization (M : CarrierModel) (n : ℕ) extends FlatRealization M n

namespace ScaledRealization

variable {M : CarrierModel} (R : ScaledRealization M n)

include R in
/-- Clause (f) on the response, from the postulate (`CarrierModel.dil`). -/
theorem dil (lam : ℝ) (hl : 0 < lam) : ∃ c : ℝ, 0 < c ∧
    ∀ G ∈ M.Reg, ∀ h : M.Cfg, M.resp (lam ^ 2 • G) (lam ^ 2 • h) = c * M.resp G h := M.dil lam hl

theorem Pt_smul_one (lam : ℝ) :
    Pt (lam • (1 : Matrix (Idx n) (Idx n) ℝ)) = ((lam ^ 2 : ℝ) : ℂ) • 1 := by
  have : lam • (1 : Matrix (Idx n) (Idx n) ℝ) = (1 : Matrix (Idx n) (Idx n) ℝ) * (lam • 1) := by
    simp
  ext i j
  simp only [Pt, tmat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.smul_apply]
  have h1 := congrFun (congrFun (Pt_one' (n := n)) i) j
  simp only [Pt, tmat, Matrix.one_apply] at h1
  rw [show ∀ a b : Prop, ∀ [Decidable a] [Decidable b],
      (lam * (if a then (1 : ℝ) else 0)) * (lam * (if b then 1 else 0)) =
        lam ^ 2 * ((if a then 1 else 0) * (if b then 1 else 0)) from fun a b _ _ => by ring]
  push_cast at h1 ⊢
  rw [h1]

theorem pull_dilation (lam : ℝ) (h : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ) :
    pull (Pt (lam • (1 : Matrix (Idx n) (Idx n) ℝ))) (lam • 1) h =
      (lam ^ 2 : ℝ) • fun x => h (lam • x) := by
  funext x
  have hl : lin (lam • (1 : Matrix (Idx n) (Idx n) ℝ)) x = lam • x := by
    apply (WithLp.linearEquiv 2 ℝ (Idx n → ℝ)).injective
    funext i; simp [lin, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Matrix.one_apply]
  simp only [pull, Pt_smul_one, hl, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply]
  funext i; simp [Complex.real_smul]

/-- **The dilation `δ_λ` is a relabelling with `δ_λ^*Ḡ = λ²Ḡ`**, derived from the affine relabellings
(`pullAff` with `B = λ·1`) and the flatness of `Ḡ`. -/
theorem dilRelab (lam : ℝ) (hl : 0 < lam) : ∃ g ∈ M.Aut M.n, M.relab g R.Gbar = lam ^ 2 • R.Gbar ∧
    ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      M.relab g (R.emb h) = lam ^ 2 • R.emb (fun x => h (lam • x)) := by
  have hdet : (lam • (1 : Matrix (Idx n) (Idx n) ℝ)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hl.ne'
  obtain ⟨g, hg, hpull⟩ := R.pullAff_aut (lam • 1) 0 hdet
  refine ⟨g, hg, ?_, fun h hh => ?_⟩
  · rw [R.Gbar_flat, hpull _ (constField_mem _)]
    simp only [add_zero]
    rw [show (fun x => constField R.G x) = constField R.G from rfl,
      pull_constField]
    have : (lam • (1 : Matrix (Idx n) (Idx n) ℝ))ᵀ * R.G * (lam • 1) = (lam ^ 2) • R.G := by
      simp [Matrix.transpose_smul, smul_smul, sq]
    rw [this]
    have hc : constField ((lam ^ 2) • R.G) =
        (lam ^ 2) • constField R.G := by
      funext x i; simp [constField, Complex.real_smul]
    rw [hc, map_smul]
  · rw [hpull _ (test_mem hh)]; simp only [add_zero]; rw [pull_dilation, map_smul]

/-- **The Hessian scales under the dilation of fields**: `D(h∘δ_λ, k∘δ_λ) = c(λ)⁻¹ D(h, k)`. -/
theorem D_dilation (lam : ℝ) (hl : 0 < lam) : ∃ c : ℝ, 0 < c ∧ (∀ G ∈ M.Reg, ∀ h : M.Cfg,
    M.resp (lam ^ 2 • G) (lam ^ 2 • h) = c * M.resp G h) ∧
    ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)), ∀ k ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      R.D (fun x => h (lam • x)) (fun x => k (lam • x)) = c⁻¹ * R.D h k := by
  obtain ⟨c, hc, hdil⟩ := R.dil lam hl
  obtain ⟨g, hg, hfix, hpull⟩ := R.dilRelab lam hl
  have hl2 : (lam ^ 2) ≠ 0 := by positivity
  refine ⟨c, hc, hdil, fun h hh k hk => ?_⟩
  set T : M.Cfg →L[ℝ] M.Cfg := (lam ^ 2)⁻¹ • M.relab g
  have hT : ∀ x, lam ^ 2 • T x = M.relab g x := fun x => by
    simp only [T, ContinuousLinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hl2, one_smul]
  have hfixT : T R.Gbar = R.Gbar := by
    simp only [T, ContinuousLinearMap.smul_apply, hfix, smul_smul, inv_mul_cancel₀ hl2, one_smul]
  have hnat : ∀ᶠ x in nhds R.Gbar, ∀ u, M.resp (T x) (T u) = c⁻¹ * M.resp x u := by
    have hreg : ∀ᶠ x in nhds R.Gbar, T x ∈ M.Reg := by
      have hc : Filter.Tendsto T (nhds R.Gbar) (nhds R.Gbar) := by
        have := T.continuous.tendsto R.Gbar; rwa [hfixT] at this
      exact hc (M.Reg_open.mem_nhds R.Gbar_reg)
    filter_upwards [hreg] with x hx u
    have e1 := hdil (T x) hx (T u)
    rw [hT, hT, M.resp_natural g hg] at e1
    field_simp; linarith
  have hemb : ∀ f ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      T (R.emb f) = R.emb (fun x => f (lam • x)) := fun f hf => by
    simp only [T, ContinuousLinearMap.smul_apply, hpull f hf, smul_smul, inv_mul_cancel₀ hl2,
      one_smul]
  have := hessian_natural_scaled M.resp R.E' T c⁻¹ hnat hfixT R.resp_diff (R.emb h) (R.emb k)
  unfold FlatRealization.D
  rw [← hemb h hh, ← hemb k hk, this]

/-- **The scale exponent of the Hessian, derived**: `D(h, k) = λ^p D(h∘δ_λ, k∘δ_λ)`. -/
theorem D_scale : ∃ p : ℝ, ∀ lam : ℝ, 0 < lam → ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
    ∀ k ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
    R.D h k = lam ^ p * R.D (fun x => h (lam • x)) (fun x => k (lam • x)) := by
  classical
  by_cases hz : ∀ G ∈ M.Reg, ∀ h : M.Cfg, M.resp G h = 0
  · -- the response vanishes near the carrier: so does the Hessian
    have hE : R.E' = 0 := by
      have h0 : M.resp =ᶠ[nhds R.Gbar] fun _ => 0 := by
        filter_upwards [M.Reg_open.mem_nhds R.Gbar_reg] with G hG
        ext h; exact hz G hG h
      exact R.resp_diff.unique ((hasFDerivAt_const 0 _).congr_of_eventuallyEq h0)
    refine ⟨0, fun lam _ h _ k _ => ?_⟩
    simp [FlatRealization.D, hE]
  · push_neg at hz
    obtain ⟨G0, hG0, h0, hne⟩ := hz
    have hcd := fun (lam : ℝ) (hl : 0 < lam) => R.D_dilation lam hl
    set c : ℝ → ℝ := fun lam => M.resp (lam ^ 2 • G0) (lam ^ 2 • h0) / M.resp G0 h0 with hcdef
    have hcval : ∀ lam (hl : 0 < lam), (hcd lam hl).choose = c lam := by
      intro lam hl
      have e := (hcd lam hl).choose_spec.2.1 G0 hG0 h0
      rw [hcdef]; dsimp only; rw [e]; field_simp
    have hpos : ∀ lam, 0 < lam → 0 < c lam := fun lam hl => by
      rw [← hcval lam hl]; exact (hcd lam hl).choose_spec.1
    have hscl : ∀ lam, 0 < lam → ∀ G ∈ M.Reg, ∀ h : M.Cfg,
        M.resp (lam ^ 2 • G) (lam ^ 2 • h) = c lam * M.resp G h :=
      fun lam hl => by rw [← hcval lam hl]; exact (hcd lam hl).choose_spec.2.1
    have hmul : ∀ s t, 0 < s → 0 < t → c (s * t) = c s * c t := by
      intro s t hs ht
      have e : M.resp ((s * t) ^ 2 • G0) ((s * t) ^ 2 • h0) = c s * c t * M.resp G0 h0 := by
        rw [mul_pow, mul_smul, mul_smul, hscl s hs _ (M.Reg_cone _ (by positivity) _ hG0),
          hscl t ht _ hG0]; ring
      rw [hscl _ (mul_pos hs ht) _ hG0] at e
      exact mul_right_cancel₀ hne e
    have hcont : ContinuousOn c (Set.Ioi 0) := by
      rw [hcdef]
      refine ContinuousOn.div_const ?_ _
      have hmap : Set.MapsTo (fun lam : ℝ => lam ^ 2 • G0) (Set.Ioi 0) M.Reg :=
        fun lam hl => M.Reg_cone _ (pow_pos hl 2) _ hG0
      have h1 : ContinuousOn (fun lam : ℝ => M.resp (lam ^ 2 • G0)) (Set.Ioi 0) :=
        M.resp_cont.comp ((continuous_pow 2).smul continuous_const).continuousOn hmap
      exact h1.clm_apply ((continuous_pow 2).smul continuous_const).continuousOn
    obtain ⟨q, hq⟩ := mult_pos_power c hpos hmul hcont
    refine ⟨q, fun lam hl h hh k hk => ?_⟩
    have e := (hcd lam hl).choose_spec.2.2 h hh k hk
    rw [hcval lam hl, hq lam hl] at e
    rw [e, ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hl q).ne', one_mul]

/-- The scaling of the sesquilinear extension. -/
theorem cplx_scale : ∃ p : ℝ, ∀ lam : ℝ, 0 < lam →
    ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)), ∀ g ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
      cplx R.D h g = ((lam ^ p : ℝ) : ℂ) * cplx R.D (fun v => h (lam • v)) (fun v => g (lam • v)) := by
  obtain ⟨p, hp⟩ := R.D_scale
  refine ⟨p, fun lam hl h hh g hg => ?_⟩
  have eR : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ,
      Rf (fun v => f (lam • v)) = fun v => Rf f (lam • v) := fun f => rfl
  have eI : ∀ f : (W n) → Fin (Fintype.card (Idx n × Idx n)) → ℂ,
      If (fun v => f (lam • v)) = fun v => If f (lam • v) := fun f => rfl
  unfold cplx
  rw [eR, eR, eI, eI, hp lam hl (Rf h) (Rf_test hh) (Rf g) (Rf_test hg),
    hp lam hl (If h) (If_test hh) (If g) (If_test hg), hp lam hl (Rf h) (Rf_test hh) (If g) (If_test hg),
    hp lam hl (If h) (If_test hh) (Rf g) (Rf_test hg)]
  push_cast; ring

/-- **The symbol of the Hessian is homogeneous**, `𝕂(λk) = λ^{D−p} 𝕂(k)`, with the exponent of the
refinement dilation (Corollary «The scale-free primitive Hessian», first step), from the model. -/
theorem symbol_homogeneous (hU : Cited.SymbolUnique (W n))
    (K : (W n) → Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ)
    (hK : HasSymbol (cplx R.D) K) (hKc : Continuous K) (hKb : PolyBounded K) :
    ∃ p : ℝ, ∀ lam : ℝ, 0 < lam → ∀ k,
      K (lam • k) = ((lam ^ ((Module.finrank ℝ (W n) : ℝ) - p) : ℝ) : ℂ) • K k := by
  obtain ⟨p, hp⟩ := R.cplx_scale
  exact ⟨p, fun lam hl k => symbol_dilation hU (cplx R.D) K hK hKc hKb p hp hl k⟩

include R in
/-- **The history action scales under the carrier dilation up to a constant**
(`S[σ_λ G] = c(λ) S[G] + const`, Lemma «Refinement dilation» and Corollary «The scale-free
primitive Hessian»): on an open star-shaped region of configurations whose dilates are regular, a
history action of the response on the region and its dilate satisfies it, with the factor `c(λ)`
of the dilation of the response. -/
theorem action_dilation (lam : ℝ) (hl : 0 < lam) (s : Set M.Cfg) (hs : IsOpen s) (G₀ : M.Cfg)
    (hstar : StarConvex ℝ G₀ s) (hG₀ : G₀ ∈ s) (hsReg : s ⊆ M.Reg) (S : M.Cfg → ℝ)
    (hS : ∀ G ∈ s, HasFDerivAt S (M.resp G) G)
    (hSd : ∀ G ∈ s, HasFDerivAt S (M.resp (lam ^ 2 • G)) (lam ^ 2 • G)) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ G ∈ s, S (lam ^ 2 • G) = c * S G + C := by
  obtain ⟨c, hc, hdil⟩ := R.dil lam hl
  refine ⟨c, hc, S (lam ^ 2 • G₀) - c * S G₀, fun G hG => ?_⟩
  have h1 : ∀ G ∈ s, HasFDerivAt (fun G => S (lam ^ 2 • G)) (c • M.resp G) G := by
    intro G hG
    let L : M.Cfg →L[ℝ] M.Cfg := lam ^ 2 • ContinuousLinearMap.id ℝ M.Cfg
    have hc := (hSd G hG).comp G L.hasFDerivAt
    have e : (M.resp (lam ^ 2 • G)).comp L = c • M.resp G := by
      ext h
      simp only [ContinuousLinearMap.comp_apply, L, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
      exact hdil G (hsReg hG) h
    rw [e] at hc
    exact hc
  have h2 : ∀ G ∈ s, HasFDerivAt (fun G => c * S G) (c • M.resp G) G :=
    fun G hG => (hS G hG).const_mul c
  have := history_action_unique hs hstar hG₀ (fun G => c • M.resp G) _ _ h1 h2 hG
  linarith

include R in
/-- **Lemma «Refinement dilation», on the realization: the response is homogeneous.** There is
an exponent `p` with `DS_{λ²G}(λ²h) = λ^p DS_G(h)` on the regular locus: the factor `c(λ)` of the
dilation is positive, multiplicative and continuous, hence a power. -/
theorem resp_scale : ∃ p : ℝ, ∀ lam : ℝ, 0 < lam → ∀ G ∈ M.Reg, ∀ h : M.Cfg,
    M.resp (lam ^ 2 • G) (lam ^ 2 • h) = lam ^ p * M.resp G h := by
  classical
  by_cases hz : ∀ G ∈ M.Reg, ∀ h : M.Cfg, M.resp G h = 0
  · refine ⟨0, fun lam hl G hG h => ?_⟩
    rw [hz G hG h, hz _ (M.Reg_cone _ (pow_pos hl 2) _ hG), mul_zero]
  · push_neg at hz
    obtain ⟨G0, hG0, h0, hne⟩ := hz
    set c : ℝ → ℝ := fun lam => M.resp (lam ^ 2 • G0) (lam ^ 2 • h0) / M.resp G0 h0 with hcdef
    have hscl : ∀ lam, 0 < lam → ∀ G ∈ M.Reg, ∀ h : M.Cfg,
        M.resp (lam ^ 2 • G) (lam ^ 2 • h) = c lam * M.resp G h := by
      intro lam hl G hG h
      obtain ⟨c', -, hc'⟩ := R.dil lam hl
      have e0 := hc' G0 hG0 h0
      have : c lam = c' := by rw [hcdef]; dsimp only; rw [e0]; field_simp
      rw [this]; exact hc' G hG h
    have hpos : ∀ lam, 0 < lam → 0 < c lam := fun lam hl => by
      obtain ⟨c', hc'pos, hc'⟩ := R.dil lam hl
      have e0 := hc' G0 hG0 h0
      rw [hcdef]; dsimp only; rw [e0, mul_div_assoc, div_self hne, mul_one]; exact hc'pos
    have hmul : ∀ s t, 0 < s → 0 < t → c (s * t) = c s * c t := by
      intro s t hs ht
      have e : M.resp ((s * t) ^ 2 • G0) ((s * t) ^ 2 • h0) = c s * c t * M.resp G0 h0 := by
        rw [mul_pow, mul_smul, mul_smul, hscl s hs _ (M.Reg_cone _ (by positivity) _ hG0),
          hscl t ht _ hG0]; ring
      rw [hscl _ (mul_pos hs ht) _ hG0] at e
      exact mul_right_cancel₀ hne e
    have hcont : ContinuousOn c (Set.Ioi 0) := by
      rw [hcdef]
      refine ContinuousOn.div_const ?_ _
      have hmap : Set.MapsTo (fun lam : ℝ => lam ^ 2 • G0) (Set.Ioi 0) M.Reg :=
        fun lam hl => M.Reg_cone _ (pow_pos hl 2) _ hG0
      have h1 : ContinuousOn (fun lam : ℝ => M.resp (lam ^ 2 • G0)) (Set.Ioi 0) :=
        M.resp_cont.comp ((continuous_pow 2).smul continuous_const).continuousOn hmap
      exact h1.clm_apply ((continuous_pow 2).smul continuous_const).continuousOn
    obtain ⟨q, hq⟩ := mult_pos_power c hpos hmul hcont
    exact ⟨q, fun lam hl G hG h => by rw [hscl lam hl G hG h, hq lam hl]⟩

include R in
/-- **Lemma «Refinement dilation», stationarity**: `DS_{λ²G} = 0` exactly when `DS_G = 0`. -/
theorem stationary_dilation_iff (lam : ℝ) (hl : 0 < lam) (G : M.Cfg) (hG : G ∈ M.Reg) :
    M.resp (lam ^ 2 • G) = 0 ↔ M.resp G = 0 := by
  obtain ⟨p, hp⟩ := R.resp_scale
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hl.ne'
  have hpp : lam ^ p ≠ 0 := (Real.rpow_pos_of_pos hl p).ne'
  constructor
  · intro h0; ext h
    have := hp lam hl G hG h
    rw [h0, ContinuousLinearMap.zero_apply] at this
    simpa [hpp] using this.symm
  · intro h0; ext h
    have := hp lam hl G hG ((lam ^ 2)⁻¹ • h)
    rw [smul_smul, mul_inv_cancel₀ hl2, one_smul, h0] at this
    simpa using this

/-- **Lemma «Refinement dilation», the reconstructed metric**: dilating every increment by `λ`
multiplies the polarization of the quadratic comparison by `λ²` (master theorem 1 gives
`F(tv) = t² F(v)`). -/
theorem metric_dilation (hF : ∀ (t : ℝ) v, M.F (t • v) = t ^ 2 * M.F v) (lam : ℝ) (u v : M.V) :
    (1 / 4) * (M.F (lam • (u + v)) - M.F (lam • (u - v))) =
      lam ^ 2 * ((1 / 4) * (M.F (u + v) - M.F (u - v))) :=
  refinement_dilation_metric M.F hF lam u v

end ScaledRealization

end QEG.PaperI
