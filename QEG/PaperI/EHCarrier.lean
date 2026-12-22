module

public import QEG.PaperI.EHAction
public import QEG.PaperI.QuarterTurn

/-!
# Paper I, consistency: a carrier with a nonzero response

`carrier hCN`: the configurations `Cf 2`, the relabellings acting by pullback, and the response `D(act)` on the regular
locus; the primitive comparison is the quadratic form of the section (`cmpF`). The postulate holds (`Superposition.single_of_potential`) because the action is invariant and of degree one.
`flatS`: its unmarked section, with the constant comparison `diag(1, −1, −1, −1)`.
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.TT QEG.PaperI.Symbol Hann QEG.FPGeneral Witness Density Set FieldBlock.RetWitness

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ### the admissible relabellings are tame -/

theorem tame_compact {φ : (W n) → (W n)} (hφ : ContDiff ℝ ∞' φ) {K : Set (W n)} (hK : IsCompact K) (hoff : ∀ x ∉ K, φ x = x) :
    Tame φ where
  smooth := hφ
  off := ⟨K, 1, hK, fun x hx => by
    have h1 : φ =ᶠ[nhds x] fun y => y :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hoff y hy
    rw [← jacW_id x]; unfold jacW; rw [h1.fderiv_eq]⟩
  weight := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (wt_cont (n := n)).continuousOn
    refine ⟨max C 1, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have h1 := hC x hx
      rw [Real.norm_of_nonneg (wt_pos x).le] at h1
      calc wt x ≤ max C 1 * 1 := by rw [mul_one]; exact h1.trans (le_max_left _ _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (wt_ge _) (le_max_of_le_right zero_le_one)
    · rw [hoff x hx]; exact le_mul_of_one_le_left (wt_pos x).le (le_max_right _ _)

theorem tame_affine (B Bi : Matrix (Idx n) (Idx n) ℝ) (c : W n) (hB : Bi * B = 1) : Tame fun x : W n => lin B x + c where
  smooth := (isDiffeo_affine B Bi hB c).1
  off := ⟨∅, B, isCompact_empty, fun x _ => by rw [jacW_add_const, jacW_lin]⟩
  weight := by
    let L : (W n) →L[ℝ] (W n) := (lin Bi).toContinuousLinearMap
    refine ⟨(1 + ‖L‖ * (1 + ‖c‖)) ^ (n + 2), fun x => ?_⟩
    have h1 : x = L ((lin B x + c) - c) := by
      show x = lin Bi _; rw [add_sub_cancel_right, lin_comp, hB, lin_one]
    have h2 : ‖x‖ ≤ ‖L‖ * (‖lin B x + c‖ + ‖c‖) := by
      conv_lhs => rw [h1]
      exact L.le_of_opNorm_le_of_le le_rfl (norm_sub_le _ _)
    unfold wt
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    set y := ‖lin B x + c‖
    have p1 := norm_nonneg L
    have p2 : 0 ≤ y := norm_nonneg _
    have p3 := norm_nonneg c
    nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg (mul_nonneg p1 p2) p3]

/-- the pullback as a continuous automorphism of the configuration space -/
theorem pull_equiv {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) (h1 : Tame φ) (h2 : Tame ψ)
    (hs : ∀ h ∈ ChartField n, pullT φ h ∈ ChartField n ∧ pullT ψ h ∈ ChartField n) :
    ∃ T : Cf n ≃L[ℝ] Cf n, ∀ h ∈ ChartField n, T (embC n h) = embC n (pullT φ h) := by
  have mk : ∀ {χ : (W n) → (W n)}, Tame χ → (hm : ∀ h ∈ ChartField n, pullT χ h ∈ ChartField n) →
      ∃ T : Cf n →L[ℝ] Cf n, ∀ h : Cf n, T h = Cf.mk _ (hm _ h.mem) := fun {χ} hχ hm => by
    obtain ⟨C, -, hC⟩ := pull_bound hχ
    refine ⟨LinearMap.mkContinuous
      { toFun := fun h => Cf.mk _ (hm _ h.mem)
        map_add' := fun h k => Cf.ext (pullT_add χ h.fld k.fld)
        map_smul' := fun c h => Cf.ext (pullT_smul χ c h.fld) } C fun h => hC h _, fun h => rfl⟩
  obtain ⟨T, hT⟩ := mk h1 fun h hh => (hs h hh).1
  obtain ⟨T', hT'⟩ := mk h2 fun h hh => (hs h hh).2
  have d1 : Differentiable ℝ φ := hd.1.differentiable (by simp)
  have d2 : Differentiable ℝ ψ := hd.2.1.differentiable (by simp)
  refine ⟨ContinuousLinearEquiv.equivOfInverse T T' (fun h => ?_) (fun h => ?_), fun h hh => ?_⟩
  · rw [hT, hT']
    refine Cf.ext ?_
    show pullT ψ (pullT φ h.fld) = h.fld
    rw [← pullT_comp d1 d2, show φ ∘ ψ = fun y => y from funext hd.2.2.1, pullT_id]
  · rw [hT', hT]
    refine Cf.ext ?_
    show pullT φ (pullT ψ h.fld) = h.fld
    rw [← pullT_comp d2 d1, show ψ ∘ φ = fun y => y from funext hd.2.2.2, pullT_id]
  · show T (embC n h) = _
    rw [embC_mem hh, hT, embC_mem (hs h hh).1]; rfl

/-! ### the carrier -/

theorem relab_smul (g : Relab (ChartField n) (embC n)) (h : Cf n) : g • h = Cf.mk _ (g.stable _ h.mem) := by
  show g.T h = _
  conv_lhs => rw [← embC_fld h]
  rw [g.pull _ h.mem, embC_mem (g.stable _ h.mem)]

/-- the constant comparison -/
noncomputable def G₁ : Matrix (Idx 2) (Idx 2) ℝ := diagonal (sg 1)

theorem G₁_symm : G₁ᵀ = G₁ := diagonal_transpose _
theorem G₁_det : G₁.det ≠ 0 := by
  rw [G₁, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by simp only [sg]; split_ifs <;> norm_num

/-- the primitive comparison of the example: the quadratic form of its section -/
noncomputable def cmpF (v : EuclideanSpace ℝ (Idx 2)) : ℝ := (v : Idx 2 → ℝ) ⬝ᵥ (G₁ *ᵥ (v : Idx 2 → ℝ))

/-- the conditions on the primitive comparison hold for it -/
theorem comparison_section :
    Continuous cmpF ∧ cmpF 0 = 0 ∧ cmpF ≠ 0 ∧ (∀ v, cmpF (-v) = cmpF v) ∧ (∀ (s : ℝ) v, cmpF (s • v) = s ^ 2 * cmpF v) ∧
      ∃ k, GradeLE k cmpF ∧ ∀ k' (F' : EuclideanSpace ℝ (Idx 2) → ℝ), Reversible F' → GradeLE k' F' → F' ≠ 0 → k ≤ k' := by
  refine ⟨?_, by simp [cmpF], fun h => ?_, fun v => by simp [cmpF, mulVec_neg], fun s v => by simp [cmpF, mulVec_smul]; ring, 2, ?_, ?_⟩
  · change Continuous fun v => cmpF v; simp only [cmpF, dotProduct, mulVec]; fun_prop
  · have := congrFun h (EuclideanSpace.single (.inl 0) 1)
    simp [cmpF, G₁, sg] at this
  · intro us hus z
    match us, hus with
    | [a, b, c], _ => simp only [iterDiff, cmpF, WithLp.ofLp_add, mulVec_add, dotProduct_add, add_dotProduct]; ring
  · intro k' F' hF' hk' hne
    by_contra hlt
    push Not at hlt
    have h1 : GradeLE 1 F' := by
      interval_cases k'
      · exact hk'.succ
      · exact hk'
    exact hne (reversible_grade_one_zero hF' h1)

theorem act_single (hCN : Cited.CurvatureNatural) (A : Subgroup (Relab (ChartField 2) (embC 2))) :
    (carrierWorld Unit A cmpF (pr (act (n := 2)) (RegS 2)) (RegS 2)).SingleSubstrate := by
  refine single_of_potential comparison_section.2.2.2.1 comparison_section.2.2.2.2.1 (fun g => (g.1.T : Cf 2 →L[ℝ] Cf 2)) (fun _ _ => rfl) reg_open (act_contDiffOn 1) (fun g h hh => ?_)
    (fun g h hh => ?_) (fun s hs h hh => reg_cone hs hh) fun s hs h hh => act_dil hs hh
  · change g.1 • h ∈ RegS 2; rw [relab_smul]; exact reg_pull g.1.diffeo hh _
  · change act (g.1 • h) = _; rw [relab_smul]; exact act_natural hCN g.1.diffeo hh _

/-- **The carrier of the example.** -/
noncomputable def carrier (hCN : Cited.CurvatureNatural) : ChartCarrier 2 where
  C := Cf 2
  cg := inferInstance
  cs := inferInstance
  Sec := ChartField 2
  emb := embC 2
  Dist := Unit
  da := { smul := fun _ d => d, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  chg := fun _ => ()
  Bearer := Unit
  V := EuclideanSpace ℝ (Idx 2)
  ng := inferInstance
  ns := inferInstance
  fd := inferInstance
  nt := inferInstance
  F := cmpF
  F_cont := comparison_section.1
  F_null := comparison_section.2.1
  F_ne := comparison_section.2.2.1
  F_grade := comparison_section.2.2.2.2.2
  resp := pr act (RegS 2)
  Reg := RegS 2
  Reg_open := reg_open
  Reg_cone := fun _ ht _ hG => reg_cone ht hG
  zero_not_reg := fun h => h 0 (by
    have : cmp (0 : Cf 2) 0 = 0 := mat_zero
    rw [this]; exact Matrix.det_zero)
  resp_cont := pr_continuousOn reg_open (act_contDiffOn 2)
  single := act_single hCN _

/-! ### its section -/

/-- the constant configuration -/
noncomputable def cG : Cf 2 := Cf.mk (vecF fun _ => G₁) (constField_mem G₁)

theorem cG_reg : cG ∈ RegS 2 := fun x => by
  have : cmp cG x = G₁ := mat_vecF (fun _ => G₁) x G₁_symm
  rw [this]; exact G₁_det

theorem admissible_tame {φ ψ : (W 2) → (W 2)} (hd : IsDiffeo φ ψ) (ha : Admissible (fun _ : W 2 => G₁) φ) : Tame φ ∧ Tame ψ := by
  rcases ha with ⟨K, hK, hoff⟩ | ⟨C, B, c, hB, hφ⟩
  · exact ⟨tame_compact hd.1 hK hoff, tame_compact hd.2.1 hK fun x hx => by
      have := hd.2.2.2 x; rwa [hoff x hx] at this⟩
  · obtain ⟨P, Pi, d, hP, h1, h2⟩ := chart_affine G₁_symm G₁_det C
    have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
    have hφ' : φ = fun x => lin (P * (B * Pi)) x + (lin P (lin B (-lin Pi d) + c) + d) := by
      rw [hφ, h1, h2]; funext x
      simp only [Function.comp_apply, map_sub, map_add, map_neg, lin_comp, Matrix.mul_assoc]
      abel
    have hinv : (P * (B⁻¹ * Pi)) * (P * (B * Pi)) = 1 := by
      have hP' : P * Pi = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hP
      calc (P * (B⁻¹ * Pi)) * (P * (B * Pi)) = P * (B⁻¹ * ((Pi * P) * B)) * Pi := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hP, Matrix.one_mul, nonsing_inv_mul _ hu, Matrix.mul_one, hP']
    set Q := P * (B * Pi)
    set Qi := P * (B⁻¹ * Pi)
    set e := lin P (lin B (-lin Pi d) + c) + d
    have hψ : ψ = fun x => lin Qi x + -lin Qi e := funext fun x => by
      have h3 := hd.2.2.1 x
      rw [hφ'] at h3
      have h4 : lin Q (ψ x) = x - e := by rw [eq_sub_iff_add_eq]; exact h3
      have h5 := congrArg (lin Qi) h4
      rw [lin_comp, hinv, lin_one, map_sub] at h5
      rw [h5, sub_eq_add_neg]
    rw [hφ', hψ]
    exact ⟨tame_affine Q Qi e hinv, tame_affine Qi Q _ ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hinv)⟩

/-- **The unmarked section of the example**, with a nonzero response. -/
noncomputable def flatS (hCN : Cited.CurvatureNatural) : ChartSection (carrier hCN) where
  Gbar := cG
  E' := fderiv ℝ (fderiv ℝ (act (n := 2))) cG
  resp_diff := pr_hasFDerivAt reg_open (act_contDiffOn 2) cG_reg
  law := ⟨0, by
    rw [neg_zero]
    show pr act (RegS 2) cG = 0
    rw [pr, ite_eq_left cG_reg]
    exact act_stationary cG_reg _ rfl, zero_source⟩
  Gbar_reg := cG_reg
  Gf := fun _ => G₁
  Gf_smooth := fun _ _ => contDiff_const
  Gf_symm := fun _ => G₁_symm
  Gf_det := fun _ => G₁_det
  sec := (embC_mem (constField_mem G₁)).symm
  sections := flat_sections G₁_symm G₁_det
  stable := fun _ _ hd ha => (admissible_ok G₁_symm G₁_det hd ha).1
  cont := fun _ _ hd ha => pull_equiv hd (admissible_tame hd ha).1 (admissible_tame hd ha).2 (admissible_ok G₁_symm G₁_det hd ha).1
  smooth := smooth_emb
  single_frames := (flatSection G₁ G₁_symm G₁_det).single_frames
  single_scale := (flatSection G₁ G₁_symm G₁_det).single_scale

end QEG.PaperI.EH
