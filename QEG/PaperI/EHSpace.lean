module

public import QEG.PaperI.SectionWitness
public import QEG.PaperI.DensitySymbol

/-!
# Paper I, consistency: a configuration space with first derivatives

`Cf n`: the regular sections `constant + compactly supported variation` with the norm
`max (sup |h|, sup (1 + |x|)^{n+2} |∂h|)`, induced by the injective map `Jt` into the bounded continuous functions. On it

* the relabellings whose differential is constant outside a compact set act continuously by pullback (`pull_bound`);
* smooth families of fields are differentiable curves (`smooth_emb`).
-/

@[expose] public section

namespace QEG.PaperI.EH

open Matrix QEG.TT QEG.PaperI.Symbol Hann QEG.FPGeneral Witness Density BoundedContinuousFunction Set

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- the weight -/
noncomputable def wt (x : W n) : ℝ := (1 + ‖x‖) ^ (n + 2)

theorem wt_ge (x : W n) : 1 ≤ wt x := one_le_pow₀ (by linarith [norm_nonneg x])
theorem wt_pos (x : W n) : 0 < wt x := one_pos.trans_le (wt_ge x)
theorem wt_cont : Continuous (wt (n := n)) := by unfold wt; fun_prop

/-- the first jets -/
abbrev Jet (n : ℕ) := Comp n × (Idx n → Comp n)

theorem smooth_of_mem {h : Fld n} (hh : h ∈ ChartField n) : ContDiff ℝ ∞' h := by
  obtain ⟨v, hv⟩ := hh
  have e : h = fun x => (h x - v) + v := by funext x; simp
  rw [e]; exact hv.1.add contDiff_const

theorem dfield_sub_const (h : Fld n) (v : Comp n) (μ : Idx n) : dfield (fun x => h x - v) μ = dfield h μ := by
  funext x; simp only [dfield]; rw [fderiv_sub_const]

theorem dfield_mem {h : Fld n} (hh : h ∈ ChartField n) (μ : Idx n) : dfield h μ ∈ Test (W n) (Fintype.card (Idx n × Idx n)) := by
  obtain ⟨v, hv⟩ := hh
  rw [← dfield_sub_const h v]; exact dfield_test hv μ

/-- the weighted first jet of a field -/
noncomputable def jt (h : Fld n) (x : W n) : Jet n := (h x, fun μ => wt x • dfield h μ x)

theorem jt_cont {h : Fld n} (hh : h ∈ ChartField n) : Continuous (jt h) :=
  (smooth_of_mem hh).continuous.prodMk (continuous_pi fun μ => wt_cont.smul (dfield_mem hh μ).1.continuous)

theorem jt_bound {h : Fld n} (hh : h ∈ ChartField n) : ∃ C, ∀ x, ‖jt h x‖ ≤ C := by
  obtain ⟨v, hv⟩ := id hh
  have hc : HasCompactSupport fun x => jt h x - (v, 0) := by
    have h1 : HasCompactSupport fun x => ((h x - v, fun μ => wt x • dfield h μ x) : Jet n) := by
      let K := tsupport (fun x => h x - v) ∪ ⋃ μ, tsupport (dfield h μ)
      have hK : IsCompact K := hv.2.isCompact.union (isCompact_iUnion fun μ => (dfield_mem hh μ).2.isCompact)
      refine HasCompactSupport.intro hK fun x hx => ?_
      simp only [K, mem_union, mem_iUnion, not_or, not_exists] at hx
      refine Prod.ext (image_eq_zero_of_notMem_tsupport (f := fun x => h x - v) hx.1) (funext fun μ => ?_)
      show wt x • dfield h μ x = 0
      rw [image_eq_zero_of_notMem_tsupport (hx.2 μ), smul_zero]
    refine h1.mono fun x hx h0 => hx ?_
    rw [← h0]; ext <;> simp [jt]
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous ((jt_cont hh).sub continuous_const)
  exact ⟨C + ‖((v, 0) : Jet n)‖, fun x => by
    have := norm_add_le (jt h x - (v, 0)) ((v, 0) : Jet n)
    rw [sub_add_cancel] at this
    linarith [hC x]⟩

theorem dfield_add {h k : Fld n} (hh : Differentiable ℝ h) (hk : Differentiable ℝ k) (μ : Idx n) (x) :
    dfield (h + k) μ x = dfield h μ x + dfield k μ x := by
  simp only [dfield]; rw [fderiv_add (hh x) (hk x)]; rfl

theorem dfield_smul {h : Fld n} (hh : Differentiable ℝ h) (c : ℝ) (μ : Idx n) (x) :
    dfield (c • h) μ x = c • dfield h μ x := by
  simp only [dfield]; rw [fderiv_const_smul (hh x)]; rfl

/-- **The configuration space**: a copy of the regular sections. -/
def Cf (n : ℕ) : Type := ↥(ChartField n)

noncomputable instance : AddCommGroup (Cf n) := inferInstanceAs (AddCommGroup ↥(ChartField n))
noncomputable instance : Module ℝ (Cf n) := inferInstanceAs (Module ℝ ↥(ChartField n))

/-- the field of a configuration -/
def Cf.fld (h : Cf n) : Fld n := h.1
theorem Cf.mem (h : Cf n) : h.fld ∈ ChartField n := h.2
def Cf.mk (h : Fld n) (hh : h ∈ ChartField n) : Cf n := ⟨h, hh⟩
theorem Cf.fld_mk (h : Fld n) (hh : h ∈ ChartField n) : (Cf.mk h hh).fld = h := rfl
theorem Cf.ext {h k : Cf n} (e : h.fld = k.fld) : h = k := Subtype.ext e
theorem Cf.fld_add (h k : Cf n) : (h + k).fld = h.fld + k.fld := rfl
theorem Cf.fld_smul (c : ℝ) (h : Cf n) : (c • h).fld = c • h.fld := rfl
theorem Cf.fld_sub (h k : Cf n) : (h - k).fld = h.fld - k.fld := rfl
theorem Cf.fld_zero : (0 : Cf n).fld = 0 := rfl
theorem Cf.diff (h : Cf n) : Differentiable ℝ h.fld := (smooth_of_mem h.mem).differentiable (by simp)

/-- the jets of the configurations, as bounded continuous functions -/
noncomputable def Jt : Cf n →ₗ[ℝ] ((W n) →ᵇ Jet n) where
  toFun h := BoundedContinuousFunction.ofNormedAddCommGroup (jt h.fld) (jt_cont h.mem) _ (jt_bound h.mem).choose_spec
  map_add' h k := by
    ext x : 1
    show jt (h + k).fld x = jt h.fld x + jt k.fld x
    refine Prod.ext rfl (funext fun μ => ?_)
    show wt x • dfield (h + k).fld μ x = wt x • dfield h.fld μ x + wt x • dfield k.fld μ x
    rw [Cf.fld_add, dfield_add h.diff k.diff, smul_add]
  map_smul' c h := by
    ext x : 1
    show jt (c • h).fld x = c • jt h.fld x
    refine Prod.ext rfl (funext fun μ => ?_)
    show wt x • dfield (c • h).fld μ x = c • wt x • dfield h.fld μ x
    rw [Cf.fld_smul, dfield_smul h.diff, smul_comm]

theorem Jt_apply (h : Cf n) (x : W n) : Jt h x = jt h.fld x := rfl

theorem Jt_inj : Function.Injective (Jt (n := n)) := fun h k e => Cf.ext (funext fun x =>
  congrArg Prod.fst (congrArg (fun f : (W n) →ᵇ Jet n => f x) e))

noncomputable instance : NormedAddCommGroup (Cf n) := NormedAddCommGroup.induced _ _ Jt Jt_inj
noncomputable instance : NormedSpace ℝ (Cf n) := NormedSpace.induced ℝ _ _ Jt

/-- the jets as a continuous linear map -/
noncomputable def JtL : Cf n →L[ℝ] ((W n) →ᵇ Jet n) := Jt.mkContinuous 1 fun h => by rw [one_mul]; rfl

theorem JtL_apply (h : Cf n) (x : W n) : JtL h x = jt h.fld x := rfl

theorem Cf.norm_le {h : Cf n} {C : ℝ} (hC : 0 ≤ C) (h0 : ∀ x, ‖h.fld x‖ ≤ C) (h1 : ∀ μ x, wt x * ‖dfield h.fld μ x‖ ≤ C) :
    ‖h‖ ≤ C := by
  show ‖Jt h‖ ≤ C
  refine (BoundedContinuousFunction.norm_le hC).2 fun x => ?_
  rw [Jt_apply]
  refine max_le (h0 x) ((pi_norm_le_iff_of_nonneg hC).2 fun μ => ?_)
  show ‖wt x • dfield h.fld μ x‖ ≤ C
  rw [norm_smul, Real.norm_of_nonneg (wt_pos x).le]; exact h1 μ x

theorem Cf.val_le (h : Cf n) (x : W n) : ‖h.fld x‖ ≤ ‖h‖ :=
  (le_max_left _ _).trans ((Jt h).norm_coe_le_norm x)

theorem Cf.der_le (h : Cf n) (μ : Idx n) (x : W n) : wt x * ‖dfield h.fld μ x‖ ≤ ‖h‖ := by
  have h1 : ‖wt x • dfield h.fld μ x‖ ≤ ‖h‖ :=
    (norm_le_pi_norm (fun μ => wt x • dfield h.fld μ x) μ).trans ((le_max_right _ _).trans ((Jt h).norm_coe_le_norm x))
  rwa [norm_smul, Real.norm_of_nonneg (wt_pos x).le] at h1

/-! ### the pullback -/

/-- the relabellings with constant differential outside a compact set, and comparable weights -/
structure Tame (φ : (W n) → (W n)) : Prop where
  smooth : ContDiff ℝ ∞' φ
  off : ∃ (K : Set (W n)) (A : Matrix (Idx n) (Idx n) ℝ), IsCompact K ∧ ∀ x ∉ K, jacW φ x = A
  weight : ∃ B, ∀ x, wt x ≤ B * wt (φ x)

theorem fderiv_apply (φ : (W n) → (W n)) (x : W n) (μ : Idx n) :
    fderiv ℝ φ x (EuclideanSpace.single μ 1) = ∑ ν, jacW φ x ν μ • EuclideanSpace.single ν (1 : ℝ) := by
  ext i
  rw [← jacW_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i] <;> simp +contextual [Pi.single_apply, eq_comm]

theorem cd_jac {φ : (W n) → (W n)} (hφ : ContDiff ℝ ∞' φ) (a b) : ContDiff ℝ ∞' fun q : W n => jacW φ q a b := by
  simp only [jacW_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp ((hφ.fderiv_right (m := ∞') (by simp)).clm_apply contDiff_const)

/-- the matrix of the pullback, as an operator on components -/
noncomputable def ptL (P : Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ) :
    Comp n →L[ℝ] Comp n := LinearMap.toContinuousLinearMap ((Matrix.mulVecLin P).restrictScalars ℝ)

theorem cd_ptL {φ : (W n) → (W n)} (hφ : ContDiff ℝ ∞' φ) : ContDiff ℝ ∞' fun x => ptL (Pt (jacW φ x)) := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  show ContDiff ℝ ∞' fun x => Pt (jacW φ x) *ᵥ v
  rw [contDiff_pi]; intro i
  simp only [Matrix.mulVec, dotProduct, Pt, tmat]
  exact ContDiff.sum fun j _ => ContDiff.mul (Complex.ofRealCLM.contDiff.comp ((cd_jac hφ _ _).mul (cd_jac hφ _ _))) contDiff_const

theorem dfield_pull {φ : (W n) → (W n)} (hφ : ContDiff ℝ ∞' φ) {h : Fld n} (hh : Differentiable ℝ h) (μ : Idx n) (x : W n) :
    dfield (pullT φ h) μ x = ptL (Pt (jacW φ x)) (∑ ν, jacW φ x ν μ • dfield h ν (φ x)) +
      fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1) (h (φ x)) := by
  have h1 : HasFDerivAt (fun x => h (φ x)) ((fderiv ℝ h (φ x)).comp (fderiv ℝ φ x)) x :=
    (hh (φ x)).hasFDerivAt.comp x ((hφ.differentiable (by simp)) x).hasFDerivAt
  have h2 : HasFDerivAt (pullT φ h) _ x := (((cd_ptL hφ).differentiable (by simp)) x).hasFDerivAt.clm_apply h1
  simp only [dfield, h2.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [fderiv_apply, map_sum]
  simp only [map_smul]

/-- **The pullback is bounded.** -/
theorem pull_bound {φ : (W n) → (W n)} (hφ : Tame φ) : ∃ C, 0 ≤ C ∧ ∀ (h : Cf n) (hm : pullT φ h.fld ∈ ChartField n),
    ‖Cf.mk _ hm‖ ≤ C * ‖h‖ := by
  obtain ⟨hs, ⟨K, A, hK, hoff⟩, B, hB⟩ := hφ
  have loc : ∀ {x}, x ∉ K → (fun y => jacW φ y) =ᶠ[nhds x] fun _ => A := fun {x} hx =>
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hoff y hy
  -- bounds of the coefficients
  have b1 : ∃ C₁, ∀ x, ‖ptL (Pt (jacW φ x))‖ ≤ C₁ := by
    obtain ⟨C, hC⟩ := (HasCompactSupport.intro hK fun x hx => by simp [hoff x hx] :
      HasCompactSupport fun x => ptL (Pt (jacW φ x)) - ptL (Pt A)).exists_bound_of_continuous ((cd_ptL hs).continuous.sub continuous_const)
    exact ⟨C + ‖ptL (Pt A)‖, fun x => by
      have := norm_add_le (ptL (Pt (jacW φ x)) - ptL (Pt A)) (ptL (Pt A)); rw [sub_add_cancel] at this; linarith [hC x]⟩
  have b2 : ∀ ν μ, ∃ C₂, ∀ x, |jacW φ x ν μ| ≤ C₂ := fun ν μ => by
    obtain ⟨C, hC⟩ := (HasCompactSupport.intro hK fun x hx => by simp [hoff x hx] :
      HasCompactSupport fun x => jacW φ x ν μ - A ν μ).exists_bound_of_continuous ((cd_jac hs ν μ).continuous.sub continuous_const)
    exact ⟨C + |A ν μ|, fun x => by
      have := abs_add_le (jacW φ x ν μ - A ν μ) (A ν μ); rw [sub_add_cancel] at this
      have h2 := hC x; rw [Real.norm_eq_abs] at h2; linarith⟩
  have b3 : ∀ μ : Idx n, ∃ C₃, ∀ x, wt x * ‖fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1)‖ ≤ C₃ := fun μ => by
    obtain ⟨C, hC⟩ := (HasCompactSupport.intro hK fun x hx => by
        have : (fun x => ptL (Pt (jacW φ x))) =ᶠ[nhds x] fun _ => ptL (Pt A) := (loc hx).fun_comp fun M => ptL (Pt M)
        simp only [this.fderiv_eq]; simp; try exact smul_zero (A := Comp n →L[ℝ] Comp n) (wt x) :
      HasCompactSupport fun x => wt x • fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1)).exists_bound_of_continuous
        (wt_cont.smul (((cd_ptL hs).continuous_fderiv (by simp)).clm_apply continuous_const))
    exact ⟨C, fun x => by have := hC x; rwa [norm_smul, Real.norm_of_nonneg (wt_pos x).le] at this⟩
  obtain ⟨C₁, hC₁⟩ := b1
  choose C₂ hC₂ using b2
  choose C₃ hC₃ using b3
  have p1 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  have p2 : ∀ ν μ, 0 ≤ C₂ ν μ := fun ν μ => (abs_nonneg _).trans (hC₂ ν μ 0)
  have p3 : ∀ μ, 0 ≤ C₃ μ := fun μ => (mul_nonneg (wt_pos 0).le (norm_nonneg _)).trans (hC₃ μ 0)
  have pB : 0 ≤ B := by
    have := (wt_pos (0 : W n)).trans_le (hB 0); exact (pos_of_mul_pos_left this (wt_pos _).le).le
  let D : Idx n → ℝ := fun μ => C₁ * ∑ ν, C₂ ν μ * B + C₃ μ
  have pD : ∀ μ, 0 ≤ D μ := fun μ => add_nonneg (mul_nonneg p1 (Finset.sum_nonneg fun ν _ => mul_nonneg (p2 ν μ) pB)) (p3 μ)
  refine ⟨C₁ + ∑ μ, D μ, add_nonneg p1 (Finset.sum_nonneg fun μ _ => pD μ), fun h hm => ?_⟩
  have hn := norm_nonneg h
  refine Cf.norm_le (mul_nonneg (add_nonneg p1 (Finset.sum_nonneg fun μ _ => pD μ)) hn) (fun x => ?_) fun μ x => ?_
  · show ‖ptL (Pt (jacW φ x)) (h.fld (φ x))‖ ≤ _
    calc _ ≤ C₁ * ‖h‖ := (ptL (Pt (jacW φ x))).le_of_opNorm_le_of_le (hC₁ x) (h.val_le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun μ _ => pD μ)) hn
  · rw [Cf.fld_mk, dfield_pull hs h.diff]
    have e1 : wt x * ‖ptL (Pt (jacW φ x)) (∑ ν, jacW φ x ν μ • dfield h.fld ν (φ x))‖ ≤ (C₁ * ∑ ν, C₂ ν μ * B) * ‖h‖ := by
      have s1 : wt x * ‖∑ ν, jacW φ x ν μ • dfield h.fld ν (φ x)‖ ≤ (∑ ν, C₂ ν μ * B) * ‖h‖ := by
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (wt_pos x).le).trans ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun ν _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
        calc wt x * (|jacW φ x ν μ| * ‖dfield h.fld ν (φ x)‖) ≤ (B * wt (φ x)) * (C₂ ν μ * ‖dfield h.fld ν (φ x)‖) :=
              mul_le_mul (hB x) (mul_le_mul_of_nonneg_right (hC₂ ν μ x) (norm_nonneg _)) (by positivity)
                (mul_nonneg pB (wt_pos _).le)
          _ = (C₂ ν μ * B) * (wt (φ x) * ‖dfield h.fld ν (φ x)‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (h.der_le ν _) (mul_nonneg (p2 ν μ) pB)
      calc _ ≤ wt x * (C₁ * ‖∑ ν, jacW φ x ν μ • dfield h.fld ν (φ x)‖) :=
            mul_le_mul_of_nonneg_left ((ptL (Pt (jacW φ x))).le_of_opNorm_le (hC₁ x) _) (wt_pos x).le
        _ = C₁ * (wt x * ‖∑ ν, jacW φ x ν μ • dfield h.fld ν (φ x)‖) := by ring
        _ ≤ C₁ * ((∑ ν, C₂ ν μ * B) * ‖h‖) := mul_le_mul_of_nonneg_left s1 p1
        _ = _ := by ring
    have e2 : wt x * ‖fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1) (h.fld (φ x))‖ ≤ C₃ μ * ‖h‖ := by
      calc _ ≤ wt x * (‖fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1)‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm_of_le _ (h.val_le _)) (wt_pos x).le
        _ = (wt x * ‖fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1)‖) * ‖h‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hC₃ μ x) hn
    calc _ ≤ wt x * (‖ptL (Pt (jacW φ x)) (∑ ν, jacW φ x ν μ • dfield h.fld ν (φ x))‖ +
          ‖fderiv ℝ (fun x => ptL (Pt (jacW φ x))) x (EuclideanSpace.single μ 1) (h.fld (φ x))‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (wt_pos x).le
      _ ≤ D μ * ‖h‖ := by rw [mul_add]; simp only [D]; rw [add_mul]; exact add_le_add e1 e2
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (f := D) (fun μ _ => pD μ) (Finset.mem_univ μ)).trans (le_add_of_nonneg_left p1)) hn

/-! ### the embedding and the smooth families -/

theorem embC_exists : ∃ emb : Fld n →ₗ[ℝ] Cf n, ∀ h hh, emb h = Cf.mk h hh := by
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (ChartField n).subtype (Submodule.ker_subtype _)
  exact ⟨L, fun h hh => congrArg (fun T : ↥(ChartField n) →ₗ[ℝ] ↥(ChartField n) => T ⟨h, hh⟩) hL⟩

/-- the configuration of a field -/
noncomputable def embC (n : ℕ) : Fld n →ₗ[ℝ] Cf n := (embC_exists (n := n)).choose
theorem embC_mem {h : Fld n} (hh : h ∈ ChartField n) : embC n h = Cf.mk h hh := (embC_exists (n := n)).choose_spec h hh
theorem embC_fld (h : Cf n) : embC n h.fld = h := embC_mem h.mem

/-- first-order expansion of a smooth family, uniform on a compact set -/
theorem uniform_taylor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : ℝ × (W n) → F} (hq : ContDiff ℝ 1 q)
    {K : Set (W n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ → ∀ x ∈ K, ‖q (t, x) - q (0, x) - t • fderiv ℝ q (0, x) (1, 0)‖ ≤ ε * |t| := by
  let d : ℝ × (W n) → F := fun p => fderiv ℝ q p (1, 0)
  have hd : Continuous d := (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcomp : IsCompact (Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hcomp.uniformContinuousOn_of_continuous hd.continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun t ht x hx => ?_⟩
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q (s, x) - s • d (0, x)) (d (s, x) - d (0, x)) s := fun s => by
    have h1 : HasDerivAt (fun s : ℝ => q (s, x)) (d (s, x)) s :=
      HasFDerivAt.comp_hasDerivAt s (hq.differentiable one_ne_zero (s, x)).hasFDerivAt ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    exact (h1.sub ((hasDerivAt_id s).smul_const (d (0, x)))).congr_deriv (by rw [one_smul])
  have hb : ∀ s ∈ uIcc (0 : ℝ) t, ‖d (s, x) - d (0, x)‖ ≤ ε := fun s hs => by
    have h1 : |s| ≤ |t| := by have := abs_sub_left_of_mem_uIcc hs; simpa using this
    have h2 : |s| < min δ 1 := h1.trans_lt ht
    have h3 : |s| < 1 := h2.trans_le (min_le_right _ _)
    rw [← dist_eq_norm]
    refine (hu (s, x) ⟨⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩, hx⟩ (0, x) ⟨by simp, hx⟩ ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero]
    exact h2.trans_le (min_le_left _ _)
  have := (convex_uIcc (0 : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le (fun s hs => (hder s).hasDerivWithinAt) hb
    left_mem_uIcc right_mem_uIcc
  simp only [zero_smul, sub_zero, Real.norm_eq_abs] at this
  rwa [sub_right_comm]

/-- **Smooth families of fields are differentiable curves of configurations.** -/
theorem smooth_emb : SmoothFamilies (embC n) := by
  intro H h' K hK hH hoff hder
  let q : ℝ × (W n) → Comp n := fun p => H p.1 p.2
  have hsl : ∀ t, ContDiff ℝ ∞' (H t) := fun t => hH.comp (contDiff_const.prodMk contDiff_id)
  have hh' : ∀ x, h' x = fderiv ℝ q (0, x) (1, 0) := fun x =>
    (hder x).unique (HasFDerivAt.comp_hasDerivAt (l := q) (f := fun t : ℝ => (t, x)) (0 : ℝ) (hH.differentiable (by simp) _).hasFDerivAt
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)))
  have hs' : ContDiff ℝ ∞' h' := by
    rw [funext hh']
    exact ((hH.fderiv_right (m := ∞') (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have hoff' : ∀ x ∉ K, h' x = 0 := fun x hx => by
    have e : (fun t => H t x) = fun _ => H 0 x := funext fun t => hoff t x hx
    have h3 := hder x; rw [e] at h3; exact h3.unique (hasDerivAt_const _ _)
  have mem' : h' ∈ ChartField n := test_mem ⟨hs', HasCompactSupport.intro hK hoff'⟩
  have memt : ∀ t, H t - H 0 ∈ ChartField n := fun t => test_mem ⟨(hsl t).sub (hsl 0), HasCompactSupport.intro hK fun x hx => by
    simp [hoff t x hx]⟩
  -- the derivatives of the family
  let qd : Idx n → ℝ × (W n) → Comp n := fun μ p => fderiv ℝ q p (0, EuclideanSpace.single μ 1)
  have hqd : ∀ μ, ContDiff ℝ ∞' (qd μ) := fun μ => (hH.fderiv_right (m := ∞') (by simp)).clm_apply contDiff_const
  have hdf : ∀ t μ x, dfield (H t) μ x = qd μ (t, x) := fun t μ x => by
    have h1 : HasFDerivAt (H t) ((fderiv ℝ q (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (W n))) x :=
      HasFDerivAt.comp x (hH.differentiable (by simp) (t, x)).hasFDerivAt (hasFDerivAt_prodMk_right t x)
    simp only [dfield, h1.fderiv]; rfl
  have hdh : ∀ μ x, dfield h' μ x = fderiv ℝ (qd μ) (0, x) (1, 0) := fun μ x => by
    have hD : HasFDerivAt (fderiv ℝ q) (fderiv ℝ (fderiv ℝ q) (0, x)) (0, x) :=
      ((hH.fderiv_right (m := ∞') (by simp)).differentiable (by simp) _).hasFDerivAt
    have h1 : HasFDerivAt h' (((ContinuousLinearMap.apply ℝ (Comp n) ((1, 0) : ℝ × (W n))).comp (fderiv ℝ (fderiv ℝ q) (0, x))).comp
        (ContinuousLinearMap.inr ℝ ℝ (W n))) x := by
      rw [funext hh']
      exact ((ContinuousLinearMap.apply ℝ (Comp n) ((1, 0) : ℝ × (W n))).hasFDerivAt.comp (0, x) hD).comp x (hasFDerivAt_prodMk_right 0 x)
    have h2 : HasFDerivAt (qd μ) ((ContinuousLinearMap.apply ℝ (Comp n) ((0, EuclideanSpace.single μ 1) : ℝ × (W n))).comp
        (fderiv ℝ (fderiv ℝ q) (0, x))) (0, x) :=
      (ContinuousLinearMap.apply ℝ (Comp n) ((0, EuclideanSpace.single μ 1) : ℝ × (W n))).hasFDerivAt.comp (0, x) hD
    simp only [dfield, h1.fderiv, h2.fderiv]
    exact (hH.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ q (0, x)) (0, EuclideanSpace.single μ 1) (1, 0)
  obtain ⟨Cw, hCw⟩ := hK.exists_bound_of_continuousOn (wt_cont (n := n)).continuousOn
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let ε' := ε / (1 + |Cw|)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨δ₀, hδ₀, h0⟩ := uniform_taylor (hH.of_le (by simp) : ContDiff ℝ 1 q) hK hε'
  choose δ hδ hμ using fun μ => uniform_taylor ((hqd μ).of_le (by simp) : ContDiff ℝ 1 (qd μ)) hK hε'
  have hev : ∀ᶠ t : ℝ in nhds 0, |t| < δ₀ ∧ ∀ μ, |t| < δ μ := by
    refine Filter.Eventually.and ?_ (Filter.eventually_all.2 fun μ => ?_) <;>
      refine (continuous_abs.tendsto' (0:ℝ) 0 abs_zero).eventually_lt_const ?_ <;> [exact hδ₀; exact hδ μ]
  filter_upwards [hev] with t ⟨ht0, htμ⟩
  have mem : H t - H 0 - t • h' ∈ ChartField n := (ChartField n).sub_mem (memt t) ((ChartField n).smul_mem t mem')
  have e : embC n (H (0 + t)) - embC n (H 0) - t • embC n h' = Cf.mk _ mem := by
    rw [zero_add, ← map_sub, ← map_smul, ← map_sub]; exact embC_mem mem
  rw [e, Real.norm_eq_abs]
  have zero_off : ∀ x ∉ K, (H t - H 0 - t • h') x = 0 := fun x hx => by simp [hoff t x hx, hoff' x hx]
  have hle : ε' ≤ ε := div_le_self hε.le (by linarith [abs_nonneg Cw])
  refine Cf.norm_le (by positivity) (fun x => ?_) fun μ x => ?_
  · rw [Cf.fld_mk]
    by_cases hx : x ∈ K
    · have := h0 t ht0 x hx
      rw [← hh'] at this
      exact this.trans (mul_le_mul_of_nonneg_right hle (abs_nonneg t))
    · rw [zero_off x hx, norm_zero]; positivity
  · rw [Cf.fld_mk]
    by_cases hx : x ∈ K
    · have h1 : dfield (H t - H 0 - t • h') μ x = qd μ (t, x) - qd μ (0, x) - t • fderiv ℝ (qd μ) (0, x) (1, 0) := by
        rw [← hdf, ← hdf, ← hdh]
        have d := fun t => (hsl t).differentiable (by simp : (∞' : WithTop ℕ∞) ≠ 0)
        have d' := hs'.differentiable (by simp : (∞' : WithTop ℕ∞) ≠ 0)
        simp only [dfield]
        rw [fderiv_sub ((d t x).sub (d 0 x)) ((d' x).const_smul t), fderiv_sub (d t x) (d 0 x), fderiv_const_smul (d' x)]; rfl
      rw [h1]
      have h2 := hμ μ t (htμ μ) x hx
      have h3 : wt x ≤ 1 + |Cw| := by
        have := hCw x hx; rw [Real.norm_of_nonneg (wt_pos x).le] at this; linarith [le_abs_self Cw]
      calc _ ≤ (1 + |Cw|) * (ε' * |t|) := mul_le_mul h3 h2 (norm_nonneg _) (by positivity)
        _ = ε * |t| := by simp only [ε']; field_simp
    · have h1 : (H t - H 0 - t • h') =ᶠ[nhds x] fun _ => 0 :=
        Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => zero_off y hy
      have h2 : dfield (H t - H 0 - t • h') μ x = 0 := by simp only [dfield, h1.fderiv_eq]; simp
      rw [h2, norm_zero, mul_zero]; positivity

end QEG.PaperI.EH
