module

public import QEG.Unification.Chain.ExampleDensity
public import QEG.PaperI.EHChain

/-!
# The example of the joint response: its metric sector

On the carrier of the example of Paper I (`EH.carrier`, `EH.flatS`), whose response is the derivative of the Einstein–Hilbert action, the second variation of the joint action of
`ℒ₀` along the metric is the response `R.D` of that carrier (`metric_ex`): the field `metric` of `JointCarrier`.
-/

@[expose] public section

namespace QEG.Unification.Chain.Example

open MeasureTheory Matrix QEG.TT QEG.Connection QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.PaperI.EH QEG.PaperI.Block QEG.PaperII Filter Topology

local notation "X" => (Fin 4 → ℝ)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

variable (hI : PaperI.Cited.InertiaOpen) (hCN : PaperI.Cited.CurvatureNatural) (hGF : PaperI.Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow)

/-- the second derivative of a `C²` function along a line -/
theorem secVar_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {p : E} (hp : p ∈ U) (v : E) :
    secVar (fun t : ℝ => f (p + t • v)) = fderiv ℝ (fderiv ℝ f) p v v := by
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => p + t • v) v t := fun t => by simpa using ((hasDerivAt_id t).smul_const v).const_add p
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • v ∈ U := by
    have : ContinuousAt (fun t : ℝ => p + t • v) 0 := (hl 0).continuousAt
    exact this.eventually (by simpa using hU.mem_nhds hp)
  have h2 : deriv (fun t : ℝ => f (p + t • v)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (p + t • v) v := by
    filter_upwards [h1] with t ht
    exact (((hf.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  unfold secVar
  rw [h2.deriv_eq]
  have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) (p + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (((hf.contDiffAt (hU.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  exact ((h3.comp_hasDerivAt 0 (hl 0)).clm_apply (hasDerivAt_const _ v)).deriv.trans (by simp)

/-- the action of the example as the integral of the scalar density -/
theorem act_scalar {h : Cf 2} (hh : h ∈ RegS 2) :
    act h = ∫ y, Real.sqrt |(toPi (cmp h) y).det| * QEG.Connection.scalar (toPi (cmp h)) y := by
  rw [act_pi, integral_Ld (metric_cmp hh) (constOff_cmp h)]

/-- **The second variation of the joint action along the metric is the response of the carrier.** -/
theorem metric_ex (e : Idx 2 ≃ Fin 4) (H : X → M4) (h1 : ∀ i j, ContDiff ℝ ∞' fun x => H x i j) (h2 : HasCompactSupport H) (h3 : ∀ x, (H x)ᵀ = H x) :
    secVar (fun t => jointAction L₀ (fun x => flatG (Fl hI hCN hGF hCF) e + t • H x) 0) = (Fl hI hCN hGF hCF).D (chF e H) (chF e H) := by
  let C : GlobalFlatChart (fun _ : EuclideanSpace ℝ (Idx 2) => G₁) := (flatS hCN).toUnmarked.globalFlatChart hI hCN hGF
  have hT : chF e H ∈ Test (EuclideanSpace ℝ (Idx 2)) (Fintype.card (Idx 2 × Idx 2)) := by
    refine ⟨contDiff_pi.2 fun i => Complex.ofRealCLM.contDiff.comp ((h1 _ _).comp (chart e).symm.contDiff), ?_⟩
    exact (h2.comp_homeomorph (chart e).symm.toHomeomorph).comp_left (g := fun K : M4 => fun i : Fin (Fintype.card (Idx 2 × Idx 2)) =>
      ((K.submatrix e e (eP.symm i).1 (eP.symm i).2 : ℝ) : ℂ)) (by funext i; simp)
  have hm : pullT C.φ (chF e H) ∈ ChartField 2 := test_mem (test_pullT C.diffeo hT)
  -- the flat comparison pulls back to `G₁`
  have hG : pullT C.φ (constField C.G₀) = vecF fun _ => G₁ := by
    rw [← C.flat]
    have := pullT_comp (C.diffeo.2.1.differentiable (by simp)) (C.diffeo.1.differentiable (by simp)) (vecF fun _ : EuclideanSpace ℝ (Idx 2) => G₁)
    rw [← this, show C.ψ ∘ C.φ = fun y => y from funext C.diffeo.2.2.2, pullT_id]
  show _ = fderiv ℝ (fderiv ℝ (act (n := 2))) cG (embC 2 (pullT C.φ (chF e H))) (embC 2 (pullT C.φ (chF e H)))
  rw [← secVar_line reg_open (act_contDiffOn 2) cG_reg]
  have hmt : ∀ t : ℝ, constField C.G₀ + t • chF e H ∈ ChartField 2 := fun t => add_mem (constField_mem _) (Submodule.smul_mem _ _ (test_mem hT))
  let k : ℝ → Cf 2 := fun t => Cf.mk _ (hmt t)
  have hk : ∀ t x, cmp (k t) x = C.G₀ + t • (H fun i => x (e.symm i)).submatrix e e := fun t x => by
    have e1 : (constField C.G₀ + t • chF e H : Fld 2) = vecF fun x => C.G₀ + t • (H fun i => x (e.symm i)).submatrix e e := by
      funext x i; simp [constField, chF, vecF]
    show mat ((constField C.G₀ + t • chF e H : Fld 2) x) = _
    rw [e1]
    exact mat_vecF (fun x : EuclideanSpace ℝ (Idx 2) => C.G₀ + t • (H fun i => x (e.symm i)).submatrix e e) x (by
      rw [transpose_add, transpose_smul, transpose_submatrix, h3, C.G₀_symm])
  let G' : ℝ → X → M4 := fun t x => flatG (Fl hI hCN hGF hCF) e + t • H x
  have hGk : ∀ t, toPi (cmp (k t)) = reG e (G' t) := fun t => by
    funext y
    show cmp (k t) ((eW 2).symm y) = _
    rw [hk]
    ext i j
    show C.G₀ i j + t * H (fun i => y (e.symm i)) (e i) (e j) = C.G₀ (e.symm (e i)) (e.symm (e j)) + t * H (fun i => y (e.symm i)) (e i) (e j)
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have hF0 : (flatG (Fl hI hCN hGF hCF) e).det ≠ 0 := by
    show (C.G₀.submatrix e.symm e.symm).det ≠ 0
    rw [det_submatrix_equiv_self]; exact C.G₀_unit.ne_zero
  have hFs : (flatG (Fl hI hCN hGF hCF) e)ᵀ = flatG (Fl hI hCN hGF hCF) e := by
    show (C.G₀.submatrix e.symm e.symm)ᵀ = C.G₀.submatrix e.symm e.symm
    rw [transpose_submatrix, C.G₀_symm]
  have hdet : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, (G' t x).det ≠ 0 :=
    line_det_all (G := fun _ => flatG (Fl hI hCN hGF hCF) e) (δ := H) (fun _ _ => contDiff_const) (fun i j => contDiff_infty.1 (h1 i j) 2) (fun _ => hF0) h2
  have key : (fun t : ℝ => jointAction L₀ (fun x => flatG (Fl hI hCN hGF hCF) e + t • H x) 0) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => act (cG + t • embC 2 (pullT C.φ (chF e H))) := by
    filter_upwards [hdet] with t ht
    have hr : k t ∈ RegS 2 := fun x => by
      have h4 : cmp (k t) x = reG e (G' t) (eW 2 x) := by rw [← hGk]; show _ = cmp (k t) ((eW 2).symm (eW 2 x)); rw [ContinuousLinearEquiv.symm_apply_apply]
      rw [h4]
      show ((G' t _).submatrix e e).det ≠ 0
      rw [det_submatrix_equiv_self]; exact ht _
    have hp : pullT C.φ (k t).fld = (cG + t • embC 2 (pullT C.φ (chF e H))).fld := by
      show pullT C.φ (constField C.G₀ + t • chF e H) = _
      rw [pullT_add, pullT_smul, hG, embC_mem hm]; rfl
    have hm' : pullT C.φ (k t).fld ∈ ChartField 2 := by rw [hp]; exact Cf.mem _
    have h5 : cG + t • embC 2 (pullT C.φ (chF e H)) = Cf.mk _ hm' := Cf.ext hp.symm
    rw [h5, act_natural hCN C.diffeo hr hm', act_scalar hr, hGk]
    simp only [ehD_re]
    rw [integral_re e fun x => Real.sqrt |(G' t x).det| * QEG.Connection.scalar (G' t) x]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show L₀ (jpt 0 (G' t) 0 x) * Real.sqrt |(G' t x).det| = _
    rw [L₀_eq (fun y => by show (_ + t • H y)ᵀ = _; rw [transpose_add, transpose_smul, h3, hFs]) ht, fSq_zero]; ring
  unfold secVar
  rw [key.deriv.deriv_eq]

end QEG.Unification.Chain.Example
