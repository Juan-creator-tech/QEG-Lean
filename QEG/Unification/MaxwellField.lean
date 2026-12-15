module

public import QEG.PaperII.PhaseDivergence

@[expose] public section

/-!
# Gravity and electromagnetism: Maxwell's equations from the action, at field level

Fields on `ℝ⁴`, a constant diagonal metric with signs `e`, a connection `a` of class `C²`
and a continuous current `J`. The density is
`L[a] = -¼ ∑ e_μ e_ν f_{μν}² - ∑ J_ν a_ν`, `f = curv a`.
For a variation `φ` of class `C¹` with compact support the change of the action
`ΔS(s) = ∫ (L[a + sφ] - L[a])` is finite for every `s`.

* `maxwell_first_variation`: `ΔS'(0) = ∫ ∑_ν E_ν φ_ν`, with
  `E_ν = ∑_μ e_μ e_ν ∂_μ f_{μν} - J_ν` (exact quadratic expansion in `s`, then integration by
  parts).
* `maxwell_field_iff`: the first variation vanishes for every smooth compactly supported
  variation if and only if Maxwell's equations `∑_μ e_μ e_ν ∂_μ f_{μν} = J_ν` hold at every
  point (fundamental lemma of the calculus of variations).
-/

namespace QEG.Unification

open MeasureTheory QEG.PaperII

local notation "X" => (Fin 4 → ℝ)

/-- Maxwell density with source. -/
noncomputable def maxDens (e : Fin 4 → ℝ) (J a : Fin 4 → X → ℝ) (x : X) : ℝ :=
  -(1 / 4) * (∑ μ, ∑ ν, e μ * e ν * curv a μ ν x ^ 2) - ∑ ν, J ν x * a ν x

/-- The varied connection `a + s φ`. -/
def vary (a φ : Fin 4 → X → ℝ) (s : ℝ) : Fin 4 → X → ℝ := fun ν y => a ν y + s * φ ν y

/-- Change of the action along the variation. -/
noncomputable def deltaS (e : Fin 4 → ℝ) (J a φ : Fin 4 → X → ℝ) (s : ℝ) : ℝ :=
  ∫ x, (maxDens e J (vary a φ s) x - maxDens e J a x)

/-- Euler–Lagrange expression. -/
noncomputable def EL (e : Fin 4 → ℝ) (J a : Fin 4 → X → ℝ) (ν : Fin 4) (x : X) : ℝ :=
  (∑ μ, e μ * e ν * dd (curv a μ ν) μ x) - J ν x

section Regularity

theorem contDiff_dd {u : X → ℝ} {m n : WithTop ℕ∞} (hu : ContDiff ℝ n u) (hmn : m + 1 ≤ n)
    (μ : Fin 4) : ContDiff ℝ m (dd u μ) := by
  unfold dd
  exact (hu.fderiv_right hmn).clm_apply contDiff_const

theorem contDiff_curv {a : Fin 4 → X → ℝ} {m n : WithTop ℕ∞} (ha : ∀ ν, ContDiff ℝ n (a ν))
    (hmn : m + 1 ≤ n) (μ ν : Fin 4) : ContDiff ℝ m (curv a μ ν) := by
  unfold curv
  exact (contDiff_dd (ha ν) hmn μ).sub (contDiff_dd (ha μ) hmn ν)

theorem hasCompactSupport_dd {u : X → ℝ} (hu : HasCompactSupport u) (μ : Fin 4) :
    HasCompactSupport (dd u μ) :=
  hu.fderiv_apply (𝕜 := ℝ) _

theorem hasCompactSupport_curv {φ : Fin 4 → X → ℝ} (hφ : ∀ ν, HasCompactSupport (φ ν))
    (μ ν : Fin 4) : HasCompactSupport (curv φ μ ν) := by
  unfold curv
  exact (hasCompactSupport_dd (hφ ν) μ).sub (hasCompactSupport_dd (hφ μ) ν)

theorem dd_vary {u v : X → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (s : ℝ)
    (μ : Fin 4) (x : X) : dd (fun y => u y + s * v y) μ x = dd u μ x + s * dd v μ x := by
  unfold dd
  have h : HasFDerivAt (fun y => u y + s * v y) (fderiv ℝ u x + s • fderiv ℝ v x) x :=
    (hu x).hasFDerivAt.add ((hv x).hasFDerivAt.const_mul s)
  rw [h.fderiv]
  simp

theorem curv_vary {a φ : Fin 4 → X → ℝ} (ha : ∀ ν, Differentiable ℝ (a ν))
    (hφ : ∀ ν, Differentiable ℝ (φ ν)) (s : ℝ) (μ ν : Fin 4) (x : X) :
    curv (vary a φ s) μ ν x = curv a μ ν x + s * curv φ μ ν x := by
  unfold curv vary
  rw [dd_vary (ha ν) (hφ ν), dd_vary (ha μ) (hφ μ)]
  ring

end Regularity

/-- Linear part of the change of density. -/
noncomputable def linPart (e : Fin 4 → ℝ) (J a φ : Fin 4 → X → ℝ) (x : X) : ℝ :=
  -(1 / 2) * (∑ μ, ∑ ν, e μ * e ν * curv a μ ν x * curv φ μ ν x) - ∑ ν, J ν x * φ ν x

/-- Quadratic part of the change of density. -/
noncomputable def quadPart (e : Fin 4 → ℝ) (φ : Fin 4 → X → ℝ) (x : X) : ℝ :=
  -(1 / 4) * ∑ μ, ∑ ν, e μ * e ν * curv φ μ ν x ^ 2

theorem dens_expand {e : Fin 4 → ℝ} {J a φ : Fin 4 → X → ℝ}
    (ha : ∀ ν, Differentiable ℝ (a ν)) (hφ : ∀ ν, Differentiable ℝ (φ ν)) (s : ℝ) (x : X) :
    maxDens e J (vary a φ s) x - maxDens e J a x =
      s * linPart e J a φ x + s ^ 2 * quadPart e φ x := by
  unfold maxDens linPart quadPart
  simp_rw [curv_vary ha hφ]
  simp only [vary, Fin.sum_univ_four]
  ring

theorem integrable_of_cs {f : X → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Integrable f := hc.integrable_of_hasCompactSupport hs

/-- Standing hypotheses: `a` of class `C²`, `J` continuous, `φ` of class `C¹` with compact
support. -/
structure Admissible (J a φ : Fin 4 → X → ℝ) : Prop where
  ha : ∀ ν, ContDiff ℝ 2 (a ν)
  hJ : ∀ ν, Continuous (J ν)
  hφ : ∀ ν, ContDiff ℝ 1 (φ ν)
  hφs : ∀ ν, HasCompactSupport (φ ν)

namespace Admissible

variable {J a φ : Fin 4 → X → ℝ} (h : Admissible J a φ)
include h

theorem diff_a (ν : Fin 4) : Differentiable ℝ (a ν) := (h.ha ν).differentiable (by norm_num)
theorem diff_φ (ν : Fin 4) : Differentiable ℝ (φ ν) := (h.hφ ν).differentiable (by norm_num)
theorem curv_a_C1 (μ ν : Fin 4) : ContDiff ℝ 1 (curv a μ ν) :=
  contDiff_curv h.ha (by norm_num) μ ν
theorem cont_curv_a (μ ν : Fin 4) : Continuous (curv a μ ν) :=
  (h.curv_a_C1 μ ν).continuous
theorem cont_curv_φ (μ ν : Fin 4) : Continuous (curv φ μ ν) :=
  (contDiff_curv h.hφ (m := 0) (by norm_num) μ ν).continuous
theorem cont_dd_φ (ν μ : Fin 4) : Continuous (dd (φ ν) μ) :=
  (contDiff_dd (h.hφ ν) (m := 0) (by norm_num) μ).continuous
theorem cont_dd_curv (μ ν : Fin 4) : Continuous (dd (curv a μ ν) μ) :=
  (contDiff_dd (h.curv_a_C1 μ ν) (m := 0) (by norm_num) μ).continuous

theorem int_lin (e : Fin 4 → ℝ) : Integrable (linPart e J a φ) := by
  unfold linPart
  refine Integrable.sub (Integrable.const_mul ?_ _) ?_
  · refine integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ?_
    have c1 := h.cont_curv_a μ ν
    have c2 := h.cont_curv_φ μ ν
    refine integrable_of_cs (by fun_prop) ?_
    exact (hasCompactSupport_curv h.hφs μ ν).mul_left
      (f := fun x => e μ * e ν * curv a μ ν x)
  · refine integrable_finsetSum _ fun ν _ => ?_
    have c1 := h.hJ ν
    have c2 := (h.hφ ν).continuous
    exact integrable_of_cs (by fun_prop) ((h.hφs ν).mul_left (f := J ν))

theorem int_quad (e : Fin 4 → ℝ) : Integrable (quadPart e φ) := by
  unfold quadPart
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ?_
  have c2 := h.cont_curv_φ μ ν
  refine integrable_of_cs (by fun_prop) ?_
  have := (hasCompactSupport_curv h.hφs μ ν).mul_left (f := fun x => e μ * e ν * curv φ μ ν x)
  refine this.mono ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  intro h0; apply hx; simp only [Pi.mul_apply] at h0; rw [pow_two]; linarith [h0]

theorem deltaS_eq (e : Fin 4 → ℝ) (s : ℝ) :
    deltaS e J a φ s = s * (∫ x, linPart e J a φ x) + s ^ 2 * ∫ x, quadPart e φ x := by
  unfold deltaS
  simp_rw [dens_expand h.diff_a h.diff_φ]
  rw [integral_add ((h.int_lin e).const_mul s) ((h.int_quad e).const_mul _)]
  rw [integral_const_mul, integral_const_mul]

theorem deriv_deltaS (e : Fin 4 → ℝ) :
    deriv (deltaS e J a φ) 0 = ∫ x, linPart e J a φ x := by
  set A := ∫ x, linPart e J a φ x
  set B := ∫ x, quadPart e φ x
  have hfun : deltaS e J a φ = fun s => s * A + s ^ 2 * B := funext (h.deltaS_eq e)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => s * A) A 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const A
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * B) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const B
  simpa using (h1.fun_add h2).deriv

theorem int_Fdφ (μ ν : Fin 4) : Integrable (fun x => curv a μ ν x * dd (φ ν) μ x) := by
  have c1 := h.cont_curv_a μ ν
  have c2 := h.cont_dd_φ ν μ
  exact integrable_of_cs (by fun_prop)
    ((hasCompactSupport_dd (h.hφs ν) μ).mul_left (f := curv a μ ν))

theorem int_dFφ (μ ν : Fin 4) : Integrable (fun x => dd (curv a μ ν) μ x * φ ν x) := by
  have c1 := h.cont_dd_curv μ ν
  have c2 := (h.hφ ν).continuous
  exact integrable_of_cs (by fun_prop) ((h.hφs ν).mul_left (f := dd (curv a μ ν) μ))

theorem int_Jφ (ν : Fin 4) : Integrable (fun x => J ν x * φ ν x) := by
  have c1 := h.hJ ν
  have c2 := (h.hφ ν).continuous
  exact integrable_of_cs (by fun_prop) ((h.hφs ν).mul_left (f := J ν))

/-- Integration by parts for one component. -/
theorem ibp (μ ν : Fin 4) :
    ∫ x, curv a μ ν x * dd (φ ν) μ x = -∫ x, dd (curv a μ ν) μ x * φ ν x := by
  have c1 := h.cont_curv_a μ ν
  have c2 := (h.hφ ν).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h.int_dFφ μ ν) (h.int_Fdφ μ ν)
    (integrable_of_cs (by fun_prop) ((h.hφs ν).mul_left (f := curv a μ ν)))
    (fun x _ => ((h.curv_a_C1 μ ν).differentiable (by norm_num)) x)
    (fun x _ => h.diff_φ ν x)

end Admissible

theorem lin_rewrite (e : Fin 4 → ℝ) (J a φ : Fin 4 → X → ℝ) (x : X) :
    linPart e J a φ x =
      -(∑ μ, ∑ ν, e μ * e ν * (curv a μ ν x * dd (φ ν) μ x)) - ∑ ν, J ν x * φ ν x := by
  unfold linPart curv
  simp only [Fin.sum_univ_four]
  ring

theorem EL_rewrite (e : Fin 4 → ℝ) (J a φ : Fin 4 → X → ℝ) (x : X) :
    ∑ ν, EL e J a ν x * φ ν x =
      (∑ μ, ∑ ν, e μ * e ν * (dd (curv a μ ν) μ x * φ ν x)) - ∑ ν, J ν x * φ ν x := by
  unfold EL
  simp only [Fin.sum_univ_four]
  ring

/-- **First variation of the Maxwell action.** -/
theorem maxwell_first_variation {e : Fin 4 → ℝ} {J a φ : Fin 4 → X → ℝ}
    (h : Admissible J a φ) :
    deriv (deltaS e J a φ) 0 = ∫ x, ∑ ν, EL e J a ν x * φ ν x := by
  rw [h.deriv_deltaS e]
  simp_rw [lin_rewrite, EL_rewrite]
  have i1 : Integrable (fun x => ∑ μ, ∑ ν, e μ * e ν * (curv a μ ν x * dd (φ ν) μ x)) :=
    integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ =>
      (h.int_Fdφ μ ν).const_mul _
  have i2 : Integrable (fun x => ∑ μ, ∑ ν, e μ * e ν * (dd (curv a μ ν) μ x * φ ν x)) :=
    integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ =>
      (h.int_dFφ μ ν).const_mul _
  have i3 : Integrable (fun x => ∑ ν, J ν x * φ ν x) :=
    integrable_finsetSum _ fun ν _ => h.int_Jφ ν
  have i1' : Integrable (fun x => -∑ μ, ∑ ν, e μ * e ν * (curv a μ ν x * dd (φ ν) μ x)) := i1.neg
  rw [integral_sub i1' i3, integral_sub i2 i3, integral_neg]
  congr 1
  rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ =>
      (h.int_Fdφ μ ν).const_mul _,
    integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ =>
      (h.int_dFφ μ ν).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [integral_finsetSum _ fun ν _ => (h.int_Fdφ μ ν).const_mul _,
    integral_finsetSum _ fun ν _ => (h.int_dFφ μ ν).const_mul _, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [integral_const_mul, integral_const_mul, h.ibp μ ν]
  ring

theorem continuous_EL {e : Fin 4 → ℝ} {J a : Fin 4 → X → ℝ} (ha : ∀ ν, ContDiff ℝ 2 (a ν))
    (hJ : ∀ ν, Continuous (J ν)) (ν : Fin 4) : Continuous (EL e J a ν) := by
  unfold EL
  have hc : ∀ μ, Continuous (dd (curv a μ ν) μ) := fun μ =>
    (contDiff_dd (contDiff_curv ha (m := 1) (by norm_num) μ ν) (m := 0) (by norm_num) μ).continuous
  fun_prop

/-- **Maxwell's equations from the action.** The first variation of the Maxwell action
vanishes for every smooth compactly supported variation if and only if
`∑_μ e_μ e_ν ∂_μ f_{μν} = J_ν` at every point. -/
theorem maxwell_field_iff {e : Fin 4 → ℝ} {J a : Fin 4 → X → ℝ}
    (ha : ∀ ν, ContDiff ℝ 2 (a ν)) (hJ : ∀ ν, Continuous (J ν)) :
    (∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
        deriv (deltaS e J a φ) 0 = 0) ↔
      ∀ ν x, ∑ μ, e μ * e ν * dd (curv a μ ν) μ x = J ν x := by
  have hEL : (∀ ν x, ∑ μ, e μ * e ν * dd (curv a μ ν) μ x = J ν x) ↔ ∀ ν x, EL e J a ν x = 0 := by
    simp [EL, sub_eq_zero]
  rw [hEL]
  constructor
  · intro H ν0
    have hc := continuous_EL (e := e) ha hJ ν0
    have hae : ∀ᵐ x ∂(volume : Measure X), EL e J a ν0 x = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable ?_
      intro g hg hgs
      let φ : Fin 4 → X → ℝ := fun ν x => if ν = ν0 then g x else 0
      have hφ : ∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν) := fun ν => by
        by_cases hν : ν = ν0
        · simpa [φ, hν] using hg
        · simpa [φ, hν] using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : X => (0 : ℝ))
      have hφs : ∀ ν, HasCompactSupport (φ ν) := fun ν => by
        by_cases hν : ν = ν0
        · simpa [φ, hν] using hgs
        · simp only [φ, hν, ite_false]
          exact HasCompactSupport.zero
      have adm : Admissible J a φ :=
        ⟨ha, hJ, fun ν => (hφ ν).of_le (by exact_mod_cast le_top), hφs⟩
      have := H φ hφ hφs
      rw [maxwell_first_variation adm] at this
      simpa [φ, mul_comm] using this
    have : EL e J a ν0 = fun _ => 0 :=
      (Continuous.ae_eq_iff_eq volume hc continuous_const).mp hae
    exact fun x => congrFun this x
  · intro H φ hφ hφs
    have adm : Admissible J a φ :=
      ⟨ha, hJ, fun ν => (hφ ν).of_le (by exact_mod_cast le_top), hφs⟩
    rw [maxwell_first_variation adm]
    simp [H]

end QEG.Unification
