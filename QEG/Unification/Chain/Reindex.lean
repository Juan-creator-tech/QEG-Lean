module

public import QEG.Unification.Chain.Selection
public import QEG.PaperI.EHAction

/-!
# The scalar density in a renumbered chart, and the second derivative along a line

`reG`: a metric field in a renumbered chart; `ehD_re`: its scalar density; `integral_re`: its integral. `secVar_line`: the second derivative of a `C²` function along a line.
`act_scalar`: the action of `QEG.PaperI.EHAction` is the integral of the scalar density.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.TT QEG.Connection QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.EH QEG.PaperII Filter Topology

variable {n : ℕ}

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
theorem act_scalar {h : Cf n} (hh : h ∈ RegS n) :
    act h = ∫ y, Real.sqrt |(toPi (cmp h) y).det| * QEG.Connection.scalar (toPi (cmp h)) y := by
  rw [act_pi, integral_Ld (metric_cmp hh) (constOff_cmp h)]

/-! ### renumbering -/

section reindex
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)

/-- a metric in the renumbered chart -/
def reG (G : (κ → ℝ) → Matrix κ κ ℝ) : (ι → ℝ) → Matrix ι ι ℝ := fun y => (G fun i => y (e.symm i)).submatrix e e

theorem pd_re (F : (κ → ℝ) → ℝ) (μ : ι) (y : ι → ℝ) : pd (fun y : ι → ℝ => F fun i => y (e.symm i)) μ y = pd F (e μ) fun i => y (e.symm i) := by
  let L : (ι → ℝ) ≃L[ℝ] (κ → ℝ) := (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toContinuousLinearEquiv
  have h : pd (fun y => F (L y)) μ y = fderiv ℝ F (L y) (L (Pi.single μ 1)) := by
    unfold pd
    show fderiv ℝ (F ∘ L) y _ = _
    rw [L.comp_right_fderiv]; rfl
  refine h.trans ?_
  have h2 : L (Pi.single μ 1) = Pi.single (e μ) 1 := by
    funext i
    show (Pi.single μ (1 : ℝ) : ι → ℝ) (e.symm i) = _
    simp only [Pi.single_apply, Equiv.symm_apply_eq]
  rw [h2]; rfl

theorem chr_re (G : (κ → ℝ) → Matrix κ κ ℝ) (y : ι → ℝ) (ρ μ ν : ι) : christoffel (reG e G) y ρ μ ν = christoffel G (fun i => y (e.symm i)) (e ρ) (e μ) (e ν) := by
  unfold christoffel
  congr 1
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : ∀ a b μ, pd (fun y => reG e G y a b) μ y = pd (fun y => G y (e a) (e b)) (e μ) fun i => y (e.symm i) := fun a b μ => pd_re e (fun z => G z (e a) (e b)) μ y
  rw [h1, h1, h1]
  congr 1
  show ((G _).submatrix e e)⁻¹ ρ σ = _
  rw [inv_submatrix_equiv]; rfl

theorem ehD_re (G : (κ → ℝ) → Matrix κ κ ℝ) (y : ι → ℝ) :
    Real.sqrt |(reG e G y).det| * QEG.Connection.scalar (reG e G) y =
      Real.sqrt |(G fun i => y (e.symm i)).det| * QEG.Connection.scalar G fun i => y (e.symm i) := by
  have h0 : (reG e G y).det = (G fun i => y (e.symm i)).det := det_submatrix_equiv_self e _
  have h1 : ∀ ρ μ ν κ', pd (fun y => christoffel (reG e G) y ρ μ ν) κ' y = pd (fun y => christoffel G y (e ρ) (e μ) (e ν)) (e κ') fun i => y (e.symm i) := fun ρ μ ν κ' => by
    simp only [chr_re]
    exact pd_re e (fun z => christoffel G z (e ρ) (e μ) (e ν)) κ' y
  have h2 : ∀ ρ σ μ ν, riemann (reG e G) y ρ σ μ ν = riemann G (fun i => y (e.symm i)) (e ρ) (e σ) (e μ) (e ν) := fun ρ σ μ ν => by
    unfold riemann
    rw [h1, h1]
    congr 1
    rw [← e.sum_comp]
    exact Finset.sum_congr rfl fun l _ => by simp only [chr_re]
  rw [h0]
  congr 1
  unfold QEG.Connection.scalar ricci
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [← e.sum_comp]
  simp only [h2]
  congr 1
  show ((G _).submatrix e e)⁻¹ σ ν = _
  rw [inv_submatrix_equiv]; rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem integral_re (F : (κ → ℝ) → ℝ) : ∫ y : ι → ℝ, F (fun i => y (e.symm i)) = ∫ x, F x := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : κ => ℝ) e
  rw [← h.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine congrArg F (funext fun i => ?_)
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, e.symm_apply_apply]

end reindex

end QEG.Unification.Chain
