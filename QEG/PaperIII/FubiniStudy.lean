module

public import QEG.PaperIII.PhaseCell

/-!
# Paper III, Lemma 6.7: the Fubini–Study measure of the compact phase cell

The Fubini–Study measure of `ℙ(W) ≃ ℂℙ¹`, lifted to the unit sphere `S³ ⊂ W = ℂ²`, is the cone
measure of the unit ball of `ℂ²` normalized to total mass `π` (the Hopf base is the round sphere
of radius `1/2`, of area `π`). It is carried by `S³`, has mass `π` and is invariant under `U(2)`,
because a unitary matrix, as a real-linear map of `ℝ⁴`, has determinant `|det U|² = 1`.
Therefore the coherent-frame contraction holds for it: `T_cell = (π/2) I`, `Tr T_cell = π`
(`fubiniStudy_frame`).
-/

@[expose] public section

open Matrix MeasureTheory

namespace QEG.PaperIII.Phase

/-- Squared Hermitian norm `Σ |ψᵢ|²`. -/
noncomputable def sqc (ψ : W) : ℝ := ∑ i, ‖ψ i‖ ^ 2

/-- The open unit ball of `ℂ²`. -/
def ballC : Set W := {ψ | sqc ψ < 1}

/-- Radial projection onto `S³`. -/
noncomputable def radialC (ψ : W) : W := (Real.sqrt (sqc ψ))⁻¹ • ψ

/-- The Fubini–Study measure lifted to `S³`, of total mass `π`. -/
noncomputable def fubiniStudy : Measure W :=
  (ENNReal.ofReal Real.pi * (volume ballC)⁻¹) • (volume.restrict ballC).map radialC

theorem star_dot_self (ψ : W) : star ψ ⬝ᵥ ψ = (sqc ψ : ℂ) := by
  simp only [dotProduct, Pi.star_apply, sqc, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

theorem sqc_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) (ψ : W) :
    sqc (U *ᵥ ψ) = sqc ψ := by
  have h : star (U *ᵥ ψ) ⬝ᵥ (U *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
      show star U * U = 1 from hU.1, one_mulVec]
  rw [star_dot_self, star_dot_self] at h
  exact_mod_cast h

theorem sqc_continuous : Continuous sqc := by unfold sqc; fun_prop

theorem radialC_measurable : Measurable radialC := by
  unfold radialC
  exact ((sqc_continuous.measurable.sqrt).inv).smul measurable_id

theorem radialC_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ)
    (ψ : W) : radialC (U *ᵥ ψ) = U *ᵥ radialC ψ := by
  simp only [radialC, sqc_unitary U hU, mulVec_smul]

theorem sqc_radialC (ψ : W) (hψ : ψ ≠ 0) : sqc (radialC ψ) = 1 := by
  have hpos : 0 < sqc ψ := by
    rcases (Finset.sum_nonneg (fun i _ => sq_nonneg ‖ψ i‖) : 0 ≤ sqc ψ).eq_or_lt with h | h
    · exfalso; apply hψ; funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖ψ j‖)).mp h.symm i
        (Finset.mem_univ i)
      simpa using this
    · exact h
  have hs : Real.sqrt (sqc ψ) ^ 2 = sqc ψ := Real.sq_sqrt hpos.le
  simp only [radialC, sqc, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← Finset.mul_sum]
  rw [← sqc, inv_pow, hs]
  exact inv_mul_cancel₀ hpos.ne'

theorem volumeC_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    (volume : Measure W).map (fun ψ => U *ᵥ ψ) = volume := by
  have hdet : Complex.normSq U.det = 1 := by
    have h := Unitary.star_mul_self_of_mem (det_of_mem_unitary hU)
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self] at h
    exact_mod_cast h
  have hreal : LinearMap.det (U.mulVecLin.restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars, det_mulVecLin, Algebra.norm_complex_apply, hdet]
  have hne : LinearMap.det (U.mulVecLin.restrictScalars ℝ) ≠ 0 := by rw [hreal]; norm_num
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure W) hne
  rw [hreal, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at this
  have hf : (⇑(U.mulVecLin.restrictScalars ℝ)) = fun ψ => U *ᵥ ψ := by
    funext ψ; rfl
  rwa [hf] at this

theorem ballC_measurable : MeasurableSet ballC :=
  measurableSet_lt sqc_continuous.measurable measurable_const

theorem ballC_preimage (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    (fun ψ => U *ᵥ ψ) ⁻¹' ballC = ballC := by
  ext ψ; simp only [Set.mem_preimage, ballC, Set.mem_ofPred_eq, sqc_unitary U hU]

theorem restrictC_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ((volume : Measure W).restrict ballC).map (fun ψ => U *ᵥ ψ) = volume.restrict ballC := by
  have hm : Measurable fun ψ : W => U *ᵥ ψ := (Continuous.measurable (by fun_prop))
  have := Measure.restrict_map (μ := (volume : Measure W)) hm ballC_measurable
  rw [volumeC_unitary U hU, ballC_preimage U hU] at this
  exact this.symm

theorem ballC_volume_ne_zero : volume ballC ≠ 0 := by
  have hopen : IsOpen ballC := isOpen_lt sqc_continuous continuous_const
  exact (hopen.measure_pos volume ⟨0, by simp [ballC, sqc]⟩).ne'

theorem ballC_volume_ne_top : volume ballC ≠ ⊤ := by
  have hsub : ballC ⊆ Metric.closedBall (0 : W) 1 := by
    intro ψ hψ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : ‖ψ i‖ ^ 2 ≤ sqc ψ :=
      Finset.single_le_sum (f := fun j => ‖ψ j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : ‖ψ i‖ ^ 2 ≤ 1 := le_trans this (le_of_lt hψ)
    nlinarith [norm_nonneg (ψ i)]
  exact ((Metric.isBounded_closedBall.subset hsub).measure_lt_top).ne

theorem fubiniStudy_mass : fubiniStudy Set.univ = ENNReal.ofReal Real.pi := by
  simp only [fubiniStudy, smul_apply, Measure.map_apply radialC_measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
  rw [mul_assoc, ENNReal.inv_mul_cancel ballC_volume_ne_zero ballC_volume_ne_top, mul_one]

instance : IsFiniteMeasure fubiniStudy :=
  ⟨by rw [fubiniStudy_mass]; exact ENNReal.ofReal_lt_top⟩

theorem fubiniStudy_real_mass : fubiniStudy.real Set.univ = Real.pi := by
  rw [measureReal_def, fubiniStudy_mass, ENNReal.toReal_ofReal Real.pi_pos.le]

theorem fubiniStudy_sphere : ∀ᵐ ψ ∂fubiniStudy, star ψ ⬝ᵥ ψ = 1 := by
  apply Measure.ae_smul_measure
  rw [ae_map_iff radialC_measurable.aemeasurable (measurableSet_eq_fun (by fun_prop)
    measurable_const)]
  apply ae_restrict_of_ae
  have h0 : ∀ᵐ ψ ∂(volume : Measure W), ψ ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    rw [volume_pi, Measure.pi_singleton]
    simp
  filter_upwards [h0] with ψ hψ
  rw [star_dot_self, sqc_radialC ψ hψ, Complex.ofReal_one]

theorem fubiniStudy_unitary (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    fubiniStudy.map (U *ᵥ ·) = fubiniStudy := by
  have hm : Measurable fun ψ : W => U *ᵥ ψ := (Continuous.measurable (by fun_prop))
  have hN := radialC_measurable
  simp only [fubiniStudy]
  have hcomm : (fun ψ => U *ᵥ ψ) ∘ radialC = radialC ∘ (fun ψ => U *ᵥ ψ) := by
    funext ψ; simp only [Function.comp_apply, radialC_unitary U hU]
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hN, hcomm,
    ← Measure.map_map hN hm, restrictC_unitary U hU]

/-- The coherent-frame contraction for the Fubini–Study measure: `T_cell = (π/2) I`. -/
theorem fubiniStudy_frame :
    ∫ ψ, ψ 0 * star (ψ 0) ∂fubiniStudy = (Real.pi / 2 : ℝ) ∧
    ∫ ψ, ψ 1 * star (ψ 1) ∂fubiniStudy = (Real.pi / 2 : ℝ) ∧
    ∫ ψ, ψ 0 * star (ψ 1) ∂fubiniStudy = 0 ∧ ∫ ψ, ψ 1 * star (ψ 0) ∂fubiniStudy = 0 :=
  frame_contraction fubiniStudy_real_mass fubiniStudy_sphere fubiniStudy_unitary

end QEG.PaperIII.Phase
