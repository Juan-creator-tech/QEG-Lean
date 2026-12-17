module

public import QEG.PaperIII.SphereMoments

/-!
# Paper III: the normalized direction measure `dΩ/4π` is isotropic

The normalized direction measure is the cone measure of the unit ball: the image of Lebesgue
measure on the ball `B = {x : Σ xᵢ² < 1}` under the radial projection `x ↦ x/|x|`, divided by
`vol(B)`. It is a probability measure carried by the unit sphere and invariant under every
orthogonal matrix, so it satisfies `IsotropicDirections`, and every moment formula of
`SphereMoments` holds for it (`uniform_moments`).
-/

@[expose] public section

open MeasureTheory Matrix

namespace QEG.PaperIII

/-- Squared Euclidean norm. -/
def sqn (x : Fin 3 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The open unit ball. -/
def unitBall : Set (Fin 3 → ℝ) := {x | sqn x < 1}

/-- Radial projection onto the unit sphere. -/
noncomputable def radial (x : Fin 3 → ℝ) : Fin 3 → ℝ := (Real.sqrt (sqn x))⁻¹ • x

/-- The normalized direction measure `dΩ/4π`. -/
noncomputable def uniformDirections : Measure (Fin 3 → ℝ) :=
  (volume unitBall)⁻¹ • (volume.restrict unitBall).map radial

theorem sqn_eq_dot (x : Fin 3 → ℝ) : sqn x = x ⬝ᵥ x := by
  simp only [sqn, dotProduct, sq]

theorem sqn_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ * A = 1) (x : Fin 3 → ℝ) :
    sqn (A *ᵥ x) = sqn x := by
  rw [sqn_eq_dot, sqn_eq_dot, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA,
    one_mulVec, dotProduct_comm]

theorem radial_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ * A = 1) (x : Fin 3 → ℝ) :
    radial (A *ᵥ x) = A *ᵥ radial x := by
  simp only [radial, sqn_orthogonal A hA, mulVec_smul]

theorem radial_measurable : Measurable radial := by
  unfold radial sqn; fun_prop

theorem sqn_continuous : Continuous sqn := by
  unfold sqn; fun_prop

theorem sqn_radial (x : Fin 3 → ℝ) (hx : x ≠ 0) : sqn (radial x) = 1 := by
  have hpos : 0 < sqn x := by
    rcases (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)) : 0 ≤ sqn x).eq_or_lt with h | h
    · exfalso; apply hx; funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h.symm i
        (Finset.mem_univ i)
      simpa using this
    · exact h
  have hs : Real.sqrt (sqn x) ^ 2 = sqn x := Real.sq_sqrt hpos.le
  have hs0 : Real.sqrt (sqn x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [radial, sqn, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [← sqn, inv_pow, hs]
  exact inv_mul_cancel₀ hpos.ne'

theorem volume_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ * A = 1) :
    (volume : Measure (Fin 3 → ℝ)).map (fun x => A *ᵥ x) = volume := by
  have hdet : A.det ^ 2 = 1 := by
    have := congrArg det hA; rw [det_mul, det_transpose, det_one] at this; nlinarith [this]
  have habs : |A.det| = 1 := by
    have := sq_abs A.det; rw [hdet] at this
    nlinarith [abs_nonneg A.det, sq_nonneg (|A.det| - 1), sq_nonneg (|A.det| + 1)]
  have hne : LinearMap.det A.mulVecLin ≠ 0 := by
    rw [det_mulVecLin]; intro h; rw [h, abs_zero] at habs; exact zero_ne_one habs
  have := Real.map_linearMap_volume_pi_eq_smul_volume_pi hne
  rw [det_mulVecLin, abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul] at this
  have hf : (⇑A.mulVecLin) = fun x => A *ᵥ x := by funext x; exact mulVecLin_apply A x
  rwa [hf] at this

theorem unitBall_measurable : MeasurableSet unitBall :=
  measurableSet_lt sqn_continuous.measurable measurable_const

theorem unitBall_preimage (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ * A = 1) :
    (fun x => A *ᵥ x) ⁻¹' unitBall = unitBall := by
  ext x; simp only [Set.mem_preimage, unitBall, Set.mem_ofPred_eq, sqn_orthogonal A hA]

theorem restrict_orthogonal (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : Aᵀ * A = 1) :
    ((volume : Measure (Fin 3 → ℝ)).restrict unitBall).map (fun x => A *ᵥ x) =
      volume.restrict unitBall := by
  have hm : Measurable fun x : Fin 3 → ℝ => A *ᵥ x := (Continuous.measurable (by fun_prop))
  have := Measure.restrict_map (μ := (volume : Measure (Fin 3 → ℝ))) hm unitBall_measurable
  rw [volume_orthogonal A hA, unitBall_preimage A hA] at this
  exact this.symm

theorem unitBall_volume_ne_zero : volume unitBall ≠ 0 := by
  have hopen : IsOpen unitBall := isOpen_lt sqn_continuous continuous_const
  exact (hopen.measure_pos volume ⟨0, by simp [unitBall, sqn]⟩).ne'

theorem unitBall_volume_ne_top : volume unitBall ≠ ⊤ := by
  have hsub : unitBall ⊆ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : x i ^ 2 ≤ sqn x :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : x i ^ 2 ≤ 1 := le_trans this (le_of_lt hx)
    rw [Real.norm_eq_abs]; exact (sq_le_one_iff_abs_le_one _).mp h1
  exact ((Metric.isBounded_closedBall.subset hsub).measure_lt_top).ne

theorem uniform_isotropic : IsotropicDirections uniformDirections := by
  have hN := radial_measurable
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [uniformDirections, smul_apply, Measure.map_apply hN MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel unitBall_volume_ne_zero unitBall_volume_ne_top
  · apply Measure.ae_smul_measure
    rw [ae_map_iff hN.aemeasurable (measurableSet_eq_fun (by fun_prop)
      measurable_const)]
    apply ae_restrict_of_ae
    have h0 : ∀ᵐ x ∂(volume : Measure (Fin 3 → ℝ)), x ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    have := sqn_radial x hx
    simpa [sqn] using this
  · intro A hA
    have hm : Measurable fun x : Fin 3 → ℝ => A *ᵥ x := (Continuous.measurable (by fun_prop))
    simp only [uniformDirections]
    have hcomm : (fun x => A *ᵥ x) ∘ radial = radial ∘ (fun x => A *ᵥ x) := by
      funext x; simp only [Function.comp_apply, radial_orthogonal A hA]
    rw [Measure.map_smul _ hm.aemeasurable, Measure.map_map hm hN, hcomm,
      ← Measure.map_map hN hm, restrict_orthogonal A hA]

/-- The moments of `dΩ/4π`. -/
theorem uniform_moments (a b c d : Fin 3) :
    ∫ n, n a * n b ∂uniformDirections = (if a = b then 1 / 3 else 0) ∧
    ∫ n, n a * n b * n c * n d ∂uniformDirections =
      ((if a = b then 1 else 0) * (if c = d then 1 else 0) +
        (if a = c then 1 else 0) * (if b = d then 1 else 0) +
        (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 15 :=
  ⟨second_moment_tensor uniform_isotropic a b, fourth_moment_tensor uniform_isotropic a b c d⟩

end QEG.PaperIII
