module

public import QEG.ExternalForce

@[expose] public section

/-!
# QEG, Paper I, Proposition 7.4: the vector and TT blocks carry no `1/r` tail

* `kernel_bound2`: `|1/‖x-y‖ - 1/‖x‖ - ⟪x,y⟫/‖x‖³| ≤ 6R²/‖x‖³` for `‖y‖ ≤ R`, `‖x‖ ≥ 2R`.
* `potential_charge_free`: a compact source with zero charge has potential `O(r⁻²)`.
* `potential_dipole_free`: with zero charge and zero dipole, the potential is `O(r⁻³)`.
* `current_zero`: a static conserved current (`∂_j P^j = 0`) has `∫ P^k = 0`.
* `vector_tail`: each component of the static momentum density sources an `O(r⁻²)`
  potential: the transverse-vector block has no `1/r` tail.
* `tt_tail`: each component of a static conserved stress has zero charge and zero dipole
  (`virial_zero`, `virial_first`), so it sources an `O(r⁻³)` potential: the TT block has no
  `1/r` tail.
-/

namespace QEG.Tail

open MeasureTheory RealInnerProductSpace QEG.Moments

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kernel_bound2 {R : ℝ} (hR : 0 < R) (x y : E) (hy : ‖y‖ ≤ R) (hx : 2 * R ≤ ‖x‖) :
    |1 / ‖x - y‖ - 1 / ‖x‖ - ⟪x, y⟫ / ‖x‖ ^ 3| ≤ 6 * R ^ 2 / ‖x‖ ^ 3 := by
  set a := ‖x‖ with ha
  set b := ‖x - y‖ with hb
  have hapos : 0 < a := by linarith
  have hb1 : a / 2 ≤ b := by
    have := norm_sub_norm_le x y
    have : a - ‖y‖ ≤ b := by
      have h := abs_norm_sub_norm_le x y
      have h2 := norm_sub_norm_le x y
      linarith [abs_le.mp (abs_norm_sub_norm_le x (x - y)), norm_sub_rev x y]
    linarith
  have hb2 : b ≤ 3 * a / 2 := by
    have := norm_sub_le x y
    linarith
  have hbpos : 0 < b := by linarith
  have hab : |a - b| ≤ ‖y‖ := by
    have := abs_norm_sub_norm_le x (x - y)
    simpa [ha, hb] using this
  have hxy : |⟪x, y⟫| ≤ a * R := by
    calc |⟪x, y⟫| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
      _ ≤ a * R := by rw [← ha]; exact mul_le_mul_of_nonneg_left hy hapos.le
  have hb2eq : b ^ 2 = a ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
    rw [hb, ha, @norm_sub_sq_real]
  -- algebraic identity
  have key : 1 / b - 1 / a - ⟪x, y⟫ / a ^ 3 =
      ⟪x, y⟫ * ((a - b) * (2 * a + b)) / (a ^ 3 * b * (a + b)) - ‖y‖ ^ 2 / (a * b * (a + b)) := by
    field_simp
    nlinarith [hb2eq]
  rw [key]
  have hab' : 0 < a + b := by linarith
  have t1 : |⟪x, y⟫ * ((a - b) * (2 * a + b)) / (a ^ 3 * b * (a + b))| ≤ 14 / 3 * R ^ 2 / a ^ 3 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < a ^ 3 * b * (a + b)),
      abs_of_pos (by linarith : 0 < 2 * a + b)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : |⟪x, y⟫| * (|a - b| * (2 * a + b)) ≤ a * R * (R * (7 * a / 2)) := by
      apply mul_le_mul hxy _ (by positivity) (by positivity)
      have hc1 : 2 * a + b ≤ 7 * a / 2 := by linarith [hb2]
      have hc2 : 0 ≤ 2 * a + b := by linarith [hbpos, hapos]
      exact mul_le_mul (hab.trans hy) hc1 hc2 hR.le
    have h2 : 14 / 3 * R ^ 2 * (a ^ 3 * b * (a + b)) ≥ a * R * (R * (7 * a / 2)) * a ^ 3 := by
      have hbb : (a / 2) * (3 * a / 2) ≤ b * (a + b) :=
        mul_le_mul hb1 (by linarith) (by positivity) hbpos.le
      have hpos : 0 ≤ 14 / 3 * R ^ 2 * a ^ 3 := by positivity
      have := mul_le_mul_of_nonneg_left hbb hpos
      nlinarith [this]
    nlinarith [pow_pos hapos 3]
  have t2 : |‖y‖ ^ 2 / (a * b * (a + b))| ≤ 4 / 3 * R ^ 2 / a ^ 3 := by
    rw [abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
    have hbb : (a / 2) * (3 * a / 2) ≤ b * (a + b) :=
      mul_le_mul hb1 (by linarith) (by positivity) hbpos.le
    have e1 := mul_le_mul_of_nonneg_right hy2 (by positivity : (0 : ℝ) ≤ a ^ 3)
    have e2 := mul_le_mul_of_nonneg_left hbb (by positivity : (0 : ℝ) ≤ 4 / 3 * R ^ 2 * a)
    nlinarith [e1, e2]
  calc |⟪x, y⟫ * ((a - b) * (2 * a + b)) / (a ^ 3 * b * (a + b)) - ‖y‖ ^ 2 / (a * b * (a + b))|
      ≤ |⟪x, y⟫ * ((a - b) * (2 * a + b)) / (a ^ 3 * b * (a + b))| + |‖y‖ ^ 2 / (a * b * (a + b))| :=
        abs_sub _ _
    _ ≤ 14 / 3 * R ^ 2 / a ^ 3 + 4 / 3 * R ^ 2 / a ^ 3 := add_le_add t1 t2
    _ = 6 * R ^ 2 / a ^ 3 := by ring

end Kernel

section Potentials

/-- The kernel remainder after the monopole and dipole terms. -/
noncomputable def ker2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) : ℝ :=
  1 / ‖x - y‖ - 1 / ‖x‖ - ⟪x, y⟫ / ‖x‖ ^ 3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]

theorem hasCompactSupport_ball {ρ : E → ℝ} {R : ℝ} (hsupp : ∀ y, R < ‖y‖ → ρ y = 0) :
    HasCompactSupport ρ := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) R)
  intro y hy
  apply hsupp
  simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy

/-- **A source with zero charge has an `O(r⁻²)` potential.** -/
theorem potential_charge_free {ρ : E → ℝ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → ρ y = 0) (hQ : ∫ y, ρ y ∂μ = 0) (x : E) (hx : 2 * R ≤ ‖x‖) :
    |∫ y, ρ y / ‖x - y‖ ∂μ| ≤ 2 * R * (∫ y, |ρ y| ∂μ) / ‖x‖ ^ 2 := by
  have := potential_tail (μ := μ) hρ hR hsupp x hx
  rwa [hQ, zero_div, sub_zero] at this

/-- **A source with zero charge and zero dipole has an `O(r⁻³)` potential.** -/
theorem potential_dipole_free {ρ : E → ℝ} (hρ : Continuous ρ) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ y, R < ‖y‖ → ρ y = 0) (hQ : ∫ y, ρ y ∂μ = 0)
    (hd : ∫ y, ρ y • y ∂μ = 0) (x : E) (hx : 2 * R ≤ ‖x‖) :
    |∫ y, ρ y / ‖x - y‖ ∂μ| ≤ 6 * R ^ 2 * (∫ y, |ρ y| ∂μ) / ‖x‖ ^ 3 := by
  have hc := hasCompactSupport_ball hsupp
  have hρi : Integrable ρ μ := hρ.integrable_of_hasCompactSupport hc
  have hxpos : 0 < ‖x‖ := by linarith
  have hpt : ∀ y, |ρ y * ker2 x y| ≤ |ρ y| * (6 * R ^ 2 / ‖x‖ ^ 3) := by
    intro y
    rw [abs_mul]
    by_cases hy : ‖y‖ ≤ R
    · exact mul_le_mul_of_nonneg_left (by unfold ker2; exact kernel_bound2 hR x y hy hx) (abs_nonneg _)
    · rw [hsupp y (not_le.mp hy)]; simp
  have hmeas : AEStronglyMeasurable (fun y => ρ y * ker2 x y) μ := by
    apply Measurable.aestronglyMeasurable
    unfold ker2
    exact hρ.measurable.mul (((measurable_const.div (continuous_const.sub continuous_id).norm.measurable).sub
      measurable_const).sub ((continuous_const.inner continuous_id).measurable.div_const _))
  have hKi : Integrable (fun y => ρ y * ker2 x y) μ :=
    Integrable.mono' ((hρi.abs).mul_const _) hmeas
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hpt y)
  have hvi : Integrable (fun y => ρ y • y) μ :=
    (hρ.smul continuous_id).integrable_of_hasCompactSupport (hc.smul_right)
  have hinner : ∫ y, ρ y * (⟪x, y⟫ / ‖x‖ ^ 3) ∂μ = 0 := by
    have : (fun y => ρ y * (⟪x, y⟫ / ‖x‖ ^ 3)) = fun y => ⟪x, ρ y • y⟫ / ‖x‖ ^ 3 := by
      funext y; rw [inner_smul_right]; ring
    rw [this, integral_div, integral_inner hvi x, hd, inner_zero_right, zero_div]
  have hsplit : ∫ y, ρ y / ‖x - y‖ ∂μ = ∫ y, ρ y * ker2 x y ∂μ := by
    have h1 : (fun y => ρ y / ‖x - y‖) =
        fun y => ρ y * ker2 x y + (ρ y * (1 / ‖x‖) + ρ y * (⟪x, y⟫ / ‖x‖ ^ 3)) := by
      funext y; simp only [ker2]; ring
    have hi2 : Integrable (fun y => ρ y * (1 / ‖x‖)) μ := hρi.mul_const _
    have hi3 : Integrable (fun y => ρ y * (⟪x, y⟫ / ‖x‖ ^ 3)) μ :=
      (hρ.mul ((continuous_const.inner continuous_id).div_const _)).integrable_of_hasCompactSupport
        hc.mul_right
    have hi23 : Integrable (fun y => ρ y * (1 / ‖x‖) + ρ y * (⟪x, y⟫ / ‖x‖ ^ 3)) μ := hi2.add hi3
    rw [h1, integral_add hKi hi23, integral_add hi2 hi3, integral_mul_const, hQ, hinner]
    ring
  rw [hsplit]
  calc |∫ y, ρ y * ker2 x y ∂μ| ≤ ∫ y, |ρ y * ker2 x y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, |ρ y| * (6 * R ^ 2 / ‖x‖ ^ 3) ∂μ := integral_mono hKi.abs ((hρi.abs).mul_const _) hpt
    _ = 6 * R ^ 2 * (∫ y, |ρ y| ∂μ) / ‖x‖ ^ 3 := by rw [integral_mul_const]; ring

end Potentials

/-! ## The blocks -/

section Blocks

variable {D : ℕ}

/-- A static conserved current: `C¹`, compactly supported, `∂_j P^j = 0`. -/
structure StaticCurrent (K : Set (Fin D → ℝ)) (P : (Fin D → ℝ) → Fin D → ℝ) : Prop where
  compact : IsCompact K
  smooth : ∀ j, ContDiff ℝ 1 (fun x => P x j)
  supp : ∀ x j, x ∉ K → P x j = 0
  cons : ∀ x, ∑ j, fderiv ℝ (fun y => P y j) x (e j) = 0

/-- **`∫ P^k = 0`** for a static conserved current. -/
theorem current_zero {K : Set (Fin D → ℝ)} {P : (Fin D → ℝ) → Fin D → ℝ}
    (hP : StaticCurrent K P) (k : Fin D) : ∫ x, P x k = 0 := by
  have hcs : ∀ j, HasCompactSupport (fun x => P x j) := fun j =>
    HasCompactSupport.intro hP.compact (fun x hx => hP.supp x j hx)
  have h0 : ∫ x, x k * ∑ j, fderiv ℝ (fun y => P y j) x (e j) = 0 := by simp [hP.cons]
  rw [show (fun x : Fin D → ℝ => x k * ∑ j, fderiv ℝ (fun y => P y j) x (e j)) =
      fun x => ∑ j, x k * fderiv ℝ (fun y => P y j) x (e j) by funext x; rw [Finset.mul_sum]] at h0
  rw [integral_finsetSum] at h0
  · rw [Finset.sum_congr rfl (fun j _ => integral_coord_mul_fderiv (hP.smooth j) (hcs j) k j)] at h0
    simp only [e, Pi.single_apply, neg_mul, Finset.sum_neg_distrib] at h0
    rw [Finset.sum_eq_single k] at h0
    · simpa using h0
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro j _
    exact ((continuous_apply k).mul ((hP.smooth j).continuous_fderiv one_ne_zero
      |>.clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hcs j).fderiv_apply (𝕜 := ℝ) (e j)).mul_left

theorem transfer_integral (f : (Fin D → ℝ) → ℝ) :
    ∫ y : EuclideanSpace ℝ (Fin D), f (WithLp.ofLp y) = ∫ x, f x :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin D)).integral_comp' f

/-- **The transverse-vector block has no `1/r` tail.** Each component of a static
conserved momentum density, supported in the Euclidean ball of radius `R`, sources a
potential bounded by `2R ∫|P^i| / ‖x‖²`. -/
theorem vector_tail {K : Set (Fin D → ℝ)} {P : (Fin D → ℝ) → Fin D → ℝ}
    (hP : StaticCurrent K P) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin D → ℝ, R < ‖WithLp.toLp 2 x‖ → ∀ j, P x j = 0)
    (i : Fin D) (x : EuclideanSpace ℝ (Fin D)) (hx : 2 * R ≤ ‖x‖) :
    |∫ y : EuclideanSpace ℝ (Fin D), P (WithLp.ofLp y) i / ‖x - y‖| ≤
      2 * R * (∫ y : EuclideanSpace ℝ (Fin D), |P (WithLp.ofLp y) i|) / ‖x‖ ^ 2 := by
  apply potential_charge_free (μ := volume) ((hP.smooth i).continuous.comp (PiLp.continuous_ofLp 2 _)) hR
  · intro y hy; exact hsupp (WithLp.ofLp y) (by simpa using hy) i
  · exact (transfer_integral (fun x => P x i)).trans (current_zero hP i)
  · exact hx

/-- **The TT block has no `1/r` tail.** Each component of a static conserved stress,
supported in the Euclidean ball of radius `R`, has zero charge and zero dipole, and
sources a potential bounded by `6R² ∫|S^{ij}| / ‖x‖³`. -/
theorem tt_tail {K : Set (Fin D → ℝ)} {S : (Fin D → ℝ) → Fin D → Fin D → ℝ}
    (hS : StaticStress K S) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : Fin D → ℝ, R < ‖WithLp.toLp 2 x‖ → ∀ i j, S x i j = 0)
    (i j : Fin D) (x : EuclideanSpace ℝ (Fin D)) (hx : 2 * R ≤ ‖x‖) :
    |∫ y : EuclideanSpace ℝ (Fin D), S (WithLp.ofLp y) i j / ‖x - y‖| ≤
      6 * R ^ 2 * (∫ y : EuclideanSpace ℝ (Fin D), |S (WithLp.ofLp y) i j|) / ‖x‖ ^ 3 := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin D) => S (WithLp.ofLp y) i j :=
    (hS.smooth i j).continuous.comp (PiLp.continuous_ofLp 2 _)
  have hsupp' : ∀ y : EuclideanSpace ℝ (Fin D), R < ‖y‖ → S (WithLp.ofLp y) i j = 0 :=
    fun y hy => hsupp (WithLp.ofLp y) (by simpa using hy) i j
  apply potential_dipole_free (μ := volume) hcont hR hsupp'
  · exact (transfer_integral (fun x => S x i j)).trans (virial_zero hS i j)
  · -- the dipole vanishes componentwise
    have hc := hasCompactSupport_ball (E := EuclideanSpace ℝ (Fin D)) hsupp'
    have hvi : Integrable (fun y : EuclideanSpace ℝ (Fin D) => S (WithLp.ofLp y) i j • y) :=
      (hcont.smul continuous_id).integrable_of_hasCompactSupport hc.smul_right
    ext m
    have hm := (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm hvi
    have e1 : (∫ y : EuclideanSpace ℝ (Fin D), S (WithLp.ofLp y) i j • y) m = ∫ y : EuclideanSpace ℝ (Fin D),
        S (WithLp.ofLp y) i j * (WithLp.ofLp y) m := by
      exact hm.symm
    rw [e1, show (0 : EuclideanSpace ℝ (Fin D)) m = 0 from rfl]
    rw [transfer_integral (fun x => S x i j * x m)]
    rw [show (fun x : Fin D → ℝ => S x i j * x m) = fun x => x m * S x i j by funext x; ring]
    exact virial_first hS m i j
  · exact hx

end Blocks

end QEG.Tail
