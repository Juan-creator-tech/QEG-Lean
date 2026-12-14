module

public import QEG.Green

@[expose] public section

/-!
# QEG, Paper I, Prop. 7.4: the fundamental solution `1/(4πr)` of `-Δ` (part 2)

`G_ε(y) = 1/(4π √(‖y‖² + ε²))` is smooth for `ε ≠ 0`, and its Laplacian, computed as
`Σᵢ ∂ᵢ∂ᵢ G_ε` with Fréchet derivatives along the coordinate vectors, is `-η_ε(‖y‖)`.

* `fderiv_Geps`: `∂_v G_ε(y) = -⟪y,v⟫ / (4π s √s)`, `s = ‖y‖² + ε²`.
* `fderiv2_Geps`: `∂_v∂_v G_ε(x) = (3⟪x,v⟫² - ‖v‖² s) / (4π s² √s)`.
* `laplacian_Geps`: `Σᵢ ∂ᵢ∂ᵢ G_ε = -η_ε`.
* `ibp_dir2`, `green_eps`: for every `C²` compactly supported `f`, `∫ G_ε Δf = -∫ η_ε f`.
-/

namespace QEG.Green

open MeasureTheory Filter Topology Real Set InnerProductSpace

noncomputable def Geps (ε : ℝ) (y : E3) : ℝ := 1 / (4 * π * √(‖y‖ ^ 2 + ε ^ 2))

theorem contDiff_Geps {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 2 (Geps ε) := by
  have hs : ∀ y : E3, ‖y‖ ^ 2 + ε ^ 2 ≠ 0 := fun y => by positivity
  have h1 : ContDiff ℝ 2 (fun y : E3 => √(‖y‖ ^ 2 + ε ^ 2)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt hs
  exact contDiff_const.div (contDiff_const.mul h1) (fun y => by
    have : 0 < √(‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity)

theorem line_sq (x v : E3) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

theorem line_inner (x v : E3) (t : ℝ) : ⟪x + t • v, v⟫_ℝ = ⟪x, v⟫_ℝ + t * ‖v‖ ^ 2 := by
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp

/-- The Fréchet derivative along `v` is the derivative along the line. -/
theorem fderiv_eq_of_line {f : E3 → ℝ} {y v : E3} {d : ℝ} (hf : DifferentiableAt ℝ f y)
    (h : HasDerivAt (fun t : ℝ => f (y + t • v)) d 0) : fderiv ℝ f y v = d := by
  have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hf' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hl).unique h

theorem quad_pos (x v : E3) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    0 < ‖x‖ ^ 2 + 2 * t * ⟪x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 + ε ^ 2 := by
  rw [← line_sq]; positivity

theorem hasDerivAt_quad' (a b c : ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => a + 2 * t * b + t ^ 2 * c) (2 * b + 2 * t * c) t := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * b) (2 * b) t := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using ((hasDerivAt_id t).const_mul (2 * b))
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * c) (2 * t * c) t := by
    simpa using (hasDerivAt_pow 2 t).mul_const c
  convert ((hasDerivAt_const t a).add h1).add h2 using 1; ring

/-- One-variable core: derivative of `1/(4π√(a + 2tb + t²c + ε²))` at `0`. -/
theorem hasDerivAt_invsqrt_line (a b c ε : ℝ) (hs : 0 < a + ε ^ 2) :
    HasDerivAt (fun t : ℝ => 1 / (4 * π * √((a + 2 * t * b + t ^ 2 * c) + ε ^ 2)))
      (-b / (4 * π * ((a + ε ^ 2) * √(a + ε ^ 2)))) 0 := by
  have hP : HasDerivAt (fun t : ℝ => (a + 2 * t * b + t ^ 2 * c) + ε ^ 2) (2 * b) 0 := by
    simpa using (hasDerivAt_quad' a b c 0).add_const (ε ^ 2)
  have hqpos : 0 < √(a + ε ^ 2) := Real.sqrt_pos.mpr hs
  have hq := hP.sqrt (by simp; exact hs.ne')
  have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (hq.const_mul (4 * π)) (by
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact (mul_pos (by positivity) hqpos).ne'))
  refine hd.congr_deriv ?_
  have hsq : √(a + ε ^ 2) ^ 2 = a + ε ^ 2 := Real.sq_sqrt hs.le
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub]
  field_simp
  linear_combination b * hsq

/-- **First derivative.** -/
theorem fderiv_Geps {ε : ℝ} (hε : ε ≠ 0) (y v : E3) :
    fderiv ℝ (Geps ε) y v =
      -⟪y, v⟫_ℝ / (4 * π * ((‖y‖ ^ 2 + ε ^ 2) * √(‖y‖ ^ 2 + ε ^ 2))) := by
  apply fderiv_eq_of_line ((contDiff_Geps hε).differentiable (by norm_num) y)
  have hfun : (fun t : ℝ => Geps ε (y + t • v)) = fun t =>
      1 / (4 * π * √((‖y‖ ^ 2 + 2 * t * ⟪y, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) + ε ^ 2)) := by
    funext t; simp only [Geps, line_sq]
  rw [hfun]
  exact hasDerivAt_invsqrt_line _ _ _ _ (by positivity)

/-- One-variable core of the second derivative. -/
theorem hasDerivAt_g1_line (a b c ε : ℝ) (hs : 0 < a + ε ^ 2) :
    HasDerivAt (fun t : ℝ => -(b + t * c) /
        (4 * π * (((a + 2 * t * b + t ^ 2 * c) + ε ^ 2) * √((a + 2 * t * b + t ^ 2 * c) + ε ^ 2))))
      ((3 * b ^ 2 - c * (a + ε ^ 2)) / (4 * π * ((a + ε ^ 2) ^ 2 * √(a + ε ^ 2)))) 0 := by
  have hP : HasDerivAt (fun t : ℝ => (a + 2 * t * b + t ^ 2 * c) + ε ^ 2) (2 * b) 0 := by
    simpa using (hasDerivAt_quad' a b c 0).add_const (ε ^ 2)
  have hqpos : 0 < √(a + ε ^ 2) := Real.sqrt_pos.mpr hs
  have hq := hP.sqrt (by simp; exact hs.ne')
  have hN : HasDerivAt (fun t : ℝ => -(b + t * c)) (-c) 0 := by
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const c).const_add b).fun_neg).congr_deriv (by simp)
  have hD := (hP.fun_mul hq).const_mul (4 * π)
  have hd := hN.fun_div hD (by
    simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact (mul_pos (by positivity) (mul_pos hs hqpos)).ne')
  refine hd.congr_deriv ?_
  have hsq : √(a + ε ^ 2) ^ 2 = a + ε ^ 2 := Real.sq_sqrt hs.le
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_sub]
  field_simp
  linear_combination (-b ^ 2) * hsq

theorem differentiable_g1 {ε : ℝ} (hε : ε ≠ 0) (v : E3) :
    Differentiable ℝ (fun y => fderiv ℝ (Geps ε) y v) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (Geps ε)) := (contDiff_Geps hε).fderiv_right (by norm_num)
  exact (h.clm_apply contDiff_const).differentiable (by norm_num)

/-- **Second derivative.** -/
theorem fderiv2_Geps {ε : ℝ} (hε : ε ≠ 0) (x v : E3) :
    fderiv ℝ (fun y => fderiv ℝ (Geps ε) y v) x v =
      (3 * ⟪x, v⟫_ℝ ^ 2 - ‖v‖ ^ 2 * (‖x‖ ^ 2 + ε ^ 2)) /
        (4 * π * ((‖x‖ ^ 2 + ε ^ 2) ^ 2 * √(‖x‖ ^ 2 + ε ^ 2))) := by
  apply fderiv_eq_of_line (differentiable_g1 hε v x)
  have hfun : (fun t : ℝ => fderiv ℝ (Geps ε) (x + t • v) v) = fun t =>
      -(⟪x, v⟫_ℝ + t * ‖v‖ ^ 2) /
        (4 * π * (((‖x‖ ^ 2 + 2 * t * ⟪x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) + ε ^ 2) *
          √((‖x‖ ^ 2 + 2 * t * ⟪x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) + ε ^ 2))) := by
    funext t; rw [fderiv_Geps hε, line_inner, line_sq]
  rw [hfun]
  exact hasDerivAt_g1_line _ _ _ _ (by positivity)

/-- The Laplacian as the sum of second derivatives along the coordinate vectors. -/
noncomputable def lap (f : E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)

/-- **`Δ G_ε = -η_ε`.** -/
theorem laplacian_Geps {ε : ℝ} (hε : ε ≠ 0) (x : E3) : lap (Geps ε) x = -η ε ‖x‖ := by
  have hn : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    fun i => (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i
  simp only [lap, fderiv2_Geps hε, EuclideanSpace.inner_single_right, one_mul, hn, one_pow]
  rw [← Finset.sum_div]
  have hx : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [conj_trivial, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, η]
  have hs : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hq : 0 < √(‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hs
  field_simp
  ring

/-! ## Integration by parts against a test function -/

theorem continuous_fderiv_apply {u : E3 → ℝ} (hu : ContDiff ℝ 1 u) (v : E3) :
    Continuous (fun x => fderiv ℝ u x v) :=
  ((contDiff_one_iff_fderiv.mp hu).2).clm_apply continuous_const

/-- One integration by parts along `v`, against a compactly supported `w`. -/
theorem ibp_dir {u w : E3 → ℝ} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w)
    (hcs : HasCompactSupport w) (v : E3) :
    ∫ x, u x * fderiv ℝ w x v = -∫ x, fderiv ℝ u x v * w x := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((continuous_fderiv_apply hu v).mul hw.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  · exact (hu.continuous.mul (continuous_fderiv_apply hw v)).integrable_of_hasCompactSupport
      (hcs.fderiv_apply (𝕜 := ℝ) v).mul_left
  · exact (hu.continuous.mul hw.continuous).integrable_of_hasCompactSupport hcs.mul_left
  · exact fun x _ => (hu.differentiable one_ne_zero) x
  · exact fun x _ => (hw.differentiable one_ne_zero) x

/-- Two integrations by parts along `v`: `∫ u ∂_v∂_v f = ∫ (∂_v∂_v u) f`. -/
theorem ibp_dir2 {u f : E3 → ℝ} (hu : ContDiff ℝ 2 u) (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (v : E3) :
    ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ u y v) x v * f x := by
  have hu1 : ContDiff ℝ 1 (fun y => fderiv ℝ u y v) :=
    (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hf1 : ContDiff ℝ 1 (fun y => fderiv ℝ f y v) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  rw [ibp_dir (hu.of_le (by norm_num)) hf1 (hcs.fderiv_apply (𝕜 := ℝ) v) v,
    ibp_dir hu1 (hf.of_le (by norm_num)) hcs v, neg_neg]

/-- **Green's identity for the regularized kernel.** For every `C²` compactly supported `f`,
`∫ G_ε Δf = -∫ η_ε f`. -/
theorem green_eps {ε : ℝ} (hε : ε ≠ 0) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) :
    ∫ x, Geps ε x * lap f x = -∫ x, η ε ‖x‖ * f x := by
  have hG := contDiff_Geps hε
  have hint1 : ∀ i : Fin 3, Integrable (fun x => Geps ε x *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)) := by
    intro i
    have hf1 : ContDiff ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hG.continuous.mul (continuous_fderiv_apply hf1 _)).integrable_of_hasCompactSupport
      ((hcs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _).mul_left
  have hint2 : ∀ i : Fin 3, Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ (Geps ε) y
      (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) * f x) := by
    intro i
    have hu1 : ContDiff ℝ 1 (fun y => fderiv ℝ (Geps ε) y (EuclideanSpace.single i 1)) :=
      (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact ((continuous_fderiv_apply hu1 _).mul hf.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  simp only [lap, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hint1 i)]
  simp only [ibp_dir2 hG hf hcs]
  rw [← integral_finsetSum _ (fun i _ => hint2 i), ← integral_neg]
  congr 1; funext x
  rw [← Finset.sum_mul]
  have := laplacian_Geps hε x
  simp only [lap] at this
  rw [this]; ring

end QEG.Green
