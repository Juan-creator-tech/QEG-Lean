module

public import Mathlib
public import QEG.Green4

/-!
# Paper IV: `e^{-m r}/(4π r)` is the fundamental solution of `-Δ + m²` in `ℝ³`

The Yukawa analogue of Paper I's `QEG.Green.fundamental_solution`, by the same regularization:
`Y_ε(y) = e^{-m s}/(4π s)` with `s = √(‖y‖² + ε²)`.

* `fderiv_Ym`, `fderiv2_Ym`, `lap_Ym`: `(-Δ + m²) Y_ε = η_ε · w_ε`, with the Paper I
  approximate identity `η_ε` and the weight `w_ε = e^{-m s}(1 + m s + m² s²/3) ∈ [0, 1]`.
* `green_Ym`: `∫ Y_ε (-Δf + m² f) = ∫ η_ε w_ε f` for `C²` compactly supported `f`.
* `tendsto_right_Ym`, `tendsto_left_Ym`: the two limits `ε → 0`.
* **`yukawa_fundamental_solution`**: `∫ G_m (-Δf + m² f) = f(0)`, `G_m = e^{-m r}/(4π r)`;
  centred version `yukawa_fundamental_solution_at`.
* **`yukawa_potential_weak`**: `u = G_m * ρ` solves `(-Δ + m²) u = ρ` weakly.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set InnerProductSpace QEG.Green

namespace QEG.PaperIV

/-- Radial profile and its first two derivatives. -/
noncomputable def yφ (m s : ℝ) : ℝ := exp (-m * s) / (4 * π * s)
noncomputable def yφ1 (m s : ℝ) : ℝ := -(1 + m * s) * exp (-m * s) / (4 * π * s ^ 2)
noncomputable def yφ2 (m s : ℝ) : ℝ :=
  (m ^ 2 * s ^ 2 + 2 * m * s + 2) * exp (-m * s) / (4 * π * s ^ 3)

lemma hasDerivAt_yφ (m : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (yφ m) (yφ1 m s) s := by
  have he := ((hasDerivAt_id' s).const_mul (-m)).exp
  have := he.div ((hasDerivAt_id' s).const_mul (4 * π)) (mul_pos (by positivity) hs).ne'
  refine this.congr_deriv ?_
  simp only [yφ1]; field_simp; ring

lemma hasDerivAt_yφ1 (m : ℝ) {s : ℝ} (hs : 0 < s) : HasDerivAt (yφ1 m) (yφ2 m s) s := by
  have he := ((hasDerivAt_id' s).const_mul (-m)).exp
  have h1 : HasDerivAt (fun r => -(1 + m * r)) (-m) s := by
    have := (((hasDerivAt_id' s).const_mul m).const_add 1).neg
    convert this using 1; ring
  have hd : HasDerivAt (fun r : ℝ => 4 * π * r ^ 2) (4 * π * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul (4 * π)
  have := (h1.mul he).div hd (mul_pos (by positivity) (pow_pos hs 2)).ne'
  refine this.congr_deriv ?_
  simp only [Pi.mul_apply, yφ2]; field_simp; ring

/-- The regularized Yukawa kernel. -/
noncomputable def Ym (m ε : ℝ) (y : E3) : ℝ := yφ m √(‖y‖ ^ 2 + ε ^ 2)

theorem contDiff_Ym (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) : ContDiff ℝ 2 (Ym m ε) := by
  have hs : ∀ y : E3, ‖y‖ ^ 2 + ε ^ 2 ≠ 0 := fun y => by positivity
  have h1 : ContDiff ℝ 2 (fun y : E3 => √(‖y‖ ^ 2 + ε ^ 2)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt hs
  unfold Ym yφ
  refine (Real.contDiff_exp.comp (contDiff_const.mul h1)).div (contDiff_const.mul h1) (fun y => ?_)
  have : 0 < √(‖y‖ ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Line core, first derivative. -/
lemma line1 (m a b c ε : ℝ) (hs : 0 < a + ε ^ 2) :
    HasDerivAt (fun t : ℝ => yφ m √((a + 2 * t * b + t ^ 2 * c) + ε ^ 2))
      (yφ1 m √(a + ε ^ 2) * (b / √(a + ε ^ 2))) 0 := by
  have hP : HasDerivAt (fun t : ℝ => (a + 2 * t * b + t ^ 2 * c) + ε ^ 2) (2 * b) 0 := by
    simpa using (hasDerivAt_quad' a b c 0).add_const (ε ^ 2)
  have hq := hP.sqrt (by simp; exact hs.ne')
  have hqpos : 0 < √(a + ε ^ 2) := Real.sqrt_pos.mpr hs
  have h0 : √((a + 2 * 0 * b + 0 ^ 2 * c) + ε ^ 2) = √(a + ε ^ 2) := by simp
  rw [h0] at hq
  have := (hasDerivAt_yφ m hqpos).comp_of_eq (x := (0 : ℝ)) hq (by simp)
  refine this.congr_deriv ?_
  field_simp

/-- Line core, second derivative. -/
lemma line2 (m a b c ε : ℝ) (hs : 0 < a + ε ^ 2) :
    HasDerivAt (fun t : ℝ => yφ1 m √((a + 2 * t * b + t ^ 2 * c) + ε ^ 2) *
        ((b + t * c) / √((a + 2 * t * b + t ^ 2 * c) + ε ^ 2)))
      (yφ2 m √(a + ε ^ 2) * (b / √(a + ε ^ 2)) ^ 2 +
        yφ1 m √(a + ε ^ 2) * (c / √(a + ε ^ 2) - b ^ 2 / √(a + ε ^ 2) ^ 3)) 0 := by
  have hP : HasDerivAt (fun t : ℝ => (a + 2 * t * b + t ^ 2 * c) + ε ^ 2) (2 * b) 0 := by
    simpa using (hasDerivAt_quad' a b c 0).add_const (ε ^ 2)
  have hq := hP.sqrt (by simp; exact hs.ne')
  have hqpos : 0 < √(a + ε ^ 2) := Real.sqrt_pos.mpr hs
  have h0 : √((a + 2 * 0 * b + 0 ^ 2 * c) + ε ^ 2) = √(a + ε ^ 2) := by simp
  rw [h0] at hq
  have hq' : HasDerivAt (fun t : ℝ => √((a + 2 * t * b + t ^ 2 * c) + ε ^ 2))
      (b / √(a + ε ^ 2)) 0 := by
    refine hq.congr_deriv ?_; field_simp
  have hA := (hasDerivAt_yφ1 m hqpos).comp_of_eq (x := (0 : ℝ)) hq' (by simp)
  have hN : HasDerivAt (fun t : ℝ => b + t * c) c 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add b
  have hB := hN.div hq' (by rw [h0]; exact hqpos.ne')
  have := hA.mul hB
  refine this.congr_deriv ?_
  simp only [Pi.div_apply, Function.comp_apply]
  rw [h0]
  simp only [zero_mul, add_zero]
  field_simp

/-- **First derivative** of `Y_ε` along `v`. -/
theorem fderiv_Ym (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) (y v : E3) :
    fderiv ℝ (Ym m ε) y v =
      yφ1 m √(‖y‖ ^ 2 + ε ^ 2) * (⟪y, v⟫_ℝ / √(‖y‖ ^ 2 + ε ^ 2)) := by
  apply fderiv_eq_of_line ((contDiff_Ym m hε).differentiable (by norm_num) y)
  have hfun : (fun t : ℝ => Ym m ε (y + t • v)) = fun t =>
      yφ m √((‖y‖ ^ 2 + 2 * t * ⟪y, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) + ε ^ 2) := by
    funext t; simp only [Ym, line_sq]
  rw [hfun]
  exact line1 m _ _ _ _ (by positivity)

theorem differentiable_Ym1 (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) (v : E3) :
    Differentiable ℝ (fun y => fderiv ℝ (Ym m ε) y v) := by
  have h : ContDiff ℝ 1 (fderiv ℝ (Ym m ε)) := (contDiff_Ym m hε).fderiv_right (by norm_num)
  exact (h.clm_apply contDiff_const).differentiable (by norm_num)

/-- **Second derivative** of `Y_ε` along `v`. -/
theorem fderiv2_Ym (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) (x v : E3) :
    fderiv ℝ (fun y => fderiv ℝ (Ym m ε) y v) x v =
      yφ2 m √(‖x‖ ^ 2 + ε ^ 2) * (⟪x, v⟫_ℝ / √(‖x‖ ^ 2 + ε ^ 2)) ^ 2 +
        yφ1 m √(‖x‖ ^ 2 + ε ^ 2) * (‖v‖ ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) -
          ⟪x, v⟫_ℝ ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ 3) := by
  apply fderiv_eq_of_line (differentiable_Ym1 m hε v x)
  have hfun : (fun t : ℝ => fderiv ℝ (Ym m ε) (x + t • v) v) = fun t =>
      yφ1 m √((‖x‖ ^ 2 + 2 * t * ⟪x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) + ε ^ 2) *
        ((⟪x, v⟫_ℝ + t * ‖v‖ ^ 2) /
          √((‖x‖ ^ 2 + 2 * t * ⟪x, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) + ε ^ 2)) := by
    funext t; rw [fderiv_Ym m hε, line_inner, line_sq]
  rw [hfun]
  exact line2 m _ _ _ _ (by positivity)

/-- The weight `w_ε = e^{-m s}(1 + m s + m² s²/3)`. -/
noncomputable def yw (m s : ℝ) : ℝ := exp (-m * s) * (1 + m * s + m ^ 2 * s ^ 2 / 3)

/-- **`Δ Y_ε = m² Y_ε - η_ε w_ε`**. -/
theorem lap_Ym (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) (x : E3) :
    lap (Ym m ε) x = m ^ 2 * Ym m ε x - η ε ‖x‖ * yw m √(‖x‖ ^ 2 + ε ^ 2) := by
  have hn : ∀ i : Fin 3, ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 :=
    fun i => (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i
  simp only [lap, fderiv2_Ym m hε, EuclideanSpace.inner_single_right, one_mul, hn, one_pow]
  have hx : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [conj_trivial, div_pow, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.sum_div, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  set s := √(‖x‖ ^ 2 + ε ^ 2) with hs_def
  have hq : 0 < s := Real.sqrt_pos.mpr hs
  have hsq : s ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := Real.sq_sqrt hs.le
  have hη : η ε ‖x‖ = 3 * ε ^ 2 / (4 * π * s ^ 5) := by
    unfold η; rw [← hs_def, ← hsq]; ring
  simp only [Ym, yφ, yφ1, yφ2, yw, hη, ← hs_def]
  have hx2 : ‖x‖ ^ 2 = s ^ 2 - ε ^ 2 := by rw [hsq]; ring
  rw [hx2]
  field_simp
  ring

/-- Green's identity for the regularized Yukawa kernel: `∫ Y_ε Δf = ∫ (Δ Y_ε) f`. -/
theorem green_lap_Ym (m : ℝ) {ε : ℝ} (hε : ε ≠ 0) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) :
    ∫ x, Ym m ε x * lap f x = ∫ x, lap (Ym m ε) x * f x := by
  have hG := contDiff_Ym m hε
  have hint1 : ∀ i : Fin 3, Integrable (fun x => Ym m ε x *
      fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1)) := by
    intro i
    have hf1 : ContDiff ℝ 1 (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact (hG.continuous.mul (continuous_fderiv_apply hf1 _)).integrable_of_hasCompactSupport
      ((hcs.fderiv_apply (𝕜 := ℝ) _).fderiv_apply (𝕜 := ℝ) _).mul_left
  have hint2 : ∀ i : Fin 3, Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ (Ym m ε) y
      (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) * f x) := by
    intro i
    have hu1 : ContDiff ℝ 1 (fun y => fderiv ℝ (Ym m ε) y (EuclideanSpace.single i 1)) :=
      (hG.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    exact ((continuous_fderiv_apply hu1 _).mul hf.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  simp only [lap, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hint1 i), integral_finsetSum _ (fun i _ => hint2 i)]
  simp only [ibp_dir2 hG hf hcs]

lemma yw_bounds {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) : 0 ≤ yw m s ∧ |yw m s - 1| ≤ m * s := by
  have hx : 0 ≤ m * s := mul_nonneg hm hs
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have he : 0 < exp (-m * s) := exp_pos _
  have hprod : exp (-m * s) * exp (m * s) = 1 := by rw [← Real.exp_add]; simp
  have hw1 : yw m s ≤ 1 := by
    unfold yw
    have : 1 + m * s + m ^ 2 * s ^ 2 / 3 ≤ exp (m * s) := by nlinarith
    calc exp (-m * s) * (1 + m * s + m ^ 2 * s ^ 2 / 3) ≤ exp (-m * s) * exp (m * s) :=
          mul_le_mul_of_nonneg_left this he.le
      _ = 1 := hprod
  have hw0 : exp (-m * s) ≤ yw m s := by
    unfold yw
    have : (1 : ℝ) ≤ 1 + m * s + m ^ 2 * s ^ 2 / 3 := by nlinarith
    nlinarith
  have he1 : 1 - m * s ≤ exp (-m * s) := by
    have := Real.add_one_le_exp (-m * s); linarith
  refine ⟨le_trans he.le hw0, ?_⟩
  rw [abs_le]; constructor <;> linarith

/-- **The right side.** `∫ η_ε w_ε f → f(0)` as `ε → 0`. -/
theorem tendsto_right_Ym {m : ℝ} (hm : 0 ≤ m) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) :
    Tendsto (fun ε => ∫ x, η ε ‖x‖ * yw m √(‖x‖ ^ 2 + ε ^ 2) * f x) (𝓝[≠] 0) (𝓝 (f 0)) := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hf.continuous
  have h1 := tendsto_eta hf hcs
  have hlim : Tendsto (fun ε : ℝ => M * m * (3 * |ε|)) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => M * m * (3 * |ε|)) (𝓝 0) (𝓝 (M * m * (3 * |0|))) :=
      (continuous_const.mul (continuous_const.mul continuous_abs)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε => ∫ x, η ε ‖x‖ * (yw m √(‖x‖ ^ 2 + ε ^ 2) - 1) * f x)
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun ε => norm_nonneg _) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : ε ≠ 0 := hε
    have hbound : ∀ x : E3, ‖η ε ‖x‖ * (yw m √(‖x‖ ^ 2 + ε ^ 2) - 1) * f x‖ ≤
        M * m * (η ε ‖x‖ * ‖x‖ + |ε| * η ε ‖x‖) := by
      intro x
      have hη : 0 ≤ η ε ‖x‖ := by unfold η; positivity
      have hs0 : 0 ≤ √(‖x‖ ^ 2 + ε ^ 2) := Real.sqrt_nonneg _
      have hsle : √(‖x‖ ^ 2 + ε ^ 2) ≤ ‖x‖ + |ε| := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [norm_nonneg x, abs_nonneg ε, sq_abs ε]
      have hw := (yw_bounds hm hs0).2
      have hfx := hM x
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hη]
      calc η ε ‖x‖ * |yw m √(‖x‖ ^ 2 + ε ^ 2) - 1| * ‖f x‖
          ≤ η ε ‖x‖ * (m * (‖x‖ + |ε|)) * M := by
            gcongr
            exact hw.trans (mul_le_mul_of_nonneg_left hsle hm)
        _ = M * m * (η ε ‖x‖ * ‖x‖ + |ε| * η ε ‖x‖) := by ring
    have hint : Integrable (fun x : E3 => M * m * (η ε ‖x‖ * ‖x‖ + |ε| * η ε ‖x‖)) :=
      ((integrable_eta_norm hε).add ((integrable_eta hε).const_mul _)).const_mul _
    calc ‖∫ x, η ε ‖x‖ * (yw m √(‖x‖ ^ 2 + ε ^ 2) - 1) * f x‖
        ≤ ∫ x, M * m * (η ε ‖x‖ * ‖x‖ + |ε| * η ε ‖x‖) :=
          norm_integral_le_of_norm_le hint (Eventually.of_forall hbound)
      _ = M * m * (3 * |ε|) := by
          rw [integral_const_mul, integral_add (integrable_eta_norm hε)
            ((integrable_eta hε).const_mul _), integral_const_mul, integral_eta_norm hε,
            integral_eta hε]; ring
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : ε ≠ 0 := hε
  have hc : Continuous (fun x : E3 => yw m √(‖x‖ ^ 2 + ε ^ 2)) := by
    unfold yw; fun_prop
  have hi1 : Integrable (fun x : E3 => η ε ‖x‖ * f x) :=
    ((continuous_eta hε).mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
  have hi2 : Integrable (fun x : E3 => η ε ‖x‖ * (yw m √(‖x‖ ^ 2 + ε ^ 2) - 1) * f x) :=
    (((continuous_eta hε).mul (hc.sub continuous_const)).mul hf.continuous).integrable_of_hasCompactSupport
      hcs.mul_left
  rw [← integral_add hi1 hi2]
  congr 1; funext x; ring

/-- The Yukawa kernel `G_m(x) = e^{-m‖x‖}/(4π‖x‖)`. -/
noncomputable def Gm (m : ℝ) (x : E3) : ℝ := exp (-m * ‖x‖) / (4 * π * ‖x‖)

theorem Ym_le {m ε : ℝ} (hm : 0 ≤ m) {x : E3} (hx : x ≠ 0) : |Ym m ε x| ≤ G0 x := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : ‖x‖ ≤ √(‖x‖ ^ 2 + ε ^ 2) := by
    have := Real.abs_le_sqrt (x := ‖x‖) (y := ‖x‖ ^ 2 + ε ^ 2) (by nlinarith [sq_nonneg ε])
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have hq : 0 < √(‖x‖ ^ 2 + ε ^ 2) := lt_of_lt_of_le hn hle
  have he : exp (-m * √(‖x‖ ^ 2 + ε ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  rw [Ym, yφ, G0, abs_of_nonneg (by positivity)]
  calc exp (-m * √(‖x‖ ^ 2 + ε ^ 2)) / (4 * π * √(‖x‖ ^ 2 + ε ^ 2))
      ≤ 1 / (4 * π * √(‖x‖ ^ 2 + ε ^ 2)) := by gcongr
    _ ≤ 1 / (4 * π * ‖x‖) := one_div_le_one_div_of_le (by positivity) (by nlinarith [Real.pi_pos])

theorem tendsto_Ym (m : ℝ) {x : E3} (hx : x ≠ 0) :
    Tendsto (fun ε => Ym m ε x) (𝓝[≠] 0) (𝓝 (Gm m x)) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : Tendsto (fun ε : ℝ => √(‖x‖ ^ 2 + ε ^ 2)) (𝓝 0) (𝓝 (√(‖x‖ ^ 2 + 0 ^ 2))) :=
    ((continuous_const.add (continuous_pow 2)).sqrt).tendsto 0
  rw [show √(‖x‖ ^ 2 + (0 : ℝ) ^ 2) = ‖x‖ by simp [Real.sqrt_sq hn.le]] at h1
  have h3 : Tendsto (fun ε : ℝ => Real.exp (-m * √(‖x‖ ^ 2 + ε ^ 2))) (𝓝 0)
      (𝓝 (Real.exp (-m * ‖x‖))) := (Real.continuous_exp.tendsto _).comp (h1.const_mul (-m))
  have h2 := h3.div (h1.const_mul (4 * π)) (by positivity)
  show Tendsto (fun ε => Real.exp (-m * √(‖x‖ ^ 2 + ε ^ 2)) / (4 * π * √(‖x‖ ^ 2 + ε ^ 2)))
    (𝓝[≠] 0) (𝓝 (Real.exp (-m * ‖x‖) / (4 * π * ‖x‖)))
  exact h2.mono_left nhdsWithin_le_nhds

/-- **The left side.** `∫ Y_ε g → ∫ G_m g` for continuous compactly supported `g`. -/
theorem tendsto_left_Ym {m : ℝ} (hm : 0 ≤ m) {g : E3 → ℝ} (hg : Continuous g)
    (hcs : HasCompactSupport g) :
    Tendsto (fun ε => ∫ x, Ym m ε x * g x) (𝓝[≠] 0) (𝓝 (∫ x, Gm m x * g x)) := by
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hg
  obtain ⟨R, hR⟩ := hcs.isCompact.isBounded.subset_closedBall 0
  have hzero : ∀ x : E3, R < ‖x‖ → g x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => M * (if ‖x‖ ≤ R then G0 x else 0)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (((contDiff_Ym m hε).continuous).mul hg).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with x hx
    have hx : x ≠ 0 := hx
    have hG := Ym_le (ε := ε) hm hx
    have hG0 : 0 ≤ G0 x := by unfold G0; positivity
    rw [Real.norm_eq_abs, abs_mul]
    split_ifs with h
    · have := hM x
      rw [Real.norm_eq_abs] at this
      nlinarith [abs_nonneg (g x), abs_nonneg (Ym m ε x)]
    · rw [hzero x (by linarith), abs_zero, mul_zero, mul_zero]
  · exact (integrable_G0_cut R).const_mul M
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : E3))] with x hx
    exact (tendsto_Ym m hx).mul_const _

/-- **`e^{-m r}/(4π r)` is the fundamental solution of `-Δ + m²` in `ℝ³`** (`m ≥ 0`): for every
`C²` compactly supported `f`, `∫ G_m (-Δf + m² f) = f(0)`. -/
theorem yukawa_fundamental_solution {m : ℝ} (hm : 0 ≤ m) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) :
    ∫ x, Gm m x * (-lap f x + m ^ 2 * f x) = f 0 := by
  have hgc : Continuous (fun x => -lap f x + m ^ 2 * f x) :=
    (continuous_lap hf).neg.add (continuous_const.mul hf.continuous)
  have hgs : HasCompactSupport (fun x => -lap f x + m ^ 2 * f x) :=
    (hasCompactSupport_lap hcs).neg.add hcs.mul_left
  have h1 := tendsto_left_Ym hm hgc hgs
  have h2 : Tendsto (fun ε => ∫ x, Ym m ε x * (-lap f x + m ^ 2 * f x)) (𝓝[≠] 0) (𝓝 (f 0)) := by
    refine (tendsto_right_Ym hm hf hcs).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : ε ≠ 0 := hε
    have hG := contDiff_Ym m hε
    have hi1 : Integrable (fun x => Ym m ε x * lap f x) :=
      (hG.continuous.mul (continuous_lap hf)).integrable_of_hasCompactSupport
        (hasCompactSupport_lap hcs).mul_left
    have hi2 : Integrable (fun x => Ym m ε x * (m ^ 2 * f x)) :=
      (hG.continuous.mul (continuous_const.mul hf.continuous)).integrable_of_hasCompactSupport
        hcs.mul_left.mul_left
    have e1 : (fun x => Ym m ε x * (-lap f x + m ^ 2 * f x)) =
        fun x => -(Ym m ε x * lap f x) + Ym m ε x * (m ^ 2 * f x) := by funext x; ring
    symm
    have hi1n : Integrable (fun x => -(Ym m ε x * lap f x)) := hi1.neg
    rw [e1, integral_add hi1n hi2, integral_neg, green_lap_Ym m hε hf hcs]
    simp only [lap_Ym m hε]
    have hc : Continuous (fun x : E3 => η ε ‖x‖ * yw m √(‖x‖ ^ 2 + ε ^ 2)) := by
      have : Continuous (fun x : E3 => yw m √(‖x‖ ^ 2 + ε ^ 2)) := by unfold yw; fun_prop
      exact (continuous_eta hε).mul this
    have hi3 : Integrable (fun x => m ^ 2 * Ym m ε x * f x) :=
      ((continuous_const.mul hG.continuous).mul hf.continuous).integrable_of_hasCompactSupport
        hcs.mul_left
    have hi4 : Integrable (fun x => η ε ‖x‖ * yw m √(‖x‖ ^ 2 + ε ^ 2) * f x) :=
      (hc.mul hf.continuous).integrable_of_hasCompactSupport hcs.mul_left
    have e2 : (fun x => (m ^ 2 * Ym m ε x - η ε ‖x‖ * yw m √(‖x‖ ^ 2 + ε ^ 2)) * f x) =
        fun x => m ^ 2 * Ym m ε x * f x - η ε ‖x‖ * yw m √(‖x‖ ^ 2 + ε ^ 2) * f x := by
      funext x; ring
    rw [e2, integral_sub hi3 hi4]
    have e3 : ∫ x, Ym m ε x * (m ^ 2 * f x) = ∫ x, m ^ 2 * Ym m ε x * f x := by
      congr 1; funext x; ring
    rw [e3]; ring
  exact tendsto_nhds_unique h1 h2

/-- The fundamental solution of `-Δ + m²`, centred at `y`. -/
theorem yukawa_fundamental_solution_at {m : ℝ} (hm : 0 ≤ m) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hcs : HasCompactSupport f) (y : E3) :
    ∫ x, Gm m (x - y) * (-lap f x + m ^ 2 * f x) = f y := by
  have hf' : ContDiff ℝ 2 (fun z => f (z + y)) := hf.comp (contDiff_id.add contDiff_const)
  have hcs' : HasCompactSupport (fun z => f (z + y)) :=
    hcs.comp_homeomorph (Homeomorph.addRight y)
  have h := yukawa_fundamental_solution hm hf' hcs'
  rw [lap_translate] at h
  simp only [zero_add] at h
  rw [← h, ← integral_sub_right_eq_self
    (fun x => Gm m x * (-lap f (x + y) + m ^ 2 * f (x + y))) y]
  simp only [sub_add_cancel]

theorem measurable_Gm (m : ℝ) : Measurable (Gm m) := by
  unfold Gm
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_norm)).div
    (measurable_const.mul measurable_norm)

theorem Gm_abs_le {m : ℝ} (hm : 0 ≤ m) (z : E3) : |Gm m z| ≤ G0 z := by
  unfold Gm G0
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : Real.exp (-m * ‖z‖) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  rw [abs_of_nonneg (by positivity)]
  calc Real.exp (-m * ‖z‖) / (4 * π * ‖z‖) ≤ 1 / (4 * π * ‖z‖) := by gcongr
    _ = 1 / (4 * π * ‖z‖) := rfl

/-- **The Yukawa potential solves `(-Δ + m²) u = ρ` weakly.** For a continuous compactly
supported source `ρ`, `u(x) = ∫ G_m(x - y) ρ(y) dy` satisfies `∫ u (-Δf + m² f) = ∫ ρ f`. -/
theorem yukawa_potential_weak {m : ℝ} (hm : 0 ≤ m) {ρ : E3 → ℝ} (hρ : Continuous ρ)
    (hρs : HasCompactSupport ρ) {f : E3 → ℝ} (hf : ContDiff ℝ 2 f) (hcs : HasCompactSupport f) :
    ∫ x, (∫ y, Gm m (x - y) * ρ y) * (-lap f x + m ^ 2 * f x) = ∫ y, ρ y * f y := by
  set g : E3 → ℝ := fun x => -lap f x + m ^ 2 * f x with hg_def
  have hc : Continuous g := (continuous_lap hf).neg.add (continuous_const.mul hf.continuous)
  have hcs' : HasCompactSupport g := (hasCompactSupport_lap hcs).neg.add hcs.mul_left
  obtain ⟨Mf, hMf⟩ := hcs'.exists_bound_of_continuous hc
  obtain ⟨Mr, hMr⟩ := hρs.exists_bound_of_continuous hρ
  obtain ⟨R2, hR2⟩ := hcs'.isCompact.isBounded.subset_closedBall 0
  obtain ⟨R1, hR1⟩ := hρs.isCompact.isBounded.subset_closedBall 0
  have hz2 : ∀ x : E3, R2 < ‖x‖ → g x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
    fun h => by have := hR2 h; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
  have hz1 : ∀ y : E3, R1 < ‖y‖ → ρ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport
    fun h => by have := hR1 h; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith
  set F : E3 → E3 → ℝ := fun x y => Gm m (x - y) * ρ y * g x with hF
  have hMr0 : 0 ≤ Mr := (norm_nonneg _).trans (hMr 0)
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf 0)
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (integrable_dom (Mr * Mf) (R1 + R2) R1).mono' ?_ (Eventually.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (((measurable_Gm m).comp (measurable_fst.sub measurable_snd)).mul
        (hρ.measurable.comp measurable_snd)).mul (hc.measurable.comp measurable_fst)
    · obtain ⟨x, y⟩ := p
      simp only [Function.uncurry_apply_pair, hF, norm_mul, Real.norm_eq_abs]
      have hG := Gm_abs_le hm (x - y)
      by_cases hy : ‖y‖ ≤ R1
      · by_cases hx : ‖x‖ ≤ R2
        · have hxy : ‖x - y‖ ≤ R1 + R2 := by
            have := norm_sub_le x y; linarith
          have h1 := hMr y; have h2 := hMf x
          rw [Real.norm_eq_abs] at h1 h2
          simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_true, mul_one,
            Kcut, hxy]
          have := G0_nonneg (x - y)
          have hb : |ρ y| * |g x| ≤ Mr * Mf :=
            mul_le_mul h1 h2 (abs_nonneg _) hMr0
          have hh := mul_le_mul hG hb (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (G0_nonneg _)
          linarith [hh]
        · rw [hz2 x (by linarith), abs_zero, mul_zero]
          exact mul_nonneg (by
            simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_true, mul_one]
            exact mul_nonneg hMr0 hMf0) (Kcut_nonneg _ _)
      · rw [hz1 y (by linarith), abs_zero, mul_zero, zero_mul]
        simp only [Set.indicator, Metric.mem_closedBall, dist_zero_right, hy, ite_false, mul_zero,
          zero_mul, le_refl]
  calc ∫ x, (∫ y, Gm m (x - y) * ρ y) * g x
      = ∫ x, ∫ y, F x y := by
        congr 1; funext x; rw [← integral_mul_const]
    _ = ∫ y, ∫ x, F x y := integral_integral_swap hint
    _ = ∫ y, ρ y * ∫ x, Gm m (x - y) * g x := by
        congr 1; funext y; rw [← integral_const_mul]; congr 1; funext x; simp only [hF]; ring
    _ = ∫ y, ρ y * f y := by
        congr 1; funext y; rw [yukawa_fundamental_solution_at hm hf hcs]

end QEG.PaperIV
