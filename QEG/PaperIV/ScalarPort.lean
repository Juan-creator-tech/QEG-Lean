module

public import Mathlib

/-!
# Paper IV, Theorem 9.4(ii): the scalar-port coefficient along the affine traceless family

Neutral copies of `ev_abs_lt`, `abs_pow_le_abs`, `bigO_of_poly_mul` (`Partials1`),
`det_one_add_traceless`, `log_one_add_sub_O2`, `trace_affine_series` (`Partials2`), and
`scalar_port_coefficient_gen` for any scalar-port derivative with `f'(I) − 2c₂I = O(I²)`, with
`vac_port_derivative` for the volume-entry vacuum of v86 (`f'(I) = ½ρ(e^{I/2} − 1) + 4c₄I³`,
`ρ_vac = 8c₂`). The old `Partials2.scalar_port_coefficient` used the superseded polynomial
`V₀ + c₂I² + c₄I⁴`.
-/

@[expose] public section

open Filter Topology Asymptotics

namespace QEG.PaperIV.ScalarPort

theorem ev_abs_lt {r : ℝ} (hr : 0 < r) : ∀ᶠ x : ℝ in 𝓝 0, |x| < r := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
  simpa [Metric.mem_ball, Real.dist_eq] using hx

/-- `|x|ᵏ ≤ |x|` for `|x| ≤ 1`, `k ≥ 1`. -/
theorem abs_pow_le_abs {x : ℝ} (hx : |x| ≤ 1) {k : ℕ} (hk : 1 ≤ k) : |x ^ k| ≤ |x| := by
  rw [abs_pow]
  calc |x| ^ k = |x| * |x| ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    _ ≤ |x| * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg _) hx
    _ = |x| := mul_one _

theorem bigO_of_poly_mul {f : ℝ → ℝ} {g : ℝ → ℝ} (n : ℕ) (hg : Continuous g)
    (hf : ∀ s, f s = g s * s ^ n) : f =O[𝓝 0] fun s => s ^ n := by
  have hb := (hg.tendsto 0).isBigO_one ℝ
  exact (hb.mul (isBigO_refl (fun s : ℝ => s ^ n) _)).congr (fun s => (hf s).symm)
    (fun s => one_mul _)

theorem det_one_add_traceless (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) (t : ℝ) :
    (1 + t • A).det = 1 - t ^ 2 / 2 * (A * A).trace + t ^ 3 * A.det := by
  have h0 : A 0 0 + A 1 1 + A 2 2 = 0 := by simpa [Matrix.trace_fin_three] using hA
  have h2 : A 2 2 = -(A 0 0 + A 1 1) := by linarith
  simp only [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  simp
  rw [h2]; ring

/-- `log(1 + u) − u = O(u²)`. -/
theorem log_one_add_sub_O2 :
    (fun u : ℝ => Real.log (1 + u) - u) =O[𝓝 0] fun u => u ^ 2 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ev_abs_lt (show (0:ℝ) < 1 / 2 by norm_num)] with u hu
  have h1 : |-u| < 1 := by rw [abs_neg]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le h1 1
  simp only [Finset.sum_range_one, sub_neg_eq_add] at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  have e : (-u) ^ (0 + 1) / ((0:ℕ) + 1 : ℝ) + Real.log (1 + u) = Real.log (1 + u) - u := by
    norm_num; ring
  rw [e, abs_neg, show (1:ℕ) + 1 = 2 from rfl, sq_abs] at hb
  have hden : 1 / 2 ≤ 1 - |u| := by linarith
  calc |Real.log (1 + u) - u| ≤ u ^ 2 / (1 - |u|) := hb
    _ ≤ 2 * u ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]

/-- **Trace of the affine traceless family**: `I₁(t) = log det(1 + tA) = −(t²/2) tr A² + O(t³)`. -/
theorem trace_affine_series (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0) :
    (fun t : ℝ => Real.log (1 + t • A).det + t ^ 2 / 2 * (A * A).trace) =O[𝓝 0] fun t => t ^ 3 := by
  set u : ℝ → ℝ := fun t => -(t ^ 2 / 2 * (A * A).trace) + t ^ 3 * A.det
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := by
    have : Continuous u := by fun_prop
    simpa [u] using this.tendsto 0
  have hu2 : u =O[𝓝 0] fun t => t ^ 2 :=
    bigO_of_poly_mul 2 (g := fun t => -((A * A).trace / 2) + t * A.det) (by fun_prop)
      (fun t => by simp only [u]; ring)
  have h42 : (fun t : ℝ => (t ^ 2) ^ 2) =O[𝓝 0] fun t => t ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [ev_abs_lt one_pos] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, abs_pow]
    calc (|t| ^ 2) ^ 2 = |t| ^ 3 * |t| := by ring
      _ ≤ |t| ^ 3 * 1 := by gcongr
      _ = |t| ^ 3 := mul_one _
  have hlog : (fun t => Real.log (1 + u t) - u t) =O[𝓝 0] fun t => (t ^ 2) ^ 2 :=
    (log_one_add_sub_O2.comp_tendsto hu0).trans (hu2.pow 2)
  have hdet : (fun t : ℝ => t ^ 3 * A.det) =O[𝓝 0] fun t => t ^ 3 :=
    bigO_of_poly_mul 3 (g := fun _ => A.det) (by fun_prop) (fun t => by ring)
  refine ((hlog.trans h42).add hdet).congr_left fun t => ?_
  rw [det_one_add_traceless A hA t]; simp only [u]; ring_nf

/-- **Scalar-port coefficient along the affine traceless family** (Thm 9.4(ii)), for any scalar-port
derivative `g = f'` with `g(I) − 2c₂I = O(I²)`: `−g(I₁(t))/k₃ = (c₂/k₃)t² tr A² + O(t³)`. -/
theorem scalar_port_coefficient_gen (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.trace = 0)
    {g : ℝ → ℝ} {c₂ : ℝ} (k₃ : ℝ) (hg : (fun I => g I - 2 * c₂ * I) =O[𝓝 0] fun I => I ^ 2) :
    (fun t : ℝ => -g (Real.log (1 + t • A).det) / k₃ - c₂ / k₃ * t ^ 2 * (A * A).trace)
      =O[𝓝 0] fun t => t ^ 3 := by
  set I : ℝ → ℝ := fun t => Real.log (1 + t • A).det
  have hT := trace_affine_series A hA
  have h32 : (fun t : ℝ => t ^ 3) =O[𝓝 0] fun t => t ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [ev_abs_lt one_pos] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
    calc |t| ^ 3 = |t| ^ 2 * |t| := by ring
      _ ≤ |t| ^ 2 * 1 := by gcongr
      _ = |t| ^ 2 := mul_one _
  have hp : (fun t : ℝ => -(t ^ 2 / 2 * (A * A).trace)) =O[𝓝 0] fun t => t ^ 2 :=
    bigO_of_poly_mul 2 (g := fun _ => -((A * A).trace / 2)) (by fun_prop) (fun t => by ring)
  have hI2 : I =O[𝓝 0] fun t => t ^ 2 :=
    ((hT.trans h32).add hp).congr_left fun t => by simp only [I]; ring
  have hI0 : Tendsto I (𝓝 0) (𝓝 0) := by
    have := hI2.trans_tendsto (by
      have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      simpa using this)
    exact this
  have h43 : (fun t : ℝ => (t ^ 2) ^ 2) =O[𝓝 0] fun t => t ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [ev_abs_lt one_pos] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow, abs_pow]
    calc (|t| ^ 2) ^ 2 = |t| ^ 3 * |t| := by ring
      _ ≤ |t| ^ 3 * 1 := by gcongr
      _ = |t| ^ 3 := mul_one _
  have hgI : (fun t => g (I t) - 2 * c₂ * I t) =O[𝓝 0] fun t => t ^ 3 :=
    ((hg.comp_tendsto hI0).trans (hI2.pow 2)).trans h43
  have := (hgI.const_mul_left (-1 / k₃)).add (hT.const_mul_left (-2 * c₂ / k₃))
  refine this.congr_left fun t => ?_
  simp only [I]; ring

/-- The scalar-port derivative of the volume-entry vacuum, `f'(I) = ½ρ(e^{I/2} − 1) + 4c₄I³` with
`ρ = 8c₂`, satisfies `f'(I) − 2c₂I = O(I²)`. -/
theorem vac_port_derivative (c₂ c₄ : ℝ) :
    (fun I : ℝ => (1 / 2 * (8 * c₂) * (Real.exp (I / 2) - 1) + 4 * c₄ * I ^ 3) - 2 * c₂ * I)
      =O[𝓝 0] fun I => I ^ 2 := by
  refine IsBigO.of_bound (|c₂| + 4 * |c₄|) ?_
  filter_upwards [ev_abs_lt one_pos] with I hI
  have he := Real.abs_exp_sub_one_sub_id_le (x := I / 2) (by rw [abs_div]; norm_num; linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
  have e : 1 / 2 * (8 * c₂) * (Real.exp (I / 2) - 1) + 4 * c₄ * I ^ 3 - 2 * c₂ * I =
      4 * c₂ * (Real.exp (I / 2) - 1 - I / 2) + 4 * c₄ * I ^ 3 := by ring
  rw [e]
  have h3 : |I ^ 3| ≤ I ^ 2 := by
    rw [abs_pow]; calc |I| ^ 3 = |I| ^ 2 * |I| := by ring
      _ ≤ |I| ^ 2 * 1 := by gcongr
      _ = I ^ 2 := by rw [mul_one, sq_abs]
  calc |4 * c₂ * (Real.exp (I / 2) - 1 - I / 2) + 4 * c₄ * I ^ 3|
      ≤ |4 * c₂| * |Real.exp (I / 2) - 1 - I / 2| + |4 * c₄| * |I ^ 3| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ (4 * |c₂|) * ((I / 2) ^ 2) + (4 * |c₄|) * I ^ 2 := by
        rw [abs_mul, abs_mul]; norm_num
        gcongr
        simpa [abs_pow] using h3
    _ = (|c₂| + 4 * |c₄|) * I ^ 2 := by ring

end QEG.PaperIV.ScalarPort
