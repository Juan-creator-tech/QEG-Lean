module

public import Mathlib
public import QEG.PaperIV.ChargedPlane
public import QEG.PaperIV.Generations

/-!
# Paper IV: completion of partially formalized statements (first batch)

* Second-order chain rule (Prop. `prop:qegIVfullMarkedHessian`(i)): `second_variation`.
* Affine-chart record and storage (Lemma `lem:chargedstorage`): `qAff`, `qAff_series`, `affLog`,
  `affLog_exp`, `Qsrc`, `Qsrc_conj`, `Qsrc_affLog`, `wAff_series`.
* Restriction of a scalar-port function to the marked plane (Prop.
  `prop:qegIVmarkedplanequadratic`): `taylor_two`, `trace_restriction`.
* Maxwell, Euler and Gibbs–Duhem relations of the record chart (Supp. Cor.
  `cor:qegIVrecordlegendre`): `record_maxwell`, `record_euler`, `record_gibbs_duhem`.
* Unique lowest-bidegree rational profile (Supp. Prop. `prop:s13minimalrational`): `profile_degree`.
* Unmarked scalar isotypic space and the natural-volume covector (Prop. `prop:thermalchannel`):
  `scalar_isotypic`, `volume_covector_line`.
* Defect masses and Yukawa matrices (Prop. `prop:qegIVyukawa`): `chiral_block_zero`, `yukawa_mass`,
  `yukawa_mass_basis`.
* Neutrality of the neutral descendant (Thm. `thm:hypercharges`): `neutral_descendant_hypercharge`.
* Gate weight of a rank-one unit return (Supp. Thm. `thm:qegIVv28unitenergygate`(ii)):
  `gate_weight`.
* Stationary-energy curvature (Supp. Thm. `thm:s10stationaryschur`): `stationary_second`.
* Action as area (Supp. Thm. `thm:qegIVv26symplecticdet`): `action_as_area`, with the cited area of
  an ellipse `QEG.Cited.EllipseArea`.
-/

@[expose] public section

open Filter Topology Asymptotics Real Finset Matrix Polynomial MeasureTheory

namespace QEG.PaperIV.Partials

/-- **Second-order chain rule** (Paper IV, Prop. `prop:qegIVfullMarkedHessian`(i)). -/
theorem second_variation {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : E → ℝ) (S' : E → E →L[ℝ] ℝ)
    (S'' : E →L[ℝ] E →L[ℝ] ℝ) (ι : F → E) (ι' : F → F →L[ℝ] E) (ι'' : F →L[ℝ] F →L[ℝ] E)
    (x : F) (hS : ∀ y, HasFDerivAt S (S' y) y) (hS' : HasFDerivAt S' S'' (ι x))
    (hι : ∀ y, HasFDerivAt ι (ι' y) y) (hι' : HasFDerivAt ι' ι'' x) (h : F) :
    (∀ y, HasFDerivAt (S ∘ ι) ((S' (ι y)).comp (ι' y)) y) ∧
    HasFDerivAt (fun y => S' (ι y) (ι' y h))
      ((S''.comp (ι' x)).flip (ι' x h) + (S' (ι x)).comp (ι''.flip h)) x ∧
    ∀ k, (((S''.comp (ι' x)).flip (ι' x h) + (S' (ι x)).comp (ι''.flip h)) k =
      S'' (ι' x k) (ι' x h) + S' (ι x) (ι'' k h)) := by
  refine ⟨fun y => (hS (ι y)).comp y (hι y), ?_, fun k => by simp⟩
  have h1 : HasFDerivAt (fun y => S' (ι y)) (S''.comp (ι' x)) x := hS'.comp x (hι x)
  have h2 : HasFDerivAt (fun y => ι' y h) (ι''.flip h) x := by
    have := hι'.clm_apply (hasFDerivAt_const h x)
    convert this using 1
    ext k; simp
  have := h1.clm_apply h2
  convert this using 1
  ext k; simp [add_comm]

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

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

/-- Quartic Taylor remainder of `log (1 - x)` is `O(x⁵)`. -/
theorem log_one_sub_O5 :
    (fun x : ℝ => Real.log (1 - x) + (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4)) =O[𝓝 0]
      fun x => x ^ 5 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [ev_abs_lt (show (0:ℝ) < 1 / 2 by norm_num)] with x hx
  have h1 : |x| < 1 := by linarith
  have hb := Real.abs_log_sub_add_sum_range_le h1 4
  have hq : |x| ^ (4 + 1) / (1 - |x|) ≤ 2 * |x| ^ 5 := by
    have hx5 : 0 ≤ |x| ^ 5 := by positivity
    rw [show (4:ℕ) + 1 = 5 from rfl, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hx5 (by linarith : (0:ℝ) ≤ 2 * (1 - |x|) - 1)]
  have he : (∑ i ∈ range 4, x ^ (i + 1) / (i + 1)) + Real.log (1 - x) =
      Real.log (1 - x) + (x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) := by
    simp [Finset.sum_range_succ]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← he]
  exact hb.trans hq

theorem log_one_add_O5 :
    (fun x : ℝ => Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)) =O[𝓝 0]
      fun x => x ^ 5 := by
  have h := log_one_sub_O5.comp_tendsto (show Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) by
    simpa using (continuous_neg.tendsto (0 : ℝ)))
  have h' : (fun s : ℝ => (-s) ^ 5) =O[𝓝 0] fun s => s ^ 5 :=
    IsBigO.of_bound 1 (Eventually.of_forall fun s => by simp)
  refine IsBigO.trans ?_ h'
  refine h.congr (fun s => ?_) (fun s => rfl)
  simp only [Function.comp, sub_neg_eq_add]; ring_nf

/-- The generated record `Q_src(E) = (tr E)² + ‖E − (tr E/3)·1‖²` on the eigenvalues
`log(1 + s), log(1 − s), 0` of the affine chart. -/
noncomputable def qAff (s : ℝ) : ℝ :=
  2 / 3 * (Real.log (1 + s) + Real.log (1 - s)) ^ 2 + Real.log (1 + s) ^ 2 +
    Real.log (1 - s) ^ 2

/-- **Affine-chart record** (Paper IV, Lemma `lem:chargedstorage`): `q = 2s² + (5/2)s⁴ + O(s⁶)`
with `s = |Y|/2`, i.e. `q = ½|Y|² + (5/32)|Y|⁴ + O(|Y|⁶)`. -/
theorem qAff_series :
    (fun s : ℝ => qAff s - (2 * s ^ 2 + 5 / 2 * s ^ 4)) =O[𝓝 0] fun s => s ^ 6 := by
  set Pa : ℝ → ℝ := fun s => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4 with hPa_def
  set Pb : ℝ → ℝ := fun s => -(s + s ^ 2 / 2 + s ^ 3 / 3 + s ^ 4 / 4) with hPb_def
  set A := fun s : ℝ => Real.log (1 + s) - Pa s with hA_def
  set B := fun s : ℝ => Real.log (1 - s) - Pb s with hB_def
  have hA5 : A =O[𝓝 0] fun s => s ^ 5 := log_one_add_O5
  have hB5 : B =O[𝓝 0] fun s => s ^ 5 :=
    log_one_sub_O5.congr (fun s => by simp only [B, Pb]; ring) (fun s => rfl)
  have h51 : (fun s : ℝ => s ^ 5) =O[𝓝 0] fun s => s := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [ev_abs_lt one_pos] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
    exact abs_pow_le_abs hs.le (by norm_num)
  have hPa : Pa =O[𝓝 0] fun s => s :=
    (bigO_of_poly_mul 1 (g := fun s => 1 - s / 2 + s ^ 2 / 3 - s ^ 3 / 4) (by fun_prop)
      (fun s => by simp only [Pa]; ring)).trans (isBigO_refl _ _ |>.congr_right fun s => pow_one s)
  have hPb : Pb =O[𝓝 0] fun s => s :=
    (bigO_of_poly_mul 1 (g := fun s => -(1 + s / 2 + s ^ 2 / 3 + s ^ 3 / 4)) (by fun_prop)
      (fun s => by simp only [Pb]; ring)).trans (isBigO_refl _ _ |>.congr_right fun s => pow_one s)
  have hA1 := hA5.trans h51
  have hB1 := hB5.trans h51
  have key : ∀ s, qAff s - (2 * s ^ 2 + 5 / 2 * s ^ 4) =
      A s * (2 / 3 * (2 * Pa s + 2 * Pb s + A s + B s) + 2 * Pa s + A s) +
      B s * (2 / 3 * (2 * Pa s + 2 * Pb s + A s + B s) + 2 * Pb s + B s) +
      (2 / 3 * (Pa s + Pb s) ^ 2 + Pa s ^ 2 + Pb s ^ 2 - (2 * s ^ 2 + 5 / 2 * s ^ 4)) := by
    intro s; simp only [qAff, A, B]; ring
  have hpoly : (fun s : ℝ => 2 / 3 * (Pa s + Pb s) ^ 2 + Pa s ^ 2 + Pb s ^ 2 -
      (2 * s ^ 2 + 5 / 2 * s ^ 4)) =O[𝓝 0] fun s => s ^ 6 :=
    bigO_of_poly_mul 6 (g := fun s => 25 / 18 + 7 / 24 * s ^ 2) (by fun_prop)
      (fun s => by simp only [Pa, Pb]; ring)
  have h56 : ∀ {C P : ℝ → ℝ}, C =O[𝓝 0] (fun s => s ^ 5) → P =O[𝓝 0] (fun s => s) →
      (fun s => C s * P s) =O[𝓝 0] fun s => s ^ 6 := by
    intro C P hC hP
    exact (hC.mul hP).congr_right fun s => by ring
  have hX : (fun s => 2 / 3 * (2 * Pa s + 2 * Pb s + A s + B s) + 2 * Pa s + A s) =O[𝓝 0]
      fun s : ℝ => s :=
    ((((((hPa.const_mul_left 2).add (hPb.const_mul_left 2)).add hA1).add hB1).const_mul_left
      (2 / 3)).add (hPa.const_mul_left 2)).add hA1
  have hY : (fun s => 2 / 3 * (2 * Pa s + 2 * Pb s + A s + B s) + 2 * Pb s + B s) =O[𝓝 0]
      fun s : ℝ => s :=
    ((((((hPa.const_mul_left 2).add (hPb.const_mul_left 2)).add hA1).add hB1).const_mul_left
      (2 / 3)).add (hPb.const_mul_left 2)).add hB1
  exact (((h56 hA5 hX).add (h56 hB5 hY)).add hpoly).congr_left fun s => (key s).symm

/-- **Affine-chart storage**: `W = c₄ q² = (c₄/4)|Y|⁴ + (5c₄/32)|Y|⁶ + O(|Y|⁸)`, i.e. in
`s = |Y|/2`, `c₄ q² = 4c₄ s⁴ + 10c₄ s⁶ + O(s⁸)`. -/
theorem wAff_series (c : ℝ) :
    (fun s : ℝ => c * qAff s ^ 2 - (4 * c * s ^ 4 + 10 * c * s ^ 6)) =O[𝓝 0] fun s => s ^ 8 := by
  set R := fun s : ℝ => qAff s - (2 * s ^ 2 + 5 / 2 * s ^ 4)
  have hR : R =O[𝓝 0] fun s => s ^ 6 := qAff_series
  have hP : (fun s : ℝ => 2 * s ^ 2 + 5 / 2 * s ^ 4) =O[𝓝 0] fun s => s ^ 2 :=
    bigO_of_poly_mul 2 (g := fun s => 2 + 5 / 2 * s ^ 2) (by fun_prop) (fun s => by ring)
  have h62 : (fun s : ℝ => s ^ 6) =O[𝓝 0] fun s => s ^ 2 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [ev_abs_lt one_pos] with s hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_pow, abs_pow]
    calc |s| ^ 6 = |s| ^ 2 * |s| ^ 4 := by ring
      _ ≤ |s| ^ 2 * 1 := by gcongr; exact pow_le_one₀ (abs_nonneg _) hs.le
      _ = |s| ^ 2 := mul_one _
  have h1 : (fun s => R s * (2 * s ^ 2 + 5 / 2 * s ^ 4)) =O[𝓝 0] fun s : ℝ => s ^ 8 :=
    (hR.mul hP).congr_right fun s => by ring
  have h2 : (fun s => R s * R s) =O[𝓝 0] fun s : ℝ => s ^ 8 :=
    (hR.mul (hR.trans h62)).congr_right fun s => by ring
  have h3 : (fun s : ℝ => 25 / 4 * s ^ 8) =O[𝓝 0] fun s => s ^ 8 :=
    (isBigO_refl (fun s : ℝ => s ^ 8) _).const_mul_left _
  have := ((h3.add (h1.const_mul_left 2)).add h2).const_mul_left c
  refine this.congr_left fun s => ?_
  simp only [R]; ring

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials









noncomputable def Qsrc (E : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (E.trace) ^ 2 + ((E * E).trace - (E.trace) ^ 2 / 3)

noncomputable def affLog (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  diagonal ![Real.log (1 + s), Real.log (1 - s), 0]

theorem affLog_exp {s : ℝ} (hs : |s| < 1) :
    NormedSpace.exp (affLog s) = 1 + QEG.PaperIV.wS (2 * s) 0 := by
  have h1 : 0 < 1 + s := by linarith [neg_abs_le s]
  have h2 : 0 < 1 - s := by linarith [le_abs_self s]
  rw [affLog, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, QEG.PaperIV.wS, Pi.exp_def, ← Real.exp_eq_exp_ℝ, Real.exp_log h1,
      Real.exp_log h2] <;> ring

theorem Qsrc_conj (E R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1) :
    Qsrc (R * E * Rᵀ) = Qsrc E := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have ht : (R * E * Rᵀ).trace = E.trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  have ht2 : (R * E * Rᵀ * (R * E * Rᵀ)).trace = (E * E).trace := by
    have : R * E * Rᵀ * (R * E * Rᵀ) = R * (E * E) * Rᵀ := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Rᵀ R, hR, Matrix.one_mul]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  simp only [Qsrc, ht, ht2]

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

theorem Qsrc_affLog (s : ℝ) :
    Qsrc (affLog s) = 2 / 3 * (Real.log (1 + s) + Real.log (1 - s)) ^ 2 +
      Real.log (1 + s) ^ 2 + Real.log (1 - s) ^ 2 := by
  simp [Qsrc, affLog, Matrix.trace_fin_three, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three]; ring

/-- Second-order Taylor bound from a Lipschitz derivative. -/
theorem taylor_two {f f' : ℝ → ℝ} {a M δ : ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hL : ∀ x, |x - a| ≤ δ → |f' x - f' a| ≤ M * |x - a|) {h : ℝ} (hh : |h| ≤ δ) :
    |f (a + h) - f a - f' a * h| ≤ M * h ^ 2 := by
  set g : ℝ → ℝ := fun x => f x - f' a * x
  have hg : ∀ x, HasDerivAt g (f' x - f' a) x := fun x => by
    convert (hf x).sub ((hasDerivAt_id x).const_mul (f' a)) using 1 <;> first | (funext y; rfl) | ring
  have hM : 0 ≤ M ∨ h = 0 := by
    by_cases h0 : h = 0
    · exact Or.inr h0
    · left
      have := hL (a + h) (by simpa using hh)
      have hpos : 0 < |a + h - a| := by simpa using h0
      by_contra hneg; push_neg at hneg
      have : M * |a + h - a| < 0 := mul_neg_of_neg_of_pos hneg hpos
      linarith [abs_nonneg (f' (a + h) - f' a)]
  rcases hM with hM | h0
  · have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := fun x => f' x - f' a)
      (s := Metric.closedBall a |h|) (C := M * |h|)
      (fun x _ => (hg x).hasDerivWithinAt)
      (fun x hx => by
        rw [Metric.mem_closedBall, Real.dist_eq] at hx
        rw [Real.norm_eq_abs]
        exact (hL x (hx.trans hh)).trans (mul_le_mul_of_nonneg_left hx hM))
      (convex_closedBall a |h|) (Metric.mem_closedBall_self (abs_nonneg h))
      (by rw [Metric.mem_closedBall, Real.dist_eq, show a + h - a = h by ring])
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    have : g (a + h) - g a = f (a + h) - f a - f' a * h := by simp only [g]; ring
    rw [this] at key
    calc _ ≤ M * |h| * |a + h - a| := key
      _ = M * h ^ 2 := by rw [show a + h - a = h by ring, mul_assoc, abs_mul_abs_self, sq]
  · subst h0; simp

/-- **Restriction of a scalar-port function to the marked plane** (Paper IV, Prop.
`prop:qegIVmarkedplanequadratic`): with `u = |Y|²`, `f(I₁* + log(1 − u/4)) = f(I₁*) − ¼f'(I₁*)u +
O(u²)` for `f` with locally Lipschitz derivative (in particular `C²`). -/
theorem trace_restriction {f f' : ℝ → ℝ} {a M δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hL : ∀ x, |x - a| ≤ δ → |f' x - f' a| ≤ M * |x - a|) :
    (fun u : ℝ => f (a + Real.log (1 - u / 4)) - (f a - 1 / 4 * f' a * u)) =O[𝓝 0]
      fun u => u ^ 2 := by
  -- h(u) = log(1 - u/4) = -u/4 + O(u²)
  have hlog : (fun u : ℝ => Real.log (1 - u / 4) + u / 4) =O[𝓝 0] fun u => u ^ 2 := by
    refine IsBigO.of_bound (1 / 8) ?_
    filter_upwards [ev_abs_lt (show (0:ℝ) < 2 by norm_num)] with u hu
    have hx : |u / 4| < 1 := by rw [abs_div]; norm_num; linarith
    have hb := Real.abs_log_sub_add_sum_range_le hx 1
    simp only [Finset.sum_range_one] at hb
    have hden : 1 / 2 ≤ 1 - |u / 4| := by rw [abs_div]; norm_num; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    have e1 : |u / 4| ^ (1 + 1) = u ^ 2 / 16 := by rw [abs_div]; norm_num; rw [div_pow, sq_abs]; norm_num
    rw [e1] at hb
    have : u ^ 2 / 16 / (1 - |u / 4|) ≤ 1 / 8 * u ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg u]
    calc |Real.log (1 - u / 4) + u / 4| = |(u / 4) ^ (0 + 1) / ((0:ℕ) + 1) + Real.log (1 - u / 4)| := by
          norm_num; ring_nf
      _ ≤ _ := hb.trans this
  have hsmall : Tendsto (fun u : ℝ => Real.log (1 - u / 4)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun u : ℝ => Real.log (1 - u / 4)) 0 := by
      apply ContinuousAt.log (by fun_prop) (by norm_num)
    simpa using this.tendsto
  have hev : ∀ᶠ u : ℝ in 𝓝 0, |Real.log (1 - u / 4)| ≤ δ := by
    have := hsmall.eventually (ev_abs_lt hδ)
    filter_upwards [this] with u hu using hu.le
  have hh1 : (fun u : ℝ => Real.log (1 - u / 4)) =O[𝓝 0] fun u => u := by
    have h2 : (fun u : ℝ => u ^ 2) =O[𝓝 0] fun u => u := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [ev_abs_lt one_pos] with u hu
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
      exact abs_pow_le_abs hu.le (by norm_num)
    have := (hlog.trans h2).sub ((isBigO_refl (fun u : ℝ => u) _).const_mul_left (1 / 4))
    exact this.congr_left fun u => by ring
  have hT : (fun u : ℝ => f (a + Real.log (1 - u / 4)) - f a - f' a * Real.log (1 - u / 4))
      =O[𝓝 0] fun u => u ^ 2 := by
    have hsq : (fun u : ℝ => Real.log (1 - u / 4) ^ 2) =O[𝓝 0] fun u => u ^ 2 := by
      simpa [sq] using hh1.mul hh1
    refine (IsBigO.of_bound |M| ?_).trans hsq
    filter_upwards [hev] with u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs]
    exact (taylor_two hf hL hu).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg _))
  exact (hT.add (hlog.const_mul_left (f' a))).congr_left fun u => by ring

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-! ## Maxwell and Gibbs–Duhem relations (Supp. Cor. `cor:qegIVrecordlegendre`) -/

/-- **Maxwell relations**: the cross responses of a twice differentiable record energy are
symmetric. -/
theorem record_maxwell {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : V → ℝ}
    {E' : V → V →L[ℝ] ℝ} {E'' : V →L[ℝ] V →L[ℝ] ℝ} {x : V} (hE : ∀ y, HasFDerivAt E (E' y) y)
    (hx : HasFDerivAt E' E'' x) (v w : V) : E'' v w = E'' w v :=
  second_derivative_symmetric hE hx v w

/-- **Euler relation** on a degree-one homogeneous branch: `E = T_R S_R + Σ X_a Y^a`. -/
theorem record_euler {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : V → ℝ}
    {E' : V → V →L[ℝ] ℝ} (hE : ∀ y, HasFDerivAt E (E' y) y)
    (hhom : ∀ (l : ℝ) (y : V), 0 < l → E (l • y) = l * E y) (x : V) : E x = E' x x := by
  have h1 : HasDerivAt (fun l : ℝ => E (l • x)) (E' x x) 1 := by
    have hc : HasDerivAt (fun l : ℝ => l • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
    have := (hE ((1:ℝ) • x)).comp_hasDerivAt (1:ℝ) hc
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun l : ℝ => E (l • x)) (E x) 1 := by
    have h3 : HasDerivAt (fun l : ℝ => l * E x) (E x) 1 := by simpa using (hasDerivAt_mul_const (E x))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with l hl using hhom l x hl
  exact h2.unique h1

/-- **Gibbs–Duhem relation**: along any differentiable path of the homogeneous branch, the
intensive responses vary as `S_R dT_R + Σ Y^a dX_a = 0`. -/
theorem record_gibbs_duhem {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : V → ℝ}
    {E' : V → V →L[ℝ] ℝ} (hE : ∀ y, HasFDerivAt E (E' y) y)
    (hhom : ∀ (l : ℝ) (y : V), 0 < l → E (l • y) = l * E y) {c : ℝ → V} {c' : V} {t : ℝ}
    (hc : HasDerivAt c c' t) {dT : V →L[ℝ] ℝ}
    (hT : HasDerivAt (fun s => E' (c s)) dT t) : dT (c t) = 0 := by
  have hA : HasDerivAt (fun s => E (c s)) (E' (c t) c') t := (hE (c t)).comp_hasDerivAt t hc
  have hB : HasDerivAt (fun s => E' (c s) (c s)) (dT (c t) + E' (c t) c') t := by
    have := hT.clm_apply hc
    simpa [add_comm] using this
  have heq : (fun s => E (c s)) = fun s => E' (c s) (c s) := funext fun s => record_euler hE hhom _
  rw [heq] at hA
  have := hA.unique hB
  linarith

/-! ## Unique lowest-bidegree rational profile (Supp. Prop. `prop:s13minimalrational`) -/

/-- **Degrees of the profile**: a rational profile `F = N/D` with `D(0) ≠ 0`, `F = z³ + O(z⁶)` (i.e.
`X⁶ ∣ N − X³D`) and `F → 1` at infinity has `deg N = deg D ≥ 3`. -/
theorem profile_degree {N D : ℝ[X]} (hD0 : D.eval 0 ≠ 0) (h6 : X ^ 6 ∣ N - X ^ 3 * D)
    (hinf : Tendsto (fun z => N.eval z / D.eval z) atTop (𝓝 1)) :
    N.natDegree = D.natDegree ∧ 3 ≤ N.natDegree := by
  have hD : D ≠ 0 := fun h => hD0 (by simp [h])
  -- coefficient 3 of N equals D(0)
  have hc3 : N.coeff 3 = D.coeff 0 := by
    obtain ⟨R, hR⟩ := h6
    have := congrArg (fun p => p.coeff 3) hR
    simp only [coeff_sub, coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at this
    norm_num at this
    linarith
  have hN3 : N.coeff 3 ≠ 0 := by rw [hc3, coeff_zero_eq_eval_zero]; exact hD0
  have hN : N ≠ 0 := fun h => hN3 (by simp [h])
  have hdeg3 : 3 ≤ N.natDegree := le_natDegree_of_ne_zero hN3
  refine ⟨?_, hdeg3⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd : N.degree < D.degree := by
      rw [degree_eq_natDegree hN, degree_eq_natDegree hD]; exact_mod_cast hlt
    have h0 := (isLittleO_atTop_of_degree_lt _ _ hd).tendsto_div_nhds_zero
    have := tendsto_nhds_unique hinf h0
    norm_num at this
  · have hd : D.degree < N.degree := by
      rw [degree_eq_natDegree hN, degree_eq_natDegree hD]; exact_mod_cast hgt
    have h0 := (isLittleO_atTop_of_degree_lt _ _ hd).tendsto_div_nhds_zero
    have hinv : Tendsto (fun z => D.eval z / N.eval z) atTop (𝓝 1) := by
      have := hinf.inv₀ (by norm_num)
      simpa [inv_div] using this
    have := tendsto_nhds_unique hinv h0
    norm_num at this

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-- Spatial quarter turns acting on spacetime indices `(0 | 1 2 3)`. -/
def spRotZ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
def spRotX : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The temporal square `(u*)²` and the spatial projector `γ`. -/
def uuStar : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, 0, 0, 0]
def gammaSp : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![0, 1, 1, 1]

/-- **The unmarked scalar isotypic space** (Paper IV, Prop. `prop:thermalchannel`; Paper II,
Eq. (3.7)): a symmetric spacetime tensor invariant under the spatial quarter turns lies in
`ℝ(u*)² ⊕ ℝγ`. -/
theorem scalar_isotypic (S : Matrix (Fin 4) (Fin 4) ℝ) (hS : Sᵀ = S)
    (hz : spRotZ * S = S * spRotZ) (hx : spRotX * S = S * spRotX) :
    S = S 0 0 • uuStar + S 1 1 • gammaSp := by
  have hz00 := congrFun (congrFun hz 0) 0
  have hz01 := congrFun (congrFun hz 0) 1
  have hz02 := congrFun (congrFun hz 0) 2
  have hz03 := congrFun (congrFun hz 0) 3
  have hz10 := congrFun (congrFun hz 1) 0
  have hz11 := congrFun (congrFun hz 1) 1
  have hz12 := congrFun (congrFun hz 1) 2
  have hz13 := congrFun (congrFun hz 1) 3
  have hz20 := congrFun (congrFun hz 2) 0
  have hz21 := congrFun (congrFun hz 2) 1
  have hz22 := congrFun (congrFun hz 2) 2
  have hz23 := congrFun (congrFun hz 2) 3
  have hz30 := congrFun (congrFun hz 3) 0
  have hz31 := congrFun (congrFun hz 3) 1
  have hz32 := congrFun (congrFun hz 3) 2
  have hz33 := congrFun (congrFun hz 3) 3
  have hx00 := congrFun (congrFun hx 0) 0
  have hx01 := congrFun (congrFun hx 0) 1
  have hx02 := congrFun (congrFun hx 0) 2
  have hx03 := congrFun (congrFun hx 0) 3
  have hx10 := congrFun (congrFun hx 1) 0
  have hx11 := congrFun (congrFun hx 1) 1
  have hx12 := congrFun (congrFun hx 1) 2
  have hx13 := congrFun (congrFun hx 1) 3
  have hx20 := congrFun (congrFun hx 2) 0
  have hx21 := congrFun (congrFun hx 2) 1
  have hx22 := congrFun (congrFun hx 2) 2
  have hx23 := congrFun (congrFun hx 2) 3
  have hx30 := congrFun (congrFun hx 3) 0
  have hx31 := congrFun (congrFun hx 3) 1
  have hx32 := congrFun (congrFun hx 3) 2
  have hx33 := congrFun (congrFun hx 3) 3
  have s01 := congrFun (congrFun hS 0) 1
  have s02 := congrFun (congrFun hS 0) 2
  have s03 := congrFun (congrFun hS 0) 3
  have s12 := congrFun (congrFun hS 1) 2
  have s13 := congrFun (congrFun hS 1) 3
  have s23 := congrFun (congrFun hS 2) 3
  simp [spRotZ, spRotX, Matrix.mul_apply, Fin.sum_univ_four] at hz00 hz01 hz02 hz03 hz10 hz11 hz12 hz13 hz20 hz21 hz22 hz23 hz30 hz31 hz32 hz33 hx00 hx01 hx02 hx03 hx10 hx11 hx12 hx13 hx20 hx21 hx22 hx23 hx30 hx31 hx32 hx33 s01 s02 s03 s12 s13 s23
  ext i j; fin_cases i <;> fin_cases j <;> simp [uuStar, gammaSp] <;> linarith

/-- The natural-volume covector `H ↦ ½ tr H` at the isotropic reference has Riesz representative
`½ γ` in the spatial block, which lies in the spatial copy `ℝγ`, and it annihilates every traceless
spatial variation. -/
theorem volume_covector_line (H : Matrix (Fin 4) (Fin 4) ℝ) :
    (1 / 2 : ℝ) * (gammaSp * H).trace = (1 / 2 : ℝ) * (H 1 1 + H 2 2 + H 3 3) ∧
    (H 0 0 = 0 → H.trace = 0 → (1 / 2 : ℝ) * (gammaSp * H).trace = 0) := by
  have ht : (gammaSp * H).trace = H 1 1 + H 2 2 + H 3 3 := by
    simp [gammaSp, Matrix.trace, Fin.sum_univ_four]
  refine ⟨by rw [ht], fun h0 htr => ?_⟩
  rw [ht]
  simp [Matrix.trace, Fin.sum_univ_four, h0] at htr
  linarith

end QEG.PaperIV.Partials

namespace QEG.PaperIV.Partials

/-! ## Defect masses and Yukawa matrices (Paper IV, Prop. `prop:qegIVyukawa`) -/

/-- **A chirality-changing block vanishes at zero doublet**: covariance under the centre `Φ ↦ −Φ`
of the doublet's `SU(2)` (the block carries one unit of the doublet charge) forces `M(0) = 0`. -/
theorem chiral_block_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (M : ℝ → V)
    (hcov : ∀ t, M (-t) = -M t) : M 0 = 0 := by
  have := hcov 0; simp at this
  have h2 : (2 : ℝ) • M 0 = 0 := by rw [two_smul]; nth_rewrite 1 [this]; simp
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Rest mass at the vacuum doublet** (Prop. `prop:qegIVyukawa`): with `Y_A = dM_A/d|Φ|` at
`Φ = 0`, the dimension-four part of `M_A` at `|Φ| = v/√2` is `(v/√2) Y_A`; the remainder is
`o(|Φ|)`. If `M_A = U_L diag(m) U_R†` then `Y_A = (√2/v) U_L diag(m) U_R†`. -/
theorem yukawa_mass {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : ℝ → V) (Y : V)
    (hcov : ∀ t, M (-t) = -M t) (hY : HasDerivAt M Y 0) :
    M 0 = 0 ∧ (fun t => M t - t • Y) =o[𝓝 0] (fun t => t) := by
  have h0 := chiral_block_zero M hcov
  refine ⟨h0, ?_⟩
  have := hY.isLittleO
  simpa [h0] using this

/-- **Yukawa matrix of the mass basis**: if the dimension-four mass `(v/√2) Y_A` has the biunitary
form `U_L diag(m) U_R†`, then `Y_A = (√2/v) U_L diag(m) U_R†`. -/
theorem yukawa_mass_basis {n : Type*} [Fintype n] [DecidableEq n] (Y UL UR : Matrix n n ℂ)
    (m : n → ℂ) {v : ℝ} (hv : v ≠ 0) (hm : (v / Real.sqrt 2) • Y = UL * diagonal m * UR) :
    Y = (Real.sqrt 2 / v) • (UL * diagonal m * UR) := by
  rw [← hm, smul_smul]
  have hs : (0:ℝ) < Real.sqrt 2 := by positivity
  have : Real.sqrt 2 / v * (v / Real.sqrt 2) = 1 := by field_simp
  rw [this, one_smul]

/-! ## Neutrality of the neutral descendant (Paper IV, Thm. `thm:hypercharges`) -/

/-- The isotropic closure `1` is fixed by every axial rotation. -/
theorem closure_axial_fixed (φ : ℝ) : QEG.PaperIV.rotZ φ * 1 * (QEG.PaperIV.rotZ φ)ᵀ = 1 := by
  rw [Matrix.mul_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QEG.PaperIV.rotZ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [Real.sin_sq_add_cos_sq φ]

/-- **The closure carries no axial phase**: the isotropic closure `1` of the neutral descendant
(the only nonzero rotation-invariant projector) is fixed by every axial rotation, whereas the
weight-two charged plane turns by `2φ`. Hence its axial character `w` is trivial, `Y_ν = 0`, and
with it the hypercharges take the Standard Model values (the `B − L` family is excluded). -/
theorem neutral_descendant_hypercharge (YQ Yu Yd YL Ye Yν c w : ℝ)
    (hu : Yu = YQ + 1 / 2) (hd : Yd = YQ - 1 / 2) (he : Ye = YL - 1 / 2) (hν : Yν = YL + 1 / 2)
    (hC : 3 * YQ + YL = 0)
    (hw : (∀ φ : ℝ, QEG.PaperIV.rotZ φ * 1 * (QEG.PaperIV.rotZ φ)ᵀ = 1) → w = 0)
    (hYw : Yν = c * w) :
    Yν = 0 ∧ YQ = 1 / 6 ∧ Yu = 2 / 3 ∧ Yd = -1 / 3 ∧ YL = -1 / 2 ∧ Ye = -1 := by
  have h0 : Yν = 0 := by rw [hYw, hw closure_axial_fixed, mul_zero]
  obtain ⟨-, -, h⟩ := QEG.PaperIV.hypercharges YQ Yu Yd YL Ye Yν hu hd he hν hC
  obtain ⟨a, b, c', d, e, -⟩ := h h0
  exact ⟨h0, a, b, c', d, e⟩

/-! ## Second-order weight of a rank-one unit return (Supp. Thm. `thm:qegIVv28unitenergygate`(ii)) -/

/-- **Gate weight**: for a readout `T = C K^{-1/2}` with `T†T = P` a self-adjoint idempotent and
`y = K^{1/2}x`, `‖T y‖² = ‖P y‖² ≤ ‖y‖²`, so `w_x = ‖P K^{1/2}x‖² / ‖K^{1/2}x‖² ∈ [0, 1]`. -/
theorem gate_weight {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L] (T : H →L[ℝ] L)
    (P : H →L[ℝ] H) (hP : ContinuousLinearMap.adjoint T ∘L T = P)
    (hidem : P ∘L P = P) (y : H) (hy : y ≠ 0) :
    ‖T y‖ ^ 2 = ‖P y‖ ^ 2 ∧ ‖P y‖ ^ 2 ≤ ‖y‖ ^ 2 ∧
      0 ≤ ‖P y‖ ^ 2 / ‖y‖ ^ 2 ∧ ‖P y‖ ^ 2 / ‖y‖ ^ 2 ≤ 1 := by
  have hsa : ContinuousLinearMap.adjoint P = P := by
    rw [← hP, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hTy : ‖T y‖ ^ 2 = inner ℝ y (P y) := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right, ← hP]; rfl
  have hPy : inner ℝ y (P y) = ‖P y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    calc inner ℝ y (P y) = inner ℝ y (P (P y)) := by
          rw [show P (P y) = (P ∘L P) y from rfl, hidem]
      _ = inner ℝ (P y) (P y) := by
          rw [← ContinuousLinearMap.adjoint_inner_left, hsa]
  have horth : inner ℝ (P y) (y - P y) = 0 := by
    rw [inner_sub_right, real_inner_comm, hPy, real_inner_self_eq_norm_sq]; ring
  have hpy : ‖y‖ ^ 2 = ‖P y‖ ^ 2 + ‖y - P y‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P y) (y - P y) horth
    rw [sq, sq, sq]; simpa using this
  have hy2 : 0 < ‖y‖ ^ 2 := by positivity
  refine ⟨hTy.trans hPy, by rw [hpy]; nlinarith [sq_nonneg ‖y - P y‖], by positivity, ?_⟩
  rw [div_le_one hy2, hpy]; nlinarith [sq_nonneg ‖y - P y‖]

/-! ## Stationary-energy curvature (Supp. Thm. `thm:s10stationaryschur`) -/

/-- **Second derivative of the stationary value**: with `ι(α) = (q*(α), α)`, the chain rule
(`second_variation`) gives `E*'' = D²E[ι', ι'] + D E[ι'']`; on the branch `E_q = 0` kills the second
term, and the differentiated stationarity `H q*' + E_qα = 0` reduces the first to
`E_αα − ⟨E_qα, H⁻¹E_qα⟩`. -/
theorem stationary_second {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ)
    (hU : IsUnit H.det) (b q' q'' : n → ℝ) (Eαα : ℝ) (Eq : n → ℝ) (hEq : Eq = 0)
    (hstat : H *ᵥ q' + b = 0) :
    (q' ⬝ᵥ H *ᵥ q' + 2 * (b ⬝ᵥ q') + Eαα) + Eq ⬝ᵥ q'' = Eαα - b ⬝ᵥ H⁻¹ *ᵥ b := by
  have hq : q' = -(H⁻¹ *ᵥ b) := by
    have : H *ᵥ q' = -b := by linear_combination (exp := 1) hstat
    have h2 : H⁻¹ *ᵥ (H *ᵥ q') = q' := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    rw [← h2, this, mulVec_neg]
  have hq2 : q' ⬝ᵥ H *ᵥ q' = -(b ⬝ᵥ q') := by
    have : H *ᵥ q' = -b := by linear_combination (exp := 1) hstat
    rw [this, dotProduct_neg, dotProduct_comm]
  rw [hEq, zero_dotProduct, hq2, hq]
  simp [dotProduct_neg]; ring

end QEG.PaperIV.Partials

namespace QEG.Cited

/-- **Area of an ellipse** (classical): `{a x² + 2b x y + c y² ≤ 1}` with `a > 0`, `ac − b² > 0` has
area `π/√(ac − b²)`. -/
def EllipseArea : Prop :=
  ∀ a b c : ℝ, 0 < a → 0 < a * c - b ^ 2 →
    volume {x : ℝ × ℝ | a * x.1 ^ 2 + 2 * b * x.1 * x.2 + c * x.2 ^ 2 ≤ 1} =
      ENNReal.ofReal (Real.pi / Real.sqrt (a * c - b ^ 2))

end QEG.Cited

namespace QEG.PaperIV.Partials

/-- **Action as area** (Supp. Thm. `thm:qegIVv26symplecticdet`): the orbit region of energy `E` of
`H = ½(Ap² + 2Bpq + Cq²)` has area `2πE/ω`, `ω = √(AC − B²)`, so `J = (1/2π)∮p dq = E/ω` and
`E = ωJ`. -/
theorem action_as_area (hEll : QEG.Cited.EllipseArea) {A B C E : ℝ} (hA : 0 < A)
    (hD : 0 < A * C - B ^ 2) (hE : 0 < E) :
    volume {x : ℝ × ℝ | (1 / 2) * (A * x.1 ^ 2 + 2 * B * x.1 * x.2 + C * x.2 ^ 2) ≤ E} =
      ENNReal.ofReal (2 * Real.pi * E / Real.sqrt (A * C - B ^ 2)) ∧
    (2 * Real.pi * E / Real.sqrt (A * C - B ^ 2)) / (2 * Real.pi) =
      E / Real.sqrt (A * C - B ^ 2) ∧
    Real.sqrt (A * C - B ^ 2) * (E / Real.sqrt (A * C - B ^ 2)) = E := by
  have hω : 0 < Real.sqrt (A * C - B ^ 2) := Real.sqrt_pos.mpr hD
  have hset : {x : ℝ × ℝ | (1 / 2) * (A * x.1 ^ 2 + 2 * B * x.1 * x.2 + C * x.2 ^ 2) ≤ E} =
      {x : ℝ × ℝ | A / (2 * E) * x.1 ^ 2 + 2 * (B / (2 * E)) * x.1 * x.2 +
        C / (2 * E) * x.2 ^ 2 ≤ 1} := by
    ext x; simp only [Set.mem_setOf_eq]
    have h2E : 0 < 2 * E := by positivity
    constructor <;> intro h
    · have : A / (2 * E) * x.1 ^ 2 + 2 * (B / (2 * E)) * x.1 * x.2 + C / (2 * E) * x.2 ^ 2 =
          (A * x.1 ^ 2 + 2 * B * x.1 * x.2 + C * x.2 ^ 2) / (2 * E) := by field_simp
      rw [this, div_le_one h2E]; linarith
    · have : A / (2 * E) * x.1 ^ 2 + 2 * (B / (2 * E)) * x.1 * x.2 + C / (2 * E) * x.2 ^ 2 =
          (A * x.1 ^ 2 + 2 * B * x.1 * x.2 + C * x.2 ^ 2) / (2 * E) := by field_simp
      rw [this, div_le_one h2E] at h; linarith
  have hdet : A / (2 * E) * (C / (2 * E)) - (B / (2 * E)) ^ 2 = (A * C - B ^ 2) / (2 * E) ^ 2 := by
    field_simp
  have hpos : 0 < A / (2 * E) * (C / (2 * E)) - (B / (2 * E)) ^ 2 := by
    rw [hdet]; positivity
  refine ⟨?_, by field_simp, by field_simp⟩
  rw [hset, hEll _ _ _ (by positivity) hpos, hdet, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by positivity)]
  congr 1; field_simp

end QEG.PaperIV.Partials
