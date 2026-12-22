module

public import QEG.PaperI.StaticTail

/-!
# Paper I, Proposition «Universal infrared static Green tail» (l. 3229): the tail on the realization, and that it is not empty

`green_tail`: on the realization, `φ = Q₀/(8πz r) + O(r⁻²)` for every static response with a source of compact support, and there is such a response
with `Q₀ = 8πz ≠ 0`: `h = Φ·𝟙`, with `Φ` smooth and equal to `1/r` for `r > 1`, whose source is `J^{uu} = −2zΔΦ` and has no other component.
-/

@[expose] public section

namespace QEG.PaperI.StaticTail

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.PaperI.Density Symplectic AnalyticRealization QEG.Green
open scoped ContDiff RealInnerProductSpace

local notation "N2" => Fintype.card (Idx 2 × Idx 2)
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### `1/r` -/

theorem inv_norm_deriv {y : R3} (hy : y ≠ 0) : HasFDerivAt (fun y : R3 => ‖y‖⁻¹) (-(‖y‖⁻¹) ^ 3 • innerSL ℝ y) y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hn)
  have h2 : (fun y : R3 => √(‖y‖ ^ 2)) = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [h2, Real.sqrt_sq (norm_nonneg _)] at h1
  have h3 := (hasDerivAt_inv hn).comp_hasFDerivAt y h1
  refine h3.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  simp
  field_simp

theorem lap_inv_norm {x : R3} (hx : x ≠ 0) : lap (fun y : R3 => ‖y‖⁻¹) x = 0 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ∀ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ (fun y : R3 => ‖y‖⁻¹) y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      -(‖x‖⁻¹) ^ 3 + 3 * (‖x‖⁻¹) ^ 5 * x i ^ 2 := fun i => by
    have hev : (fun y => fderiv ℝ (fun y : R3 => ‖y‖⁻¹) y (EuclideanSpace.single i 1)) =ᶠ[nhds x] fun y => -(‖y‖⁻¹) ^ 3 * y i := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [(inv_norm_deriv hy).fderiv]
      simp [EuclideanSpace.inner_single_right]
    rw [hev.fderiv_eq]
    have d1 := (((inv_norm_deriv hx).pow 3).neg).mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have d2 : HasFDerivAt (fun y : R3 => -(‖y‖⁻¹) ^ 3 * y i) _ x := d1
    rw [d2.fderiv]
    simp [EuclideanSpace.inner_single_right]
    ring
  unfold lap
  simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h2 : ∑ i, x i ^ 2 = ‖x‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp
  rw [h2]
  simp
  field_simp
  norm_num

/-- a smooth function equal to `1/r` for `r > 1` -/
theorem exists_potential : ∃ Φ : R3 → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ x, 1 < ‖x‖ → Φ x = ‖x‖⁻¹ := by
  let b : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨fun x => (1 - b x) * ‖x‖⁻¹, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases h0 : x = 0
    · subst h0
      have : (fun x : R3 => (1 - b x) * ‖x‖⁻¹) =ᶠ[nhds 0] fun _ => 0 := by
        filter_upwards [Metric.closedBall_mem_nhds (0 : R3) (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
        rw [b.one_of_mem_closedBall hy]; ring
      exact contDiffAt_const.congr_of_eventuallyEq this
    · exact (contDiffAt_const.sub b.contDiffAt).mul ((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.2 h0))
  · have : b x = 0 := b.zero_of_le_dist (by simpa using hx.le)
    show (1 - b x) * _ = _
    rw [this]; ring

/-! ### the field `Φ 𝟙` -/

variable {cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ} {e : Idx 2 ≃ Fin 4} {z : ℝ}

/-- the field `Φ 𝟙` -/
noncomputable def field (Φ : R3 → ℝ) : ST → Fin N2 → ℝ := fun p q => one2 q * Φ p.2

theorem field_smooth {Φ : R3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (field Φ) :=
  contDiff_pi.2 fun _ => contDiff_const.mul (hΦ.comp contDiff_snd)

theorem field_static (Φ : R3 → ℝ) (p : ST) (t : ℝ) : field Φ (p + (t, 0)) = field Φ p := by
  funext q; simp [field]

theorem bil_comm (x y : Fin N2 → ℝ) (μ ν : Idx 2) : bil (fullCoeff cd) μ ν x y = bil (fullCoeff cd) μ ν y x := by
  simp only [bil]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [fullCoeff_comp]; ring

/-- the source of `Φ 𝟙`, paired with a symmetric tensor `w`, is `−2zΔΦ w(u, u)` -/
theorem field_src (hB : Scalar cd e z) {Φ : R3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (w : Fin N2 → ℝ) (hw : ∀ i j, w (eP (i, j)) = w (eP (j, i))) (x : R3) :
    ∑ q, w q * srcJ cd e (field Φ) (0, x) q = -2 * z * lap Φ x * w (eP (e.symm 0, e.symm 0)) := by
  have hh := field_smooth hΦ
  let D : Fin 3 → Fin 3 → ℝ := fun i j => fderiv ℝ (fun y => fderiv ℝ Φ y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)
  have hd : ∀ i j : Fin 3, d2 (field Φ) i.succ j.succ (0, x) = D i j • one2 := fun i j => by
    funext a
    have hc := contDiff_pi.1 hh a
    have h1 : (fun y => fderiv ℝ (fun x => field Φ (0, x) a) y (EuclideanSpace.single j 1)) = fun y => d1 (field Φ) j.succ (0, y) a :=
      funext fun y => (Modes.space_deriv hc 0 y j).trans (Modes.d1_comp hh _ _ _).symm
    have h2 := Modes.space_deriv (contDiff_pi.1 (Modes.d1_smooth hh j.succ) a) 0 x i
    rw [← h1] at h2
    have h3 : (fun y => fderiv ℝ (fun x => field Φ (0, x) a) y (EuclideanSpace.single j 1)) =
        fun y => one2 a * fderiv ℝ Φ y (EuclideanSpace.single j 1) := funext fun y => by
      show fderiv ℝ (fun x => one2 a * Φ x) y _ = _
      rw [fderiv_const_mul (hΦ.differentiable (by simp) y)]; rfl
    have h4 : ContDiff ℝ ∞ fun y => fderiv ℝ Φ y (EuclideanSpace.single j 1) := (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    rw [h3, fderiv_const_mul (h4.differentiable (by simp) x)] at h2
    refine (Modes.d1_comp (Modes.d1_smooth hh j.succ) i.succ (0, x) a).trans (h2.symm.trans ?_)
    show one2 a * D i j = D i j * one2 a
    ring
  have hs : ∀ μ ν (c : ℝ), bil (fullCoeff cd) μ ν w (c • one2) = c * bil (fullCoeff cd) μ ν one2 w := fun μ ν c => by
    rw [bil_comm]
    simp only [bil, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [pair_src hh, static_sum hh (field_static Φ) w (0, x) (fun i => D i i * (2 * z * w (eP (e.symm 0, e.symm 0)))) (fun i j => by
      rw [hd, hs, hB w hw _ _ (succ_ne e i) (succ_ne e j)]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, ite_eq_left rfl]
      · rw [ite_eq_right hij, ite_eq_right fun h' => hij ((succ_iff e i j).1 h'), mul_zero])]
  rw [← Finset.sum_mul, show lap Φ x = ∑ i, D i i from rfl]; ring

theorem field_response (hB : Scalar cd e z) {Φ : R3 → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : ∀ x, 1 < ‖x‖ → Φ x = ‖x‖⁻¹) : Response cd e (field Φ) 1 where
  smooth := field_smooth hΦ
  static := field_static Φ
  symm := fun p i j => by simp only [field, one2_eP, eq_comm]
  supp := fun x hx i j => by
    have hl : lap Φ x = 0 := by
      have hU : IsOpen {y : R3 | 1 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : ∀ y ∈ {y : R3 | 1 < ‖y‖}, Φ =ᶠ[nhds y] fun y => ‖y‖⁻¹ := fun y hy => by
        filter_upwards [hU.mem_nhds hy] with w hw using h1 w hw
      have hx0 : x ≠ 0 := fun h => by rw [h] at hx; norm_num at hx
      rw [← lap_inv_norm hx0]
      unfold lap
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (fun y => fderiv ℝ Φ y (EuclideanSpace.single i 1)) =ᶠ[nhds x] fun y => fderiv ℝ (fun y : R3 => ‖y‖⁻¹) y (EuclideanSpace.single i 1) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        rw [(hev y hy).fderiv_eq]
      rw [this.fderiv_eq]
    have h2 := field_src hB hΦ (fun q => (if q = eP (i, j) then 1 else 0) + if q = eP (j, i) then 1 else 0) (fun a b => by
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      rw [add_comm]
      congr 1 <;> simp only [and_comm]) x
    rw [hl, mul_zero, zero_mul] at h2
    simpa [srcSym, add_mul, Finset.sum_add_distrib] using h2
  decay := ⟨1, 2, fun x hx => by
    have : phi e (field Φ) x = ‖x‖⁻¹ := by simp only [phi, field, one2_eP, ite_true, one_mul]; exact h1 x (by linarith)
    rw [this, abs_of_nonneg (by positivity), one_div]⟩

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **Proposition «Universal infrared static Green tail» (i), (iii), on the realization** (flat coordinates in which the comparison is
`s·diag(1, −1, −1, −1)`). In the orientation `ε` in which the stiffness operator `ε𝕂` has positive static transverse traceless stiffness `z` (`Stiffness`; that of `𝕂` is `εz`), every static response with a source of
compact support has `φ = Q₀/(8πz r) + O(r⁻²)`, `Q₀ = ∫ J^{uu}`. The Poisson equation, the conservation of the source and the vanishing of the
integrated stress are derived; and there is such a response with `Q₀ = 8πz`. -/
theorem green_tail (hWL : Cited.WeylLiouville) (R : PrimitiveRealization hODE M 2) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2)))
    (e : Idx 2 ≃ Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1) (hG : R.G = diagonal fun i => if i = e.symm 0 then s else -s) :
    ∃ cd : Idx 2 → Idx 2 → Fin N2 → Fin N2 → ℝ, densitySym cd = R.K ∧ ∃ z : ℝ, 0 < z ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Stiffness cd e (ε * z) ∧
      (∀ (h : ST → Fin N2 → ℝ) (Rr : ℝ), 0 < Rr → Response cd e h Rr →
        ∃ B : ℝ, ∀ x, 2 * Rr < ‖x‖ → |phi e h x - (∫ y, ε * staticRho cd e h y) / (8 * Real.pi * z * ‖x‖)| ≤ B / ‖x‖ ^ 2) ∧
      ∃ h, Response cd e h 1 ∧ ∫ y, ε * staticRho cd e h y = 8 * Real.pi * z := by
  obtain ⟨cd, hcd, z, hz, hB, hS⟩ := exists_scalar R hFFT hU e hs hG
  obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < ε * z := by
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have T := fun (h : ST → Fin N2 → ℝ) (Rr : ℝ) (hR : 0 < Rr) (H : Response cd e h Rr) =>
    tail_of hWL R.toAnalyticRealization hU hcd hB hεz hR H
  have hεε : ε * (ε * z) = z := by rcases hε with rfl | rfl <;> ring
  refine ⟨cd, hcd, ε * z, hεz, ε, hε, by rw [hεε]; exact hS, T, ?_⟩
  obtain ⟨Φ, hΦ, h1⟩ := exists_potential
  have H := field_response hB hΦ h1
  refine ⟨_, H, ?_⟩
  obtain ⟨B, hBd⟩ := T _ 1 one_pos H
  set Q := ∫ y, ε * staticRho cd e (field Φ) y
  have hp : 0 < 8 * Real.pi * (ε * z) := by positivity
  -- `|1 − Q/(8πz)| ≤ B/r` for all `r > 2`
  have key : ∀ r : ℝ, 2 < r → |1 - Q / (8 * Real.pi * (ε * z))| * r ≤ B := fun r hr => by
    have hr0 : 0 < r := by linarith
    have hn : ‖(EuclideanSpace.single 0 r : R3)‖ = r := by simp [abs_of_pos hr0]
    have h2 := hBd (EuclideanSpace.single 0 r) (by rw [hn]; linarith)
    have h3 : phi e (field Φ) (EuclideanSpace.single 0 r) = r⁻¹ := by
      simp only [phi, field, one2_eP, ite_true, one_mul]
      rw [h1 _ (by rw [hn]; linarith), hn]
    rw [h3, hn, le_div_iff₀ (by positivity)] at h2
    have h4 : r⁻¹ - Q / (8 * Real.pi * (ε * z) * r) = (1 - Q / (8 * Real.pi * (ε * z))) * r⁻¹ := by field_simp
    rw [h4, abs_mul, abs_of_pos (inv_pos.2 hr0)] at h2
    calc _ = |1 - Q / (8 * Real.pi * (ε * z))| * r⁻¹ * r ^ 2 := by field_simp
      _ ≤ B := h2
  have h0 : |1 - Q / (8 * Real.pi * (ε * z))| = 0 := by
    by_contra hne
    have hpos : 0 < |1 - Q / (8 * Real.pi * (ε * z))| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    have := key (max 3 (B / |1 - Q / (8 * Real.pi * (ε * z))| + 1)) (by have := le_max_left 3 (B / |1 - Q / (8 * Real.pi * (ε * z))| + 1); linarith)
    have h5 : B < |1 - Q / (8 * Real.pi * (ε * z))| * (B / |1 - Q / (8 * Real.pi * (ε * z))| + 1) := by
      rw [mul_add, mul_div_cancel₀ _ hpos.ne']; linarith
    have h6 := mul_le_mul_of_nonneg_left (le_max_right 3 (B / |1 - Q / (8 * Real.pi * (ε * z))| + 1)) hpos.le
    linarith
  have h7 := abs_eq_zero.1 h0
  exact (div_eq_one_iff_eq hp.ne').1 (by linarith)

end QEG.PaperI.StaticTail
