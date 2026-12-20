module

public import Mathlib

/-!
# Paper IV: fixed-norm recovery of the critical vortex

Paper IV, Thm. `thm:qegIVv44normRecovery`, with the asymptotic cost and the fixed-norm gap.

* Fields: `covD` (covariant derivative), `covD_real_mul` (Leibniz rule), `profileL` (rescaled
  profile) with `profileL_hasFDerivAt`, `profileL_grad_le`; `ahDensity`, `compField`.
* Support and scaling: `profileL_zero_outside`, `density_diff_zero_outside`, `integral_scale`,
  `volume_ball2`, `setIntegral_ball_profile`, `integral_profile_pow`.
* Pointwise algebra: `potential_density_bound`, `kinetic_component_bound`, `integrandBound`,
  `integrand_bound`.
* Integrals: `cost_remainder`, `moment_bound`, `deficit_tendsto`, `norm_condition`.
* The compensator: `compensator`, `compensator_root`, `compensator_asymptotics`, `cost_limit`.
* Main results: `recovery_cost` (`L² ΔT → c M_def² Ψ₂/Ψ₁²`), `compField_zeros`, `compField_trace`,
  `infimum_gap`.

The exponential approach of the critical vortex to the vacuum (Jaffe–Taubes) enters as the
hypotheses `L² ε_L → 0`, `L η_L → 0` on the vacuum deficit and the covariant derivative outside
`B_L`; the Bogomolny lower bound enters `infimum_gap` as the inequality `E^BPS ≤ E^norm`.
-/

@[expose] public section

open Filter Topology

namespace QEG.PaperIV.Recovery

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- Covariant derivative `D_i Y = ∂_i Y − i a_i Y` of a charge-one field. -/
noncomputable def covD (Y : E2 → ℂ) (a : E2 → Fin 2 → ℝ) (i : Fin 2) (x : E2) : ℂ :=
  fderiv ℝ Y x (EuclideanSpace.single i 1) - Complex.I * (a x i : ℂ) * Y x

/-- **Leibniz rule for a real factor**: `D_i(f Y) = f D_i Y + (∂_i f) Y`. -/
theorem covD_real_mul (Y : E2 → ℂ) (a : E2 → Fin 2 → ℝ) (f : E2 → ℝ) (i : Fin 2) (x : E2)
    (hY : DifferentiableAt ℝ Y x) (hf : DifferentiableAt ℝ f x) :
    covD (fun y => (f y : ℂ) * Y y) a i x =
      (f x : ℂ) * covD Y a i x + (fderiv ℝ f x (EuclideanSpace.single i 1) : ℂ) * Y x := by
  have hF : HasFDerivAt (fun y => (f y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt
  have hP : HasFDerivAt (fun y => (f y : ℂ) * Y y) _ x := hF.mul hY.hasFDerivAt
  unfold covD
  rw [hP.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  ring

/-- The rescaled profile `ψ_L(x) = ψ(x/L)`. -/
noncomputable def profileL (ψ : E2 → ℝ) (L : ℝ) (x : E2) : ℝ := ψ (L⁻¹ • x)

/-- **Gradient of the rescaled profile**: `∂_i ψ_L(x) = L⁻¹ ∂_i ψ(x/L)`, so `|∂_i ψ_L| ≤ L⁻¹ ‖Dψ‖`. -/
theorem profileL_hasFDerivAt (ψ : E2 → ℝ) (L : ℝ) (x : E2) (hψ : DifferentiableAt ℝ ψ (L⁻¹ • x)) :
    HasFDerivAt (profileL ψ L) (L⁻¹ • fderiv ℝ ψ (L⁻¹ • x)) x := by
  have h1 : HasFDerivAt (fun y : E2 => L⁻¹ • y) (L⁻¹ • ContinuousLinearMap.id ℝ E2) x :=
    (hasFDerivAt_id x).const_smul L⁻¹
  have h2 := hψ.hasFDerivAt.comp x h1
  have e : (fderiv ℝ ψ (L⁻¹ • x)).comp (L⁻¹ • ContinuousLinearMap.id ℝ E2) =
      L⁻¹ • fderiv ℝ ψ (L⁻¹ • x) := by
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  exact h2.congr_fderiv e

theorem profileL_grad_le (ψ : E2 → ℝ) (L Cψ : ℝ) (hL : 0 < L) (x : E2) (i : Fin 2)
    (hψ : DifferentiableAt ℝ ψ (L⁻¹ • x)) (hC : ‖fderiv ℝ ψ (L⁻¹ • x)‖ ≤ Cψ) :
    |fderiv ℝ (profileL ψ L) x (EuclideanSpace.single i 1)| ≤ Cψ / L := by
  rw [(profileL_hasFDerivAt ψ L x hψ).fderiv]
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hL]
  have h := (fderiv ℝ ψ (L⁻¹ • x)).le_opNorm (EuclideanSpace.single i 1)
  rw [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h.trans hC) (by positivity)



open MeasureTheory Metric

/-- Energy density of the abelian Higgs functional `K/2 B² + κ/2 |DY|² + c(|Y|² − v²)²`. -/
noncomputable def ahDensity (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ)
    (x : E2) : ℝ :=
  K / 2 * B x ^ 2 + κ / 2 * (‖covD Y a 0 x‖ ^ 2 + ‖covD Y a 1 x‖ ^ 2) + c * (‖Y x‖ ^ 2 - v ^ 2) ^ 2

/-- The compensated field `Y_L = (1 + s ψ_L) Y`. -/
noncomputable def compField (ψ : E2 → ℝ) (L s : ℝ) (Y : E2 → ℂ) (x : E2) : ℂ :=
  ((1 + s * profileL ψ L x : ℝ) : ℂ) * Y x

/-- Outside the closed annulus `L ≤ |x| ≤ 2L` the profile and its gradient vanish. -/
theorem profileL_zero_outside (ψ : E2 → ℝ) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (x : E2) (hx : ¬ (L ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L)) :
    profileL ψ L x = 0 ∧ fderiv ℝ ψ (L⁻¹ • x) = 0 := by
  have hz : L⁻¹ • x ∉ tsupport ψ := by
    intro h
    have := hsupp h
    simp only [Set.mem_setOf_eq, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL] at this
    apply hx
    constructor
    · have := this.1; rw [le_inv_mul_iff₀ hL] at this; linarith
    · have := this.2; rw [inv_mul_le_iff₀ hL] at this; linarith
  refine ⟨(image_eq_zero_of_notMem_tsupport hz : ψ (L⁻¹ • x) = 0), ?_⟩
  by_contra hne
  exact hz (support_fderiv_subset ℝ hne)

/-- The density difference vanishes outside the annulus: there `Y_L = Y` to first order. -/
theorem density_diff_zero_outside (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ)
    (ψ : E2 → ℝ) (L s : ℝ) (hL : 0 < L) (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hY : Differentiable ℝ Y) (hψ : Differentiable ℝ ψ) (x : E2)
    (hx : ¬ (L ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L)) :
    ahDensity K κ c v B a (compField ψ L s Y) x - ahDensity K κ c v B a Y x = 0 := by
  obtain ⟨h0, h1⟩ := profileL_zero_outside ψ L hL hsupp x hx
  have hdiff : DifferentiableAt ℝ (fun y => 1 + s * profileL ψ L y) x :=
    (differentiableAt_const _).add ((hψ _).comp x (differentiableAt_id.const_smul L⁻¹) |>.const_mul s)
  have hgrad : fderiv ℝ (fun y => 1 + s * profileL ψ L y) x = 0 := by
    have hp := profileL_hasFDerivAt ψ L x (hψ _)
    rw [h1, smul_zero] at hp
    have h2 : HasFDerivAt (fun y => 1 + s * profileL ψ L y) (0 : E2 →L[ℝ] ℝ) x := by
      exact ((hp.const_mul s).const_add 1).congr_fderiv (by simp)
    exact h2.fderiv
  have hc : ∀ i, covD (compField ψ L s Y) a i x = covD Y a i x := by
    intro i
    have := covD_real_mul Y a (fun y => 1 + s * profileL ψ L y) i x (hY x) hdiff
    rw [show compField ψ L s Y = fun y => ((1 + s * profileL ψ L y : ℝ) : ℂ) * Y y from rfl, this,
      hgrad, h0]
    simp
  simp only [ahDensity, hc, compField, h0]; simp

/-- Potential density: `((1+t)² w − v²)² − (w − v²)² − 4 s² v⁴ ψ²`, with `t = sψ`, is bounded on the
annulus by the vacuum approach `|w − v²| ≤ ε`. -/
theorem potential_density_bound (s ψ w v2 Mψ W ε : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hψ : 0 ≤ ψ)
    (hψM : ψ ≤ Mψ) (hw : 0 ≤ w) (hwW : w ≤ W) (hv : 0 ≤ v2) (hε : |w - v2| ≤ ε) :
    |(((1 + s * ψ) ^ 2 * w - v2) ^ 2 - (w - v2) ^ 2) - 4 * s ^ 2 * v2 ^ 2 * ψ ^ 2| ≤
      s ^ 2 * (4 * Mψ ^ 2 * ε * (W + v2) + (4 * s * Mψ ^ 3 + s ^ 2 * Mψ ^ 4) * W ^ 2) +
        2 * s * (2 * Mψ + s * Mψ ^ 2) * W * ε := by
  have hM : 0 ≤ Mψ := hψ.trans hψM
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hε
  set g := 2 * s * ψ + s ^ 2 * ψ ^ 2 with hg
  have e : (((1 + s * ψ) ^ 2 * w - v2) ^ 2 - (w - v2) ^ 2) - 4 * s ^ 2 * v2 ^ 2 * ψ ^ 2 =
      s ^ 2 * (4 * ψ ^ 2 * ((w - v2) * (w + v2)) + (4 * s * ψ ^ 3 + s ^ 2 * ψ ^ 4) * w ^ 2) +
        2 * (2 * s * ψ + s ^ 2 * ψ ^ 2) * w * (w - v2) := by ring
  rw [e]
  have hwv : |(w - v2) * (w + v2)| ≤ ε * (W + v2) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ w + v2)]
    exact mul_le_mul hε (by linarith) (by linarith) hε0
  have hψ2 : ψ ^ 2 ≤ Mψ ^ 2 := pow_le_pow_left₀ hψ hψM 2
  have hψ3 : ψ ^ 3 ≤ Mψ ^ 3 := pow_le_pow_left₀ hψ hψM 3
  have hψ4 : ψ ^ 4 ≤ Mψ ^ 4 := pow_le_pow_left₀ hψ hψM 4
  have hw2 : w ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ hw hwW 2
  have t1 : |4 * ψ ^ 2 * ((w - v2) * (w + v2))| ≤ 4 * Mψ ^ 2 * (ε * (W + v2)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) hwv (abs_nonneg _) (by positivity)
  have t2 : 0 ≤ (4 * s * ψ ^ 3 + s ^ 2 * ψ ^ 4) * w ^ 2 := by positivity
  have t2' : (4 * s * ψ ^ 3 + s ^ 2 * ψ ^ 4) * w ^ 2 ≤ (4 * s * Mψ ^ 3 + s ^ 2 * Mψ ^ 4) * W ^ 2 := by
    apply mul_le_mul _ hw2 (by positivity)
      (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs) (pow_nonneg hM 3))
        (mul_nonneg (sq_nonneg s) (pow_nonneg hM 4)))
    nlinarith [mul_le_mul_of_nonneg_left hψ3 hs, mul_le_mul_of_nonneg_left hψ4 (sq_nonneg s)]
  have t3 : |2 * (2 * s * ψ + s ^ 2 * ψ ^ 2) * w * (w - v2)| ≤ 2 * s * (2 * Mψ + s * Mψ ^ 2) * W * ε := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (2 * s * ψ + s ^ 2 * ψ ^ 2)),
      abs_of_nonneg hw]
    have : 2 * (2 * s * ψ + s ^ 2 * ψ ^ 2) ≤ 2 * s * (2 * Mψ + s * Mψ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hψM hs, mul_le_mul_of_nonneg_left hψ2 (sq_nonneg s)]
    have hK : 0 ≤ 2 * s * (2 * Mψ + s * Mψ ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hs) (add_nonneg (mul_nonneg (by norm_num) hM)
        (mul_nonneg hs (sq_nonneg Mψ)))
    exact mul_le_mul (mul_le_mul this hwW hw hK) hε (abs_nonneg _)
      (mul_nonneg hK (hw.trans hwW))
  calc _ ≤ |s ^ 2 * (4 * ψ ^ 2 * ((w - v2) * (w + v2)) + (4 * s * ψ ^ 3 + s ^ 2 * ψ ^ 4) * w ^ 2)| +
        |2 * (2 * s * ψ + s ^ 2 * ψ ^ 2) * w * (w - v2)| := abs_add_le _ _
    _ ≤ _ := by
        gcongr
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg t2]
        have : 4 * Mψ ^ 2 * (ε * (W + v2)) = 4 * Mψ ^ 2 * ε * (W + v2) := by ring
        linarith

/-- Kinetic density of one component: `|(1+t)p + s q|² − |p|²` is bounded by
`(2t + t²)η² + 2s(1+t)ηγ + s²γ²` when `|p| ≤ η`, `|q| ≤ γ`. -/
theorem kinetic_component_bound (t s : ℝ) (p q : ℂ) (η γ : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hp : ‖p‖ ≤ η) (hq : ‖q‖ ≤ γ) :
    |‖((1 + t : ℝ) : ℂ) * p + (s : ℂ) * q‖ ^ 2 - ‖p‖ ^ 2| ≤
      (2 * t + t ^ 2) * η ^ 2 + 2 * s * (1 + t) * η * γ + s ^ 2 * γ ^ 2 := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hp
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hq
  have h1 : ‖((1 + t : ℝ) : ℂ) * p + (s : ℂ) * q‖ ≤ (1 + t) * ‖p‖ + s * ‖q‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hs]
  have h2 : (1 + t) * ‖p‖ - s * ‖q‖ ≤ ‖((1 + t : ℝ) : ℂ) * p + (s : ℂ) * q‖ := by
    have := norm_sub_norm_le (((1 + t : ℝ) : ℂ) * p) (-((s : ℂ) * q))
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith), abs_of_nonneg hs] at this
    linarith
  set N := ‖((1 + t : ℝ) : ℂ) * p + (s : ℂ) * q‖
  have hN0 : 0 ≤ N := norm_nonneg _
  have p0 := norm_nonneg p; have q0 := norm_nonneg q
  rw [abs_le]; constructor
  · -- lower: N² ≥ ((1+t)‖p‖ − s‖q‖)² ≥ ‖p‖² − 2s(1+t)‖p‖‖q‖ when the bracket is positive
    by_cases hc : 0 ≤ (1 + t) * ‖p‖ - s * ‖q‖
    · have : ((1 + t) * ‖p‖ - s * ‖q‖) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hc h2 2
      nlinarith [mul_le_mul hp hq q0 hη, mul_nonneg ht (sq_nonneg ‖p‖), mul_nonneg hs ht]
    · have hpq : (1 + t) * ‖p‖ < s * ‖q‖ := by linarith
      have hp1 : ‖p‖ ≤ s * ‖q‖ := by nlinarith [mul_nonneg ht p0]
      have hp2 : ‖p‖ ^ 2 ≤ η * (s * γ) := by
        have := mul_le_mul hp (hp1.trans (mul_le_mul_of_nonneg_left hq hs)) p0 hη
        nlinarith
      have hx : η * (s * γ) ≤ 2 * s * (1 + t) * η * γ := by
        nlinarith [mul_nonneg (mul_nonneg hη hs) hγ, mul_nonneg (mul_nonneg (mul_nonneg hη hs) hγ) ht]
      nlinarith [sq_nonneg N, mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht)
        (sq_nonneg t)) (sq_nonneg η), mul_nonneg (sq_nonneg s) (sq_nonneg γ)]
  · have : N ^ 2 ≤ ((1 + t) * ‖p‖ + s * ‖q‖) ^ 2 := pow_le_pow_left₀ hN0 h1 2
    nlinarith [mul_le_mul hp hq q0 hη, mul_le_mul hp hp p0 hη, mul_le_mul hq hq q0 hγ,
      mul_nonneg ht hs, mul_nonneg (mul_nonneg hs (add_nonneg zero_le_one ht)) (mul_nonneg p0 q0)]


/-- The bound on the compensated integrand on the whole plane. -/
noncomputable def integrandBound (c κ v Mψ Cψ W ε η s L : ℝ) : ℝ :=
  c * (s ^ 2 * (4 * Mψ ^ 2 * ε * (W + v ^ 2) + (4 * s * Mψ ^ 3 + s ^ 2 * Mψ ^ 4) * W ^ 2) +
      2 * s * (2 * Mψ + s * Mψ ^ 2) * W * ε) +
    κ / 2 * (2 * ((2 * (s * Mψ) + (s * Mψ) ^ 2) * η ^ 2 +
      2 * s * (1 + s * Mψ) * η * (Cψ / L * Real.sqrt W) + s ^ 2 * (Cψ / L * Real.sqrt W) ^ 2))

theorem integrandBound_nonneg (c κ v Mψ Cψ W ε η s L : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hM : 0 ≤ Mψ) (hC : 0 ≤ Cψ) (hW : 0 ≤ W) (hε : 0 ≤ ε) (hη : 0 ≤ η) (hs : 0 ≤ s) (hL : 0 < L) :
    0 ≤ integrandBound c κ v Mψ Cψ W ε η s L := by
  unfold integrandBound; positivity

/-- **Pointwise bound** on `dens(Y_L) − dens(Y) − 4c v⁴ s² ψ_L²`. -/
theorem integrand_bound (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ)
    (ψ : E2 → ℝ) (L s Mψ Cψ W ε η : ℝ) (hL : 0 < L) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hY : Differentiable ℝ Y)
    (hψd : Differentiable ℝ ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψM : ∀ z, ψ z ≤ Mψ)
    (hCψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ Cψ) (hW : ∀ x, ‖Y x‖ ^ 2 ≤ W) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hdec : ∀ x, L ≤ ‖x‖ → |‖Y x‖ ^ 2 - v ^ 2| ≤ ε ∧ ∀ i, ‖covD Y a i x‖ ≤ η) (x : E2) :
    |ahDensity K κ c v B a (compField ψ L s Y) x - ahDensity K κ c v B a Y x -
        4 * c * (v ^ 2) ^ 2 * s ^ 2 * profileL ψ L x ^ 2| ≤
      integrandBound c κ v Mψ Cψ W ε η s L := by
  have hM : 0 ≤ Mψ := (hψ0 0).trans (hψM 0)
  have hC : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hW0 : 0 ≤ W := (sq_nonneg _).trans (hW 0)
  have hB0 := integrandBound_nonneg c κ v Mψ Cψ W ε η s L hc hκ hM hC hW0 hε hη hs hL
  by_cases hx : L ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L
  · obtain ⟨hεx, hηx⟩ := hdec x hx.1
    set t := s * profileL ψ L x with ht
    have hψx0 : 0 ≤ profileL ψ L x := hψ0 _
    have hψxM : profileL ψ L x ≤ Mψ := hψM _
    have ht0 : 0 ≤ t := mul_nonneg hs hψx0
    have htM : t ≤ s * Mψ := mul_le_mul_of_nonneg_left hψxM hs
    -- the Leibniz rule
    have hp := profileL_hasFDerivAt ψ L x (hψd _)
    have hdiff : DifferentiableAt ℝ (fun y => 1 + s * profileL ψ L y) x :=
      ((hp.differentiableAt).const_mul s).const_add 1
    have hgrad : fderiv ℝ (fun y => 1 + s * profileL ψ L y) x = s • fderiv ℝ (profileL ψ L) x := by
      rw [hp.fderiv]; exact ((hp.const_mul s).const_add 1).fderiv
    have hcov : ∀ i, covD (compField ψ L s Y) a i x =
        ((1 + t : ℝ) : ℂ) * covD Y a i x +
          (s : ℂ) * ((fderiv ℝ (profileL ψ L) x (EuclideanSpace.single i 1) : ℂ) * Y x) := by
      intro i
      have := covD_real_mul Y a (fun y => 1 + s * profileL ψ L y) i x (hY x) hdiff
      rw [show compField ψ L s Y = fun y => ((1 + s * profileL ψ L y : ℝ) : ℂ) * Y y from rfl,
        this, hgrad]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
    have hq : ∀ i, ‖(fderiv ℝ (profileL ψ L) x (EuclideanSpace.single i 1) : ℂ) * Y x‖ ≤
        Cψ / L * Real.sqrt W := by
      intro i
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hY1 : ‖Y x‖ ≤ Real.sqrt W := Real.le_sqrt_of_sq_le (hW x)
      exact mul_le_mul (profileL_grad_le ψ L Cψ hL x i (hψd _) (hCψ _)) hY1 (norm_nonneg _)
        (by positivity)
    have hk : ∀ i, |‖covD (compField ψ L s Y) a i x‖ ^ 2 - ‖covD Y a i x‖ ^ 2| ≤
        (2 * (s * Mψ) + (s * Mψ) ^ 2) * η ^ 2 + 2 * s * (1 + s * Mψ) * η * (Cψ / L * Real.sqrt W) +
          s ^ 2 * (Cψ / L * Real.sqrt W) ^ 2 := by
      intro i
      rw [hcov i]
      refine (kinetic_component_bound t s _ _ η _ ht0 hs (hηx i) (hq i)).trans ?_
      have hγ : 0 ≤ Cψ / L * Real.sqrt W := by positivity
      have e1 : (2 * t + t ^ 2) * η ^ 2 ≤ (2 * (s * Mψ) + (s * Mψ) ^ 2) * η ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg η)
      have e2 : 2 * s * (1 + t) * η * (Cψ / L * Real.sqrt W) ≤
          2 * s * (1 + s * Mψ) * η * (Cψ / L * Real.sqrt W) := by
        have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs) hη) hγ
        nlinarith
      linarith
    -- the potential part
    have hnorm : ‖compField ψ L s Y x‖ ^ 2 = (1 + t) ^ 2 * ‖Y x‖ ^ 2 := by
      simp only [compField, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + t)]; ring
    have hpot := potential_density_bound s (profileL ψ L x) (‖Y x‖ ^ 2) (v ^ 2) Mψ W ε hs hs1 hψx0
      hψxM (sq_nonneg _) (hW x) (sq_nonneg v) hεx
    have hsplit : ahDensity K κ c v B a (compField ψ L s Y) x - ahDensity K κ c v B a Y x -
        4 * c * (v ^ 2) ^ 2 * s ^ 2 * profileL ψ L x ^ 2 =
        κ / 2 * ((‖covD (compField ψ L s Y) a 0 x‖ ^ 2 - ‖covD Y a 0 x‖ ^ 2) +
          (‖covD (compField ψ L s Y) a 1 x‖ ^ 2 - ‖covD Y a 1 x‖ ^ 2)) +
        c * ((((1 + s * profileL ψ L x) ^ 2 * ‖Y x‖ ^ 2 - v ^ 2) ^ 2 - (‖Y x‖ ^ 2 - v ^ 2) ^ 2) -
          4 * s ^ 2 * (v ^ 2) ^ 2 * profileL ψ L x ^ 2) := by
      simp only [ahDensity, hnorm, ht]; ring
    rw [hsplit]
    unfold integrandBound
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ / 2), abs_of_nonneg hc]
    have k2 := abs_add_le (‖covD (compField ψ L s Y) a 0 x‖ ^ 2 - ‖covD Y a 0 x‖ ^ 2)
      (‖covD (compField ψ L s Y) a 1 x‖ ^ 2 - ‖covD Y a 1 x‖ ^ 2)
    have hκ2 : 0 ≤ κ / 2 := by positivity
    have := mul_le_mul_of_nonneg_left (k2.trans (add_le_add (hk 0) (hk 1))) hκ2
    have := mul_le_mul_of_nonneg_left hpot hc
    nlinarith
  · rw [density_diff_zero_outside K κ c v B a Y ψ L s hL hsupp hY hψd x hx,
      (profileL_zero_outside ψ L hL hsupp x hx).1]
    simpa using hB0

/-- **Scaling of the profile** in two dimensions: `∫ f(x/L) dx = L² ∫ f`. -/
theorem integral_scale (f : E2 → ℝ) (L : ℝ) (hL : 0 < L) :
    ∫ x, f (L⁻¹ • x) = L ^ 2 * ∫ z, f z := by
  rw [Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E2) f hL.le]
  simp [finrank_euclideanSpace]

/-- Volume of the ball of radius `R` in the plane, `π R²`. -/
theorem volume_ball2 (R : ℝ) (hR : 0 ≤ R) : (volume (ball (0 : E2) R)).toReal = Real.pi * R ^ 2 := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR]
  rw [show (1:ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one, Real.sq_sqrt Real.pi_pos.le,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring


open Filter Topology

/-- `ψ_L` vanishes outside the ball of radius `3L`, so the integral over `Ω_L` is the full one. -/
theorem setIntegral_ball_profile (ψ : E2 → ℝ) (L : ℝ) (hL : 0 < L)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (g : E2 → ℝ) :
    ∫ x in ball (0 : E2) (3 * L), profileL ψ L x * g x = ∫ x, profileL ψ L x * g x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have hx' : ¬ (L ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * L) := by
    intro h; apply hx; simp only [mem_ball, dist_zero_right]; linarith [h.2]
  rw [(profileL_zero_outside ψ L hL hsupp x hx').1, zero_mul]

/-- **Main term**: `∫ ψ_L^k = L² Ψ_k`. -/
theorem integral_profile_pow (ψ : E2 → ℝ) (L : ℝ) (hL : 0 < L) (k : ℕ) :
    ∫ x, profileL ψ L x ^ k = L ^ 2 * ∫ z, ψ z ^ k :=
  integral_scale (fun z => ψ z ^ k) L hL

/-- **Remainder of the compensated energy** on `Ω_L = B_{3L}`:
`|ΔT − 4 c v⁴ s² L² Ψ₂| ≤ K_b · π (3L)²`. -/
theorem cost_remainder (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ)
    (ψ : E2 → ℝ) (L s Mψ Cψ W ε η : ℝ) (hL : 0 < L) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hY : Differentiable ℝ Y)
    (hψd : Differentiable ℝ ψ) (hψc : Continuous ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψM : ∀ z, ψ z ≤ Mψ)
    (hCψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ Cψ) (hW : ∀ x, ‖Y x‖ ^ 2 ≤ W) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hdec : ∀ x, L ≤ ‖x‖ → |‖Y x‖ ^ 2 - v ^ 2| ≤ ε ∧ ∀ i, ‖covD Y a i x‖ ≤ η)
    (hI : IntegrableOn (ahDensity K κ c v B a Y) (ball 0 (3 * L)))
    (hIL : IntegrableOn (ahDensity K κ c v B a (compField ψ L s Y)) (ball 0 (3 * L))) :
    |(∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a (compField ψ L s Y) x) -
        (∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a Y x) -
        4 * c * (v ^ 2) ^ 2 * s ^ 2 * (L ^ 2 * ∫ z, ψ z ^ 2)| ≤
      integrandBound c κ v Mψ Cψ W ε η s L * (Real.pi * (3 * L) ^ 2) := by
  have hψLc : Continuous (profileL ψ L) := hψc.comp (continuous_const_smul L⁻¹)
  have hmain : IntegrableOn (fun x => 4 * c * (v ^ 2) ^ 2 * s ^ 2 * profileL ψ L x ^ 2)
      (ball 0 (3 * L)) :=
    ((continuous_const.mul (hψLc.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (3 * L))).mono_set ball_subset_closedBall
  have hmainval : ∫ x in ball (0 : E2) (3 * L), 4 * c * (v ^ 2) ^ 2 * s ^ 2 * profileL ψ L x ^ 2 =
      4 * c * (v ^ 2) ^ 2 * s ^ 2 * (L ^ 2 * ∫ z, ψ z ^ 2) := by
    rw [integral_const_mul, ← integral_profile_pow ψ L hL 2]
    congr 1
    have := setIntegral_ball_profile ψ L hL hsupp (profileL ψ L)
    simpa [sq] using this
  have h3 : IntegrableOn (fun x => ahDensity K κ c v B a (compField ψ L s Y) x -
      ahDensity K κ c v B a Y x) (ball 0 (3 * L)) := hIL.sub hI
  rw [← hmainval, ← integral_sub hIL hI, ← integral_sub h3 hmain]
  have hvol : volume.real (ball (0 : E2) (3 * L)) = Real.pi * (3 * L) ^ 2 := by
    rw [Measure.real, volume_ball2 _ (by positivity)]
  rw [← hvol, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x _ => ?_
  rw [Real.norm_eq_abs]
  exact integrand_bound K κ c v B a Y ψ L s Mψ Cψ W ε η hL hs hs1 hc hκ hsupp hY hψd hψ0 hψM hCψ
    hW hε hη hdec x

/-- **Norm data**: `|m_{k,L} − v² Ψ_k L²| ≤ Mψᵏ ε π (3L)²`, with `m_{k,L} = ∫_{Ω_L} ψ_L^k |Y|²`. -/
theorem moment_bound (Y : E2 → ℂ) (ψ : E2 → ℝ) (L Mψ ε v : ℝ) (k : ℕ) (hL : 0 < L)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hYc : Continuous Y) (hψc : Continuous ψ)
    (hψ0 : ∀ z, 0 ≤ ψ z) (hψM : ∀ z, ψ z ≤ Mψ) (hk : 1 ≤ k) (hε0 : 0 ≤ ε)
    (hε : ∀ x, L ≤ ‖x‖ → |‖Y x‖ ^ 2 - v ^ 2| ≤ ε) :
    |(∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ k * ‖Y x‖ ^ 2) -
        v ^ 2 * (L ^ 2 * ∫ z, ψ z ^ k)| ≤ Mψ ^ k * ε * (Real.pi * (3 * L) ^ 2) := by
  have hψLc : Continuous (profileL ψ L) := hψc.comp (continuous_const_smul L⁻¹)
  have hM : 0 ≤ Mψ := (hψ0 0).trans (hψM 0)
  have i1 : IntegrableOn (fun x => profileL ψ L x ^ k * ‖Y x‖ ^ 2) (ball 0 (3 * L)) :=
    (((hψLc.pow k).mul (hYc.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (3 * L))).mono_set ball_subset_closedBall
  have i2 : IntegrableOn (fun x => v ^ 2 * profileL ψ L x ^ k) (ball 0 (3 * L)) :=
    ((continuous_const.mul (hψLc.pow k)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (3 * L))).mono_set ball_subset_closedBall
  have hval : ∫ x in ball (0 : E2) (3 * L), v ^ 2 * profileL ψ L x ^ k =
      v ^ 2 * (L ^ 2 * ∫ z, ψ z ^ k) := by
    rw [integral_const_mul, ← integral_profile_pow ψ L hL k]
    congr 1
    have := setIntegral_ball_profile ψ L hL hsupp (fun x => profileL ψ L x ^ (k - 1))
    rw [show (fun x => profileL ψ L x ^ k) = fun x => profileL ψ L x * profileL ψ L x ^ (k - 1) by
      funext x; rw [← pow_succ', Nat.sub_add_cancel hk]]
    exact this
  rw [← hval, ← integral_sub i1 i2]
  have hvol : volume.real (ball (0 : E2) (3 * L)) = Real.pi * (3 * L) ^ 2 := by
    rw [Measure.real, volume_ball2 _ (by positivity)]
  rw [← hvol, ← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x _ => ?_
  rw [Real.norm_eq_abs]
  by_cases hx : L ≤ ‖x‖
  · have e : profileL ψ L x ^ k * ‖Y x‖ ^ 2 - v ^ 2 * profileL ψ L x ^ k =
        profileL ψ L x ^ k * (‖Y x‖ ^ 2 - v ^ 2) := by ring
    have hp0 : 0 ≤ profileL ψ L x ^ k := pow_nonneg (hψ0 (L⁻¹ • x)) k
    rw [e, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul (pow_le_pow_left₀ (hψ0 (L⁻¹ • x)) (hψM (L⁻¹ • x)) k) (hε x hx) (abs_nonneg _)
      (pow_nonneg hM k)
  · have h0 := (profileL_zero_outside ψ L hL hsupp x (fun h => hx h.1)).1
    rw [h0, zero_pow (by omega)]; simp
    exact mul_nonneg (pow_nonneg hM k) hε0


/-- **The deficit on `Ω_L` converges**: `d_L = ∫_{B_{3L}} (v² − |Y|²) → M_def`. -/
theorem deficit_tendsto (g : E2 → ℝ) (hg : Integrable g) :
    Tendsto (fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), g x) atTop (𝓝 (∫ x, g x)) := by
  classical
  simp_rw [← integral_indicator measurableSet_ball]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
  · exact Eventually.of_forall fun L => (hg.indicator measurableSet_ball).aestronglyMeasurable
  · refine Eventually.of_forall fun L => Eventually.of_forall fun x => ?_
    rw [Set.indicator_apply]; split_ifs <;> simp
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (‖x‖ / 3)] with L hL
    rw [Set.indicator_of_mem (by simp only [mem_ball, dist_zero_right]; linarith)]

/-- **The norm condition** `∫_{Ω_L} |Y_L|² = v² |Ω_L|` is `2 m₁ s + m₂ s² = d_L`. -/
theorem norm_condition (Y : E2 → ℂ) (ψ : E2 → ℝ) (L s v : ℝ) (hYc : Continuous Y)
    (hψc : Continuous ψ) :
    (∫ x in ball (0 : E2) (3 * L), ‖compField ψ L s Y x‖ ^ 2) =
        v ^ 2 * volume.real (ball (0 : E2) (3 * L)) ↔
      2 * (∫ x in ball (0 : E2) (3 * L), profileL ψ L x * ‖Y x‖ ^ 2) * s +
        (∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ 2 * ‖Y x‖ ^ 2) * s ^ 2 =
      ∫ x in ball (0 : E2) (3 * L), (v ^ 2 - ‖Y x‖ ^ 2) := by
  have hψLc : Continuous (profileL ψ L) := hψc.comp (continuous_const_smul L⁻¹)
  have io : ∀ {f : E2 → ℝ}, Continuous f → IntegrableOn f (ball 0 (3 * L)) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (3 * L))).mono_set
      ball_subset_closedBall
  have hw := io (f := fun x => ‖Y x‖ ^ 2) (hYc.norm.pow 2)
  have h1 := io (f := fun x => profileL ψ L x * ‖Y x‖ ^ 2) (hψLc.mul (hYc.norm.pow 2))
  have h2 := io (f := fun x => profileL ψ L x ^ 2 * ‖Y x‖ ^ 2) ((hψLc.pow 2).mul (hYc.norm.pow 2))
  have e : ∀ x, ‖compField ψ L s Y x‖ ^ 2 =
      ‖Y x‖ ^ 2 + 2 * s * (profileL ψ L x * ‖Y x‖ ^ 2) + s ^ 2 * (profileL ψ L x ^ 2 * ‖Y x‖ ^ 2) := by
    intro x
    simp only [compField, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp_rw [e]
  have a1 : IntegrableOn (fun x => ‖Y x‖ ^ 2 + 2 * s * (profileL ψ L x * ‖Y x‖ ^ 2))
      (ball 0 (3 * L)) := hw.add (h1.const_mul (2 * s))
  have a2 : IntegrableOn (fun x => s ^ 2 * (profileL ψ L x ^ 2 * ‖Y x‖ ^ 2)) (ball 0 (3 * L)) :=
    h2.const_mul (s ^ 2)
  have a3 : IntegrableOn (fun x => 2 * s * (profileL ψ L x * ‖Y x‖ ^ 2)) (ball 0 (3 * L)) :=
    h1.const_mul (2 * s)
  have a4 : IntegrableOn (fun _ : E2 => v ^ 2) (ball 0 (3 * L)) :=
    integrableOn_const measure_ball_lt_top.ne
  rw [integral_add a1 a2, integral_add hw a3,
    integral_const_mul, integral_const_mul, integral_sub a4 hw,
    setIntegral_const, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- The positive root of the norm condition `2 m₁ s + m₂ s² = d`. -/
noncomputable def compensator (d m₁ m₂ : ℝ) : ℝ := d / (m₁ + Real.sqrt (m₁ ^ 2 + m₂ * d))

/-- **The compensator solves the norm condition** and is the unique positive root. -/
theorem compensator_root (d m₁ m₂ : ℝ) (hd : 0 < d) (h1 : 0 < m₁) (h2 : 0 < m₂) :
    0 < compensator d m₁ m₂ ∧
    2 * m₁ * compensator d m₁ m₂ + m₂ * compensator d m₁ m₂ ^ 2 = d ∧
    ∀ s, 0 < s → 2 * m₁ * s + m₂ * s ^ 2 = d → s = compensator d m₁ m₂ := by
  have hq : 0 ≤ m₁ ^ 2 + m₂ * d := by positivity
  set r := Real.sqrt (m₁ ^ 2 + m₂ * d) with hr
  have hr2 : r ^ 2 = m₁ ^ 2 + m₂ * d := Real.sq_sqrt hq
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hden : 0 < m₁ + r := by linarith
  have hroot : compensator d m₁ m₂ = (r - m₁) / m₂ := by
    unfold compensator
    rw [← hr, div_eq_div_iff hden.ne' h2.ne']
    nlinarith [hr2]
  refine ⟨div_pos hd hden, ?_, ?_⟩
  · rw [hroot]; field_simp; nlinarith [hr2]
  · intro s hs hsq
    rw [hroot, eq_div_iff h2.ne']
    -- s m₂ + m₁ is the positive square root of r²
    have h3 : (m₂ * s + m₁) ^ 2 = r ^ 2 := by nlinarith [hr2]
    have h4 : 0 ≤ m₂ * s + m₁ := by positivity
    have := (sq_eq_sq₀ h4 hr0).mp h3
    linarith

/-- **Compensator asymptotics** (Paper IV, eq. `eq:qegIVv44exactCompensator`): if `d_L → M`,
`m_{k,L}/L² → v²Ψ_k`, then `L² s_L → M/(2v²Ψ₁)`. -/
theorem compensator_asymptotics (d m₁ m₂ : ℝ → ℝ) (M A B : ℝ) (hA : 0 < A) (hB : 0 ≤ B)
    (hd : Tendsto d atTop (𝓝 M)) (h1 : Tendsto (fun L => m₁ L / L ^ 2) atTop (𝓝 A))
    (h2 : Tendsto (fun L => m₂ L / L ^ 2) atTop (𝓝 B)) :
    Tendsto (fun L => L ^ 2 * compensator (d L) (m₁ L) (m₂ L)) atTop (𝓝 (M / (2 * A))) := by
  have hdL : Tendsto (fun L => d L / L ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℝ => (L ^ 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using hd.mul this
  have hin : Tendsto (fun L => (m₁ L / L ^ 2) ^ 2 + (m₂ L / L ^ 2) * (d L / L ^ 2)) atTop
      (𝓝 (A ^ 2 + B * 0)) := (h1.pow 2).add (h2.mul hdL)
  rw [mul_zero, add_zero] at hin
  have hsq : Tendsto (fun L => Real.sqrt ((m₁ L / L ^ 2) ^ 2 + (m₂ L / L ^ 2) * (d L / L ^ 2)))
      atTop (𝓝 A) := by
    have := (Real.continuous_sqrt.tendsto _).comp hin
    rwa [Real.sqrt_sq hA.le] at this
  have hden : Tendsto (fun L => m₁ L / L ^ 2 +
      Real.sqrt ((m₁ L / L ^ 2) ^ 2 + (m₂ L / L ^ 2) * (d L / L ^ 2))) atTop (𝓝 (A + A)) :=
    h1.add hsq
  have hlim := hd.div hden (by linarith)
  rw [show A + A = 2 * A by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  have hL2 : 0 < L ^ 2 := by positivity
  unfold compensator
  have e : Real.sqrt ((m₁ L / L ^ 2) ^ 2 + (m₂ L / L ^ 2) * (d L / L ^ 2)) =
      Real.sqrt (m₁ L ^ 2 + m₂ L * d L) / L ^ 2 := by
    rw [show (m₁ L / L ^ 2) ^ 2 + (m₂ L / L ^ 2) * (d L / L ^ 2) =
        (m₁ L ^ 2 + m₂ L * d L) / (L ^ 2) ^ 2 by field_simp]
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hL2.le]
  show d L / (m₁ L / L ^ 2 + Real.sqrt ((m₁ L / L ^ 2) ^ 2 + (m₂ L / L ^ 2) * (d L / L ^ 2))) = _
  rw [e, ← add_div, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- **The cost limit** (eq. `eq:qegIVv44recoveryCost`): if the cost is `4 c v⁴ s_L² L² Ψ₂ + r_L`
with `L² r_L → 0` and `L² s_L → M/(2v²Ψ₁)`, then `L² ΔT → c M² Ψ₂/Ψ₁²`. -/
theorem cost_limit (s r : ℝ → ℝ) (c v M Ψ₁ Ψ₂ : ℝ) (hv : 0 < v) (hΨ : 0 < Ψ₁)
    (hs : Tendsto (fun L => L ^ 2 * s L) atTop (𝓝 (M / (2 * (v ^ 2 * Ψ₁)))))
    (hr : Tendsto (fun L => L ^ 2 * r L) atTop (𝓝 0)) :
    Tendsto (fun L => L ^ 2 * (4 * c * v ^ 4 * s L ^ 2 * L ^ 2 * Ψ₂ + r L)) atTop
      (𝓝 (c * M ^ 2 * Ψ₂ / Ψ₁ ^ 2)) := by
  have h := ((hs.pow 2).const_mul (4 * c * v ^ 4 * Ψ₂)).add hr
  have e : 4 * c * v ^ 4 * Ψ₂ * (M / (2 * (v ^ 2 * Ψ₁))) ^ 2 + 0 = c * M ^ 2 * Ψ₂ / Ψ₁ ^ 2 := by
    field_simp; ring
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun L => ?_)
  ring


set_option maxHeartbeats 4000000 in
/-- **Fixed-norm recovery cost of the critical vortex** (Paper IV, Thm. `thm:qegIVv44normRecovery`,
eq. `eq:qegIVv44recoveryCost`). With `d_L`, `m_{k,L}` the deficit and moments on `Ω_L = B_{3L}`,
`s_L` the unique positive root of the norm condition, and the exponential approach of the vortex to
the vacuum (Jaffe–Taubes, cited) in the form `L² ε_L → 0`, `L η_L → 0`:
`L² (𝒯_{Ω_L}[Y_L] − 𝒯_{Ω_L}[Y_*]) → c M_def² Ψ₂/Ψ₁²`. -/
theorem recovery_cost (K κ c v : ℝ) (B : E2 → ℝ) (a : E2 → Fin 2 → ℝ) (Y : E2 → ℂ)
    (ψ : E2 → ℝ) (Mψ Cψ W : ℝ) (ε η : ℝ → ℝ) (hv : 0 < v) (hc : 0 ≤ c) (hκ : 0 ≤ κ)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hY : Differentiable ℝ Y)
    (hψd : Differentiable ℝ ψ) (hψ0 : ∀ z, 0 ≤ ψ z) (hψM : ∀ z, ψ z ≤ Mψ)
    (hCψ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ Cψ) (hψne : ∃ z, ψ z ≠ 0) (hW : ∀ x, ‖Y x‖ ^ 2 ≤ W)
    (hε0 : ∀ L, 0 ≤ ε L) (hη0 : ∀ L, 0 ≤ η L)
    (hdec : ∀ L, 0 < L → ∀ x, L ≤ ‖x‖ → |‖Y x‖ ^ 2 - v ^ 2| ≤ ε L ∧ ∀ i, ‖covD Y a i x‖ ≤ η L)
    (hεL : Tendsto (fun L => L ^ 2 * ε L) atTop (𝓝 0))
    (hηL : Tendsto (fun L => L * η L) atTop (𝓝 0))
    (hdef : Integrable (fun x => v ^ 2 - ‖Y x‖ ^ 2)) (hM : 0 < ∫ x, (v ^ 2 - ‖Y x‖ ^ 2))
    (hI : ∀ L, 0 < L → ∀ s, IntegrableOn (ahDensity K κ c v B a Y) (ball 0 (3 * L)) ∧
      IntegrableOn (ahDensity K κ c v B a (compField ψ L s Y)) (ball 0 (3 * L))) :
    let d := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), (v ^ 2 - ‖Y x‖ ^ 2)
    let m₁ := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ 1 * ‖Y x‖ ^ 2
    let m₂ := fun L : ℝ => ∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ 2 * ‖Y x‖ ^ 2
    let sL := fun L : ℝ => compensator (d L) (m₁ L) (m₂ L)
    Tendsto (fun L => L ^ 2 * ((∫ x in ball (0 : E2) (3 * L),
        ahDensity K κ c v B a (compField ψ L (sL L) Y) x) -
        ∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a Y x)) atTop
      (𝓝 (c * (∫ x, (v ^ 2 - ‖Y x‖ ^ 2)) ^ 2 * (∫ z, ψ z ^ 2) / (∫ z, ψ z ^ 1) ^ 2)) := by
  intro d m₁ m₂ sL
  have hψc : Continuous ψ := hψd.continuous
  have hYc : Continuous Y := hY.continuous
  set M := ∫ x, (v ^ 2 - ‖Y x‖ ^ 2) with hMdef
  set Ψ₁ := ∫ z, ψ z ^ 1 with hΨ1
  set Ψ₂ := ∫ z, ψ z ^ 2 with hΨ2
  have hM0 : 0 ≤ Mψ := (hψ0 0).trans (hψM 0)
  have hC0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
  have hW0 : 0 ≤ W := (sq_nonneg _).trans (hW 0)
  -- positivity of Ψ₁, Ψ₂
  have hcs : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall (0 : E2) 2)
    (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (by simpa using (hsupp h).2)))
  obtain ⟨z0, hz0⟩ := hψne
  have hΨ1p : 0 < Ψ₁ := by
    simp only [hΨ1, pow_one]
    exact hψc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs (fun z => hψ0 z) hz0
  have hcs2 : HasCompactSupport (fun z => ψ z ^ 2) := HasCompactSupport.intro
    (isCompact_closedBall (0 : E2) 2) (fun x hx => by
      have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (f := ψ)
        (fun h => hx (by simpa using (hsupp h).2))
      simp [this])
  have hΨ2p : 0 < Ψ₂ := by
    simp only [hΨ2]
    exact (hψc.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs2
      (fun z => sq_nonneg _) (pow_ne_zero 2 hz0)
  -- ε → 0
  have hinv2 : Tendsto (fun L : ℝ => (L ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := hεL.mul hinv2
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    field_simp
  -- moments
  have hmom : ∀ k : ℕ, 1 ≤ k → Tendsto (fun L => (∫ x in ball (0 : E2) (3 * L),
      profileL ψ L x ^ k * ‖Y x‖ ^ 2) / L ^ 2) atTop (𝓝 (v ^ 2 * ∫ z, ψ z ^ k)) := by
    intro k hk
    rw [← tendsto_sub_nhds_zero_iff]
    have hb : Tendsto (fun L => Mψ ^ k * ε L * (Real.pi * 9)) atTop (𝓝 0) := by
      simpa using (hε.const_mul (Mψ ^ k)).mul_const (Real.pi * 9)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have h := moment_bound Y ψ L Mψ (ε L) v k hL hsupp hYc hψc hψ0 hψM hk (hε0 L)
      (fun x hx => (hdec L hL x hx).1)
    rw [Real.norm_eq_abs]
    have e : (∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ k * ‖Y x‖ ^ 2) / L ^ 2 -
        v ^ 2 * ∫ z, ψ z ^ k = ((∫ x in ball (0 : E2) (3 * L), profileL ψ L x ^ k * ‖Y x‖ ^ 2) -
        v ^ 2 * (L ^ 2 * ∫ z, ψ z ^ k)) / L ^ 2 := by field_simp
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < L ^ 2), div_le_iff₀ (by positivity)]
    calc _ ≤ Mψ ^ k * ε L * (Real.pi * (3 * L) ^ 2) := h
      _ = _ := by ring
  have hm1 := hmom 1 le_rfl
  have hm2 := hmom 2 (by norm_num)
  have hd : Tendsto d atTop (𝓝 M) := deficit_tendsto _ hdef
  -- the compensator
  have hσ : Tendsto (fun L => L ^ 2 * sL L) atTop (𝓝 (M / (2 * (v ^ 2 * Ψ₁)))) :=
    compensator_asymptotics d m₁ m₂ M (v ^ 2 * Ψ₁) (v ^ 2 * Ψ₂) (by positivity)
    (by positivity) hd hm1 hm2
  set σ0 := M / (2 * (v ^ 2 * Ψ₁)) with hσ0
  have hsL : Tendsto sL atTop (𝓝 0) := by
    have := hσ.mul hinv2
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    field_simp
  -- eventual positivity of the data and `0 ≤ s_L ≤ 1`
  have hdpos : ∀ᶠ L in atTop, 0 < d L := hd.eventually (lt_mem_nhds hM)
  have hm1pos : ∀ᶠ L in atTop, 0 < m₁ L := by
    filter_upwards [hm1.eventually (lt_mem_nhds (by positivity : (0:ℝ) < v ^ 2 * Ψ₁)),
      eventually_gt_atTop (0:ℝ)] with L h hL
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  have hm2pos : ∀ᶠ L in atTop, 0 < m₂ L := by
    filter_upwards [hm2.eventually (lt_mem_nhds (by positivity : (0:ℝ) < v ^ 2 * Ψ₂)),
      eventually_gt_atTop (0:ℝ)] with L h hL
    exact (div_pos_iff_of_pos_right (by positivity)).mp h
  have hs01 : ∀ᶠ L in atTop, 0 ≤ sL L ∧ sL L ≤ 1 := by
    filter_upwards [hdpos, hm1pos, hm2pos, hsL.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
      with L h1 h2 h3 h4
    exact ⟨(compensator_root (d L) (m₁ L) (m₂ L) h1 h2 h3).1.le, h4.le⟩
  -- the remainder
  set r := fun L => ((∫ x in ball (0 : E2) (3 * L),
      ahDensity K κ c v B a (compField ψ L (sL L) Y) x) -
      ∫ x in ball (0 : E2) (3 * L), ahDensity K κ c v B a Y x) -
      4 * c * (v ^ 2) ^ 2 * sL L ^ 2 * (L ^ 2 * Ψ₂) with hr
  have hrb : ∀ᶠ L in atTop, |r L| ≤
      integrandBound c κ v Mψ Cψ W (ε L) (η L) (sL L) L * (Real.pi * (3 * L) ^ 2) := by
    filter_upwards [hs01, eventually_gt_atTop (0:ℝ)] with L hs hL
    exact cost_remainder K κ c v B a Y ψ L (sL L) Mψ Cψ W (ε L) (η L) hL hs.1 hs.2 hc hκ hsupp hY
      hψd hψc hψ0 hψM hCψ hW (hε0 L) (hη0 L) (hdec L hL) (hI L hL (sL L)).1 (hI L hL (sL L)).2
  -- `L⁴ K_b → 0`
  set σ := fun L => L ^ 2 * sL L with hσdef
  have hF : Tendsto (fun L => c * (σ L ^ 2 * (4 * Mψ ^ 2 * ε L * (W + v ^ 2) +
      (4 * sL L * Mψ ^ 3 + sL L ^ 2 * Mψ ^ 4) * W ^ 2) +
      2 * σ L * (2 * Mψ + sL L * Mψ ^ 2) * W * (L ^ 2 * ε L)) +
      κ * ((2 * σ L * Mψ + σ L * sL L * Mψ ^ 2) * (L * η L) ^ 2 +
        2 * σ L * (1 + sL L * Mψ) * (L * η L) * Cψ * Real.sqrt W +
        σ L ^ 2 * Cψ ^ 2 * Real.sqrt W ^ 2 * (L ^ 2)⁻¹)) atTop (𝓝 0) := by
    have := ((((hσ.pow 2).mul ((((hε.const_mul (4 * Mψ ^ 2)).mul_const (W + v ^ 2))).add
      (((hsL.const_mul (4 * Mψ ^ 3)).add ((hsL.pow 2).mul_const (Mψ ^ 4))).mul_const (W ^ 2)))).add
      ((((hσ.const_mul 2).mul ((hsL.mul_const (Mψ ^ 2)).const_add (2 * Mψ))).mul_const W).mul
        hεL)).const_mul c).add
      ((((((hσ.mul_const (2 * Mψ)).add ((hσ.mul hsL).mul_const (Mψ ^ 2))).mul (hηL.pow 2)).add
        (((((hσ.const_mul 2).mul ((hsL.mul_const Mψ).const_add 1)).mul hηL).mul_const Cψ).mul_const
          (Real.sqrt W))).add ((((hσ.pow 2).mul_const (Cψ ^ 2)).mul_const (Real.sqrt W ^ 2)).mul hinv2)).const_mul κ)
    convert this using 2
    all_goals first | (simp; done) | ring
  have hLr : Tendsto (fun L => L ^ 2 * r L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((hF.const_mul (9 * Real.pi)).trans (by simp))
    filter_upwards [hrb, eventually_gt_atTop (0:ℝ)] with L h hL
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < L ^ 2)]
    calc L ^ 2 * |r L| ≤ L ^ 2 * (integrandBound c κ v Mψ Cψ W (ε L) (η L) (sL L) L *
          (Real.pi * (3 * L) ^ 2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
          simp only [integrandBound, hσdef]
          field_simp
          ring
  -- conclusion
  have hfin := cost_limit sL r c v M Ψ₁ Ψ₂ hv hΨ1p hσ hLr
  refine hfin.congr' (Eventually.of_forall fun L => ?_)
  simp only [hr]; ring


/-- **Zeros, winding and traces are unchanged**: `1 + sψ_L > 0` for `s ≥ 0`, so `Y_L` and `Y` have
the same zeros (hence the same winding), and the factor is one outside `B_{2L}`, in particular
near `∂Ω_L`, so the boundary traces coincide. -/
theorem compField_zeros (ψ : E2 → ℝ) (L s : ℝ) (Y : E2 → ℂ) (hs : 0 ≤ s)
    (hψ0 : ∀ z, 0 ≤ ψ z) (x : E2) : compField ψ L s Y x = 0 ↔ Y x = 0 := by
  have h : (1 + s * profileL ψ L x : ℝ) ≠ 0 := by
    have := mul_nonneg hs (hψ0 (L⁻¹ • x)); unfold profileL; linarith
  simp only [compField, mul_eq_zero, Complex.ofReal_eq_zero, h, false_or]

theorem compField_trace (ψ : E2 → ℝ) (L s : ℝ) (Y : E2 → ℂ) (hL : 0 < L)
    (hsupp : tsupport ψ ⊆ {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (x : E2) (hx : 2 * L < ‖x‖) :
    compField ψ L s Y x = Y x := by
  have := (profileL_zero_outside ψ L hL hsupp x (fun h => by linarith [h.2])).1
  simp [compField, this]

/-- **The fixed-norm gap** (eq. `eq:qegIVv44infimumGap`): if the fixed-norm infimum lies between the
Bogomolny energy (lower bound: the Bogomolny boundary identity, cited) and the energy of the
compensated competitor, and `L² (𝒯[Y_L] − 𝒯[Y_*])` converges, then
`0 ≤ E_L^norm − E_L^BPS` and `L² (E_L^norm − E_L^BPS)` is eventually bounded: the gap is `O(L⁻²)`. -/
theorem infimum_gap (Enorm EBPS Tcomp : ℝ → ℝ) (ℓ : ℝ)
    (hlow : ∀ L, EBPS L ≤ Enorm L) (hup : ∀ L, Enorm L ≤ Tcomp L)
    (hlim : Tendsto (fun L => L ^ 2 * (Tcomp L - EBPS L)) atTop (𝓝 ℓ)) :
    (∀ L, 0 ≤ Enorm L - EBPS L) ∧
      ∀ᶠ L in atTop, L ^ 2 * (Enorm L - EBPS L) ≤ ℓ + 1 := by
  refine ⟨fun L => sub_nonneg.mpr (hlow L), ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one ℓ))] with L hL
  have : L ^ 2 * (Enorm L - EBPS L) ≤ L ^ 2 * (Tcomp L - EBPS L) :=
    mul_le_mul_of_nonneg_left (by linarith [hup L]) (sq_nonneg L)
  linarith

end QEG.PaperIV.Recovery
