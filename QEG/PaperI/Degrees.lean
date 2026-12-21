module

public import QEG.PaperI.Normalization
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Paper I, §5: intrinsic scaling and metrological covariance

* Lemma «Propagation of the primitive mechanical degree»: `length_degree` (from
  `F(tv) = t² F(v)`), `dilation_fderiv`, `action_degree` (the two-derivative quadratic action has
  degree `D − 2`: `λ^D` from the measure, `λ⁻²` from the derivatives), `monopole_degree`,
  `centre_degree` (the first-moment centre has degree one), `termwise_homogeneity` (homogeneity of
  the modal action forces each coefficient to scale), `modal_degrees` (`m, K, J` of degrees
  `D − 3, D − 5, D − 4`), `amplitude_not_dilation`.
* Theorem «Rank-one active scaling of the primitive carrier law»: `piQEG_from_degrees`
  (the projection `π(L) = π(T) = π(M) = 1` is the degree assignment at `D = 4`),
  `piQEG_kernel` (the kernel is spanned by `LT⁻¹` and `LM⁻¹`).
* Proposition «Reference-coordinate covariance»: `reference_covariance`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Module

/-! ## Lengths -/

/-- **Comparison lengths have degree one**: `√F(λv) = λ √F(v)` for `λ > 0`. -/
theorem length_degree {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → ℝ)
    (hF : ∀ (t : ℝ) v, F (t • v) = t ^ 2 * F v) (lam : ℝ) (hlam : 0 < lam) (v : V) :
    Real.sqrt (F (lam • v)) = lam * Real.sqrt (F v) := by
  rw [hF, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam.le]

/-! ## The quadratic action -/

section Action

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem abs_inv_pow_inv {d : ℕ} {lam : ℝ} (hlam : 0 < lam) : |(lam⁻¹ ^ d)⁻¹| = lam ^ d := by
  rw [inv_pow, inv_inv, abs_of_pos (pow_pos hlam _)]

/-- The derivative of a dilated configuration `h_λ = h ∘ δ_λ⁻¹`. -/
theorem dilation_fderiv {h : E → F} (hd : Differentiable ℝ h) (lam : ℝ) (x : E) :
    fderiv ℝ (fun y => h (lam⁻¹ • y)) x = lam⁻¹ • fderiv ℝ h (lam⁻¹ • x) := by
  have hl : HasFDerivAt (fun y : E => lam⁻¹ • y) (lam⁻¹ • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul lam⁻¹
  have := ((hd _).hasFDerivAt.comp x hl).fderiv
  simp only [Function.comp_def] at this
  rw [this]
  ext v; simp

/-- **The scale-free quadratic action has degree `D − 2`.** For a two-derivative quadratic action
`S[h] = ∫ Q(∂h)`, with `Q(c L) = c² Q(L)`, the dilated configuration `h ∘ δ_λ⁻¹` has
`S = λ^{D−2} S[h]`. -/
theorem action_degree (μ : Measure E) [μ.IsAddHaarMeasure] (Q : (E →L[ℝ] F) → ℝ)
    (hQ : ∀ (c : ℝ) L, Q (c • L) = c ^ 2 * Q L) {h : E → F} (hd : Differentiable ℝ h)
    (lam : ℝ) (hlam : 0 < lam) :
    ∫ x, Q (fderiv ℝ (fun y => h (lam⁻¹ • y)) x) ∂μ =
      lam ^ finrank ℝ E * (lam⁻¹) ^ 2 * ∫ x, Q (fderiv ℝ h x) ∂μ := by
  simp_rw [dilation_fderiv hd lam, hQ]
  rw [integral_const_mul, Measure.integral_comp_smul μ (fun x => Q (fderiv ℝ h x)) lam⁻¹]
  rw [smul_eq_mul, abs_inv_pow_inv hlam]
  ring

/-- **The monopole of a dilated density scales by `λ^d`.** -/
theorem monopole_degree (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : E → ℝ) (lam : ℝ) (hlam : 0 < lam) :
    ∫ x, ρ (lam⁻¹ • x) ∂μ = lam ^ finrank ℝ E * ∫ x, ρ x ∂μ := by
  rw [Measure.integral_comp_smul μ ρ lam⁻¹, smul_eq_mul, abs_inv_pow_inv hlam]

/-- **The first-moment centre has degree one**: the dipole of the dilated density scales by
`λ^{d+1}` and the monopole by `λ^d`. -/
theorem centre_degree (μ : Measure E) [μ.IsAddHaarMeasure] (ρ : E → ℝ) (ℓ : E →L[ℝ] ℝ)
    (lam : ℝ) (hlam : 0 < lam) (hQ : ∫ x, ρ x ∂μ ≠ 0) :
    (∫ x, ℓ x * ρ (lam⁻¹ • x) ∂μ) / ∫ x, ρ (lam⁻¹ • x) ∂μ =
      lam * ((∫ x, ℓ x * ρ x ∂μ) / ∫ x, ρ x ∂μ) := by
  have h1 : ∫ x, ℓ x * ρ (lam⁻¹ • x) ∂μ = lam ^ finrank ℝ E * (lam * ∫ x, ℓ x * ρ x ∂μ) := by
    have e : (fun x => ℓ x * ρ (lam⁻¹ • x)) = fun x => lam * (fun y => ℓ y * ρ y) (lam⁻¹ • x) := by
      funext x; simp only [map_smul, smul_eq_mul]; field_simp
    rw [e, integral_const_mul, Measure.integral_comp_smul μ (fun y => ℓ y * ρ y) lam⁻¹,
      smul_eq_mul, abs_inv_pow_inv hlam]
    ring
  rw [h1, monopole_degree μ ρ lam hlam]
  have : lam ^ finrank ℝ E ≠ 0 := (pow_pos hlam _).ne'
  field_simp

end Action

/-! ## The modal action -/

/-- **Termwise homogeneity.** If `m' a + K' b + J' c = Λ (m a + K b + J c)` for all independent
values `a = ∫q̇²`, `b = ∫q²`, `c = ∫q` (the dilated modal action equals `Λ` times the original
for every history), each coefficient scales by `Λ`. -/
theorem termwise_homogeneity (m K J m' K' J' Λ : ℝ)
    (h : ∀ a b c : ℝ, m' * a + K' * b + J' * c = Λ * (m * a + K * b + J * c)) :
    m' = Λ * m ∧ K' = Λ * K ∧ J' = Λ * J := by
  refine ⟨?_, ?_, ?_⟩
  · have := h 1 0 0; linarith
  · have := h 0 1 0; linarith
  · have := h 0 0 1; linarith

/-- **The modal degrees.** With `deg S = D − 2`, `deg t = deg q = 1` and `deg q̇ = 0`, the terms
`∫ dt ½ m q̇²`, `∫ dt ½ K q²`, `∫ dt J q` have degrees `deg m + 1`, `deg K + 3`, `deg J + 2`,
each equal to `D − 2`: `deg m = D − 3`, `deg K = D − 5`, `deg J = D − 4`; at `D = 4`,
`(m, K, J, S, L = S/t, C = K⁻¹) ↦ (1, −1, 0, 2, 1, 1)`. -/
theorem modal_degrees (D pm pK pJ : ℤ) (hm : pm + 1 = D - 2) (hK : pK + 3 = D - 2)
    (hJ : pJ + 2 = D - 2) :
    pm = D - 3 ∧ pK = D - 5 ∧ pJ = D - 4 ∧
      (D = 4 → pm = 1 ∧ pK = -1 ∧ pJ = 0 ∧ D - 2 = 2 ∧ (D - 2) - 1 = 1 ∧ -pK = 1) := by
  refine ⟨by omega, by omega, by omega, fun h4 => ?_⟩
  subst h4; omega

/-- **Amplitude scaling is not a dilation of the complete comparison.** A dilation
`h ↦ λ^a h ∘ δ⁻¹` that is a common rescaling of `Ḡ + h` for every `h` has `λ^a = 1`. -/
theorem amplitude_not_dilation {V : Type*} [AddCommGroup V] [Module ℝ V] (Gbar : V) (s μ : ℝ)
    (h : ∀ v : V, Gbar + s • v = μ • (Gbar + v)) (hG : Gbar ≠ 0) : s = 1 ∧ μ = 1 := by
  have h0 := h 0
  simp only [smul_zero, add_zero] at h0
  have hμ : μ = 1 := by
    have : (1 - μ) • Gbar = 0 := by rw [sub_smul, one_smul, ← h0, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hG)).symm
  subst hμ
  have h1 := h Gbar
  simp only [one_smul] at h1
  have : (s - 1) • Gbar = 0 := by
    rw [sub_smul, one_smul]; exact sub_eq_zero.mpr (add_left_cancel h1)
  exact ⟨sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hG), rfl⟩

/-! ## Rank-one scaling -/

/-- **The projection `π_QEG` is the degree assignment.** The degrees of a length (`q`), a duration
(`t`) and a mass (`m`) at `D = 4` are all one; the homomorphism `L^a T^b M^c ↦ a p_q + b p_t + c p_m`
is `a + b + c`. -/
theorem piQEG_from_degrees (pq pt pm : ℤ) (hq : pq = 1) (ht : pt = 1) (hm : pm = 4 - 3)
    (a b c : ℤ) : a * pq + b * pt + c * pm = a + b + c := by
  subst hq ht; rw [hm]; ring

/-- **The kernel of `π_QEG` is spanned by `LT⁻¹` and `LM⁻¹`.** -/
theorem piQEG_kernel (a b c : ℤ) (h : a + b + c = 0) :
    (a, b, c) = (-b) • ((1 : ℤ), (-1 : ℤ), (0 : ℤ)) + (-c) • ((1 : ℤ), (0 : ℤ), (-1 : ℤ)) := by
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by linarith, by ring, by ring⟩

/-- **Proposition «Reference-coordinate covariance».** -/
theorem reference_covariance (x U lam : ℝ) (p : ℤ) (hlam : 0 < lam) :
    (lam ^ p * x) * (lam ^ (-p) * U) = x * U := by
  rw [zpow_neg]
  have : lam ^ p ≠ 0 := zpow_ne_zero p hlam.ne'
  field_simp

end QEG.PaperI
