module

public import Mathlib

/-!
# Paper V, main Prop. 13.14: the retarded kernel of the homogeneous memory mode

* `rescaled_equation`: with `M = a^{-3/2}u`, `Ṁ = a^{-3/2}(u̇ − (3/2)Hu)`,
  `M̈ = a^{-3/2}(ü − 3Hu̇ + ((9/4)H² − (3/2)Ḣ)u)`, the memory equation at `k = 0` with constant `K_M` and
  zero damping, `K(M̈ + 3HṀ + ω_M²M) = J`, is `ü + (ω_M² − (9/4)H² − (3/2)Ḣ)u = a^{3/2}J/K`.
* `rescaled_derivative`: the first of those derivative formulas, from `ȧ = Ha`.
* `rescaled_frequency`: on the flat radiation–matter–vacuum background with `ω_M² = 12Ω_ΛH₀²`,
  `ω_M² − (9/4)H² − (3/2)Ḣ = (39/4)Ω_ΛH₀² + (3/4)Ω_rH₀²a⁻⁴`: the matter density cancels.
* `age_bound`: the matter–vacuum age `H₀t₀ = (2/(3√Ω_Λ)) arsinh √(Ω_Λ/Ω_m)` is below one for
  `Ω_Λ ∈ [0.6911, 0.6914]` (Prop. 13.4); radiation only shortens the age.
* `kernel_phase`: then `ω_q t₀ < 2.6 < j_{1/4,1} = 2.7809` (first zero of `J_{1/4}`, CITED DLMF §10.21) and
  `< π`: the comparison solution `t^{1/2}J_{1/4}(ω_qt)` stays positive on `(0, t₀]` and, by Sturm–Picone
  (CITED), the retarded kernel is positive.
* `matter_era_ratio`: `(9/10)ω_M²t² = (2/5)(ω_M/H)²` for `H = 2/(3t)`; the amplitude
  `t⁻¹∫₀ᵗ t'^{-1/3}(t − t')dt' = (9/10)t^{2/3}` is `Cosmology.matter_era_amplitude`.

*Superseded values (old unit trace weight `a = 1`)*: with the vacuum volume weight `c₂ = ρ_vac/8` (`a = 1/4`)
the evaluated statements are in `PaperVN/MemoryVolN`.
-/

@[expose] public section

open Real

namespace QEG.PaperVN.MemoryKernelN

/-- **The rescaled mode equation** (algebraic step). -/
theorem rescaled_equation {p K H Hd ω u du ddu J : ℝ} (hp : 0 < p) (hK : K ≠ 0) :
    K * (p * (ddu - 3 * H * du + (9 / 4 * H ^ 2 - 3 / 2 * Hd) * u) +
        3 * H * (p * (du - 3 / 2 * H * u)) + ω ^ 2 * (p * u)) = J ↔
      ddu + (ω ^ 2 - 9 / 4 * H ^ 2 - 3 / 2 * Hd) * u = J / (K * p) := by
  have hp' : p ≠ 0 := hp.ne'
  constructor
  · intro h; rw [← h]; field_simp; ring
  · intro h; rw [eq_div_iff (mul_ne_zero hK hp')] at h; linear_combination h

/-- **The derivative of `M = a^{-3/2}u`** with `ȧ = Ha`. -/
theorem rescaled_derivative {a u : ℝ → ℝ} {t H du : ℝ} (ha0 : 0 < a t)
    (ha : HasDerivAt a (H * a t) t) (hu : HasDerivAt u du t) :
    HasDerivAt (fun s => a s ^ (-(3 / 2) : ℝ) * u s)
      (a t ^ (-(3 / 2) : ℝ) * (du - 3 / 2 * H * u t)) t := by
  have h1 : HasDerivAt (fun s => a s ^ (-(3 / 2) : ℝ))
      (H * a t * (-(3 / 2)) * a t ^ ((-(3 / 2) : ℝ) - 1)) t := by
    have := ha.rpow_const (p := -(3 / 2)) (Or.inl ha0.ne')
    convert this using 1
  have h2 := h1.mul hu
  convert h2 using 1
  rw [Real.rpow_sub ha0, Real.rpow_one]
  field_simp
  ring

/-- **The rescaled frequency**: the matter density cancels. -/
theorem rescaled_frequency {H Hd ω a H0 Or Om OL : ℝ} (_ha : a ≠ 0)
    (hH : H ^ 2 = H0 ^ 2 * (Or * a⁻¹ ^ 4 + Om * a⁻¹ ^ 3 + OL))
    (hHd : Hd = -H0 ^ 2 * (2 * Or * a⁻¹ ^ 4 + 3 / 2 * Om * a⁻¹ ^ 3))
    (hω : ω ^ 2 = 12 * OL * H0 ^ 2) :
    ω ^ 2 - 9 / 4 * H ^ 2 - 3 / 2 * Hd = 39 / 4 * OL * H0 ^ 2 + 3 / 4 * Or * H0 ^ 2 * a⁻¹ ^ 4 := by
  rw [hω, hH, hHd]; ring

/-- **The age of the matter–vacuum background is below the Hubble time**. -/
theorem age_bound {OL : ℝ} (h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) :
    2 / (3 * Real.sqrt OL) * Real.arsinh (Real.sqrt (OL / (1 - OL))) < 1 := by
  have hr2 : OL / (1 - OL) ≤ 2.2405 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hr0 : 0 ≤ OL / (1 - OL) := div_nonneg (by linarith) (by linarith)
  have hr : Real.sqrt (OL / (1 - OL)) ≤ 1.4969 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hs : Real.sqrt (1 + Real.sqrt (OL / (1 - OL)) ^ 2) ≤ 1.8002 := by
    rw [Real.sq_sqrt hr0, Real.sqrt_le_left (by norm_num)]; linarith
  have hexp : 3.2971 < Real.exp 1.24 := by
    have e := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.62 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at e
    norm_num at e
    have : Real.exp 1.24 = Real.exp 0.62 * Real.exp 0.62 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have harg : Real.sqrt (OL / (1 - OL)) + Real.sqrt (1 + Real.sqrt (OL / (1 - OL)) ^ 2) < Real.exp 1.24 := by
    linarith
  have hpos : 0 < Real.sqrt (OL / (1 - OL)) + Real.sqrt (1 + Real.sqrt (OL / (1 - OL)) ^ 2) := by
    have := Real.sqrt_nonneg (OL / (1 - OL))
    have : 0 < Real.sqrt (1 + Real.sqrt (OL / (1 - OL)) ^ 2) := Real.sqrt_pos.2 (by positivity)
    linarith
  have hlog : Real.arsinh (Real.sqrt (OL / (1 - OL))) < 1.24 := by
    unfold Real.arsinh
    rw [Real.log_lt_iff_lt_exp hpos]
    exact harg
  have hsq : 0.8313 < Real.sqrt OL := by
    rw [Real.lt_sqrt (by norm_num)]; linarith
  have hnn : 0 ≤ Real.arsinh (Real.sqrt (OL / (1 - OL))) :=
    Real.arsinh_nonneg_iff.2 (Real.sqrt_nonneg _)
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  nlinarith

/-- **The phase of the kernel at the present age**: `ω_q t₀ < 2.6`, below the first zero
`j_{1/4,1} = 2.7809` of `J_{1/4}` and below `π`. -/
theorem kernel_phase {OL x : ℝ} (_h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) (hx0 : 0 ≤ x) (hx : x < 1) :
    Real.sqrt (39 / 4 * OL) * x < 2.6 ∧ (2.6 : ℝ) < 2.7809 ∧ (2.6 : ℝ) < π := by
  have hs : Real.sqrt (39 / 4 * OL) < 2.6 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  refine ⟨?_, by norm_num, by linarith [Real.pi_gt_three, Real.pi_gt_d2]⟩
  have := Real.sqrt_nonneg (39 / 4 * OL)
  nlinarith

/-- **The matter-era ratio** `(9/10)ω²t² = (2/5)(ω/H)²` with `H = 2/(3t)`. -/
theorem matter_era_ratio {ω t : ℝ} (ht : 0 < t) :
    9 / 10 * ω ^ 2 * t ^ 2 = 2 / 5 * (ω / (2 / (3 * t))) ^ 2 := by
  field_simp; ring

end QEG.PaperVN.MemoryKernelN
