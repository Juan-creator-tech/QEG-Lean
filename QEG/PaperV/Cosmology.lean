module

public import Mathlib

/-!
# Paper V, Section 13: formation and exterior readings of the static carrier

* Prop. 13.1 (field-energy partition of a homogeneous ball): `ball_interior_energy`,
  `ball_exterior_energy`, `five_sixths`.
* Thm. 13.2 (readout coefficient), items (b) and (d): `ball_potential_mean`,
  `comoving_friedmann`.
* Prop. 13.3 (convex mixture): `coherent_coefficient`, `convex_mixture`.
* Prop. 13.5 (energy balance of the flux reading): `flux_balance`.
* Prop. 13.7 (offset and distance-ladder rate): `ladder_rate`, `duality_eta`.
* Prop. 13.8 (aligned phase-amplitude image): `zAmp`, `aligned_phase`.
* Prop. 13.9 (quadratic onset): `quadratic_onset`.
* Prop. 13.10 (reduced scalar-mode equation): `memory_equation`.
* Thm. 13.11 (memory response, one-pole transfer): `one_pole`.
* Prop. 13.12 (ii) (matter-era amplitude): `matter_era_amplitude`.
* Prop. 13.13 (retarded impulse kernel): `retarded_kernel`.
* Prop. 13.14 (monotone passive crossover, finite spectrum): `passiveF`, `passive_crossover`.
* Cor. 13.15 (Laplace form of the readout): `laplace_crossover`.
* Thm. 13.17 (Bianchi transfer): `bianchi_split`, `reservoir_bounds`.
* Prop. 13.18 (luminal tensor propagation): `tensor_speed`.
* Thm. 13.19 (two-TT infrared memory law): `record_TT_density`, `TT_pair_amplitude`,
  `TT_spectral_coefficient`, `TT_gamma_zero`.
* Thm. 13.20 (zero-excitation preparation): `oscillator_ground`.
* Thm. 13.21 (Einstein–Boltzmann interface): `lensing_response`.
* Prop. 13.22 (exterior one-quantum vertex): `exterior_vertex`.
-/

@[expose] public section

open Real MeasureTheory Set intervalIntegral Filter Topology

namespace QEG.PaperV

/-! ## Prop. 13.1: complete field-energy partition of a homogeneous ball -/

/-- **Interior field energy** `∫₀^R (κ/2) (Q r/(4πκR³))² 4π r² dr = (1/10) Q²/(4πκR)`. -/
theorem ball_interior_energy (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    ∫ r in (0 : ℝ)..R, κ / 2 * (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2) =
      1 / 10 * (Q ^ 2 / (4 * π * κ * R)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ r : ℝ, κ / 2 * (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2) =
      Q ^ 2 / (8 * π * κ * R ^ 6) * r ^ 4 := by
    intro r; field_simp; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  ring

/-- **Exterior field energy** `∫_R^∞ (κ/2) (Q/(4πκr²))² 4π r² dr = ½ Q²/(4πκR)`. -/
theorem ball_exterior_energy (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    ∫ r in Ioi R, κ / 2 * (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2) =
      1 / 2 * (Q ^ 2 / (4 * π * κ * R)) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : ∀ r ∈ Ioi R, κ / 2 * (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2) =
      Q ^ 2 / (8 * π * κ) * r ^ (-2 : ℝ) := by
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    rw [rpow_neg hr0.le, rpow_two]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hR]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, rpow_neg_one]
  field_simp
  ring

/-- **The partition** `U_form = (3/5) Q²/(4πκR)`, `U_ext/U_form = 5/6`, `U_int/U_form = 1/6`. -/
theorem five_sixths (U : ℝ) (hU : U ≠ 0) :
    1 / 10 * U + 1 / 2 * U = 3 / 5 * U ∧ (1 / 2 * U) / (3 / 5 * U) = 5 / 6 ∧
      (1 / 10 * U) / (3 / 5 * U) = 1 / 6 := by
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-! ## Thm. 13.2: readout coefficient of a determination -/

/-- (b) **The conjugate responses.** The interior potential of the ball,
`φ = Q(3R² - r²)/(8πκR³)`, has volume mean `(6/5) Q/(4πκR) = dU_form/dQ` and boundary value
`Q/(4πκR) = dU_ext/dQ`. -/
theorem ball_potential_mean (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    (∫ r in (0 : ℝ)..R, Q * (3 * R ^ 2 - r ^ 2) / (8 * π * κ * R ^ 3) * (4 * π * r ^ 2)) /
        (4 * π * R ^ 3 / 3) = 6 / 5 * (Q / (4 * π * κ * R)) ∧
      Q * (3 * R ^ 2 - R ^ 2) / (8 * π * κ * R ^ 3) = Q / (4 * π * κ * R) ∧
      HasDerivAt (fun q => 3 / 5 * (q ^ 2 / (4 * π * κ * R))) (6 / 5 * (Q / (4 * π * κ * R))) Q ∧
      HasDerivAt (fun q => 1 / 2 * (q ^ 2 / (4 * π * κ * R))) (Q / (4 * π * κ * R)) Q := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, by field_simp; ring, ?_, ?_⟩
  · have e : ∀ r : ℝ, Q * (3 * R ^ 2 - r ^ 2) / (8 * π * κ * R ^ 3) * (4 * π * r ^ 2) =
        Q / (2 * κ * R ^ 3) * (3 * R ^ 2 * r ^ 2 - r ^ 4) := by
      intro r; field_simp; ring
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    · field_simp; ring
    · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
    · exact (continuous_pow 4).intervalIntegrable _ _
  · have h := ((hasDerivAt_pow 2 Q).div_const (4 * π * κ * R)).const_mul (3 / 5)
    convert h using 1; push_cast; ring
  · have h := ((hasDerivAt_pow 2 Q).div_const (4 * π * κ * R)).const_mul (1 / 2)
    convert h using 1; push_cast; ring

/-- (d) **Expansion of a comoving ball.** Energy conservation
`(3/10) M R₀² ȧ² - (3/5) G M²/(a R₀) = E` gives `H² = (8πG/3) ρ - K c²/a²` with
`ρ = 3M/(4πR₀³a³)` and `K = -10E/(3 M c² R₀²)`. -/
theorem comoving_friedmann (G M R0 a da E c : ℝ) (hM : M ≠ 0) (hR : R0 ≠ 0) (ha : a ≠ 0)
    (hc : c ≠ 0) (henergy : 3 / 10 * M * R0 ^ 2 * da ^ 2 - 3 / 5 * G * M ^ 2 / (a * R0) = E) :
    (da / a) ^ 2 = 8 * π * G / 3 * (3 * M / (4 * π * R0 ^ 3 * a ^ 3)) -
      (-(10 * E) / (3 * M * c ^ 2 * R0 ^ 2)) * c ^ 2 / a ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [← henergy]
  field_simp
  ring

/-! ## Prop. 13.3: convex mixture of the two determinations -/

/-- **The coherent coefficient** of a source element with exterior fraction `e`:
`[(1 - e)(3/5) + e/2]/(3/5) = 1 - e/6`. -/
theorem coherent_coefficient (e : ℝ) : ((1 - e) * (3 / 5) + e * (1 / 2)) / (3 / 5) = 1 - e / 6 := by
  ring

/-- **Convex mixture.** A positively weighted average of the coefficients `1 - eᵢ/6` with
`eᵢ ∈ [0,1]` is `1 - f/6` with `f` the weighted exterior fraction, and lies in `[5/6, 1]`. -/
theorem convex_mixture {ι : Type*} (s : Finset ι) (w e : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hW : 0 < ∑ i ∈ s, w i) (he : ∀ i ∈ s, 0 ≤ e i ∧ e i ≤ 1) :
    let f := (∑ i ∈ s, w i * e i) / ∑ i ∈ s, w i
    (∑ i ∈ s, w i * (1 - e i / 6)) / ∑ i ∈ s, w i = 1 - f / 6 ∧
      5 / 6 ≤ 1 - f / 6 ∧ 1 - f / 6 ≤ 1 := by
  intro f
  have hf0 : 0 ≤ f := div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (he i hi).1)
    hW.le
  have hf1 : f ≤ 1 := by
    rw [div_le_one hW]
    exact Finset.sum_le_sum fun i hi => by nlinarith [hw i hi, (he i hi).2]
  refine ⟨?_, by linarith, by linarith⟩
  simp only [f]
  rw [show (∑ i ∈ s, w i * (1 - e i / 6)) = ∑ i ∈ s, w i - (∑ i ∈ s, w i * e i) / 6 by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring]
  field_simp

/-! ## Prop. 13.5: energy balance of the flux reading -/

/-- **Energy balance.** With `S = μ F`, `μ = 1 - e/6`: `F - S = (e/6) F`, and for `e = 1`,
`(F - S)/S = 1/5 = U_int/U_ext`. -/
theorem flux_balance (F e : ℝ) (hF : F ≠ 0) :
    F - (1 - e / 6) * F = e / 6 * F ∧
      (F - (1 - 1 / 6) * F) / ((1 - 1 / 6) * F) = 1 / 5 ∧ (1 / 10 : ℝ) / (1 / 2) = 1 / 5 := by
  refine ⟨by ring, ?_, by norm_num⟩
  field_simp
  try ring
  try norm_num

/-! ## Prop. 13.7: supernova offset and distance-ladder rate -/

/-- **Distance-ladder rate.** For `e = 1` the received flux is `F = (6/5) L/(4π r²)`; the inferred
distance is `√(5/6) r`, and `H = c z/d` is `√(6/5)` times the expansion rate. -/
theorem ladder_rate (L r cz : ℝ) (hL : 0 < L) (hr : 0 < r) :
    let F := 6 / 5 * (L / (4 * π * r ^ 2))
    let d := Real.sqrt (L / (4 * π * F))
    d = Real.sqrt (5 / 6) * r ∧ cz / d = Real.sqrt (6 / 5) * (cz / r) := by
  intro F d
  have hpi : 0 < π := Real.pi_pos
  have hd : d = Real.sqrt (5 / 6) * r := by
    simp only [d, F]
    rw [show L / (4 * π * (6 / 5 * (L / (4 * π * r ^ 2)))) = 5 / 6 * r ^ 2 by field_simp,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq hr.le]
  refine ⟨hd, ?_⟩
  rw [hd]
  have h56 : Real.sqrt (5 / 6) * Real.sqrt (6 / 5) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hs : Real.sqrt (5 / 6) ≠ 0 := by positivity
  field_simp
  first
    | linear_combination (-cz) * h56
    | linear_combination cz * h56

/-- **Distance duality beyond the transition**: `η = (6/5)^{-1/2} = √(5/6)`. -/
theorem duality_eta : Real.sqrt (6 / 5)⁻¹ = Real.sqrt (5 / 6) := by norm_num

/-! ## Prop. 13.8: aligned phase-amplitude image -/

/-- The comparison amplitude `z_X = N_g N_Δ (σ_X/N_Δ)^{-1/2}`. -/
noncomputable def zAmp (Ng NΔ σ : ℝ) : ℝ := Ng * NΔ * (σ / NΔ) ^ (-(1 / 2 : ℝ))

/-- **The exterior seed** `z_ext/z_form = √(6/5)`, and every aligned mixture lies between them. -/
theorem aligned_phase (Ng NΔ : ℝ) (hg : 0 < Ng) (hΔ : 0 < NΔ) (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) :
    zAmp Ng NΔ (1 / 2) / zAmp Ng NΔ (3 / 5) = Real.sqrt (6 / 5) ∧
      zAmp Ng NΔ (3 / 5) ≤ zAmp Ng NΔ ((1 - f) * (3 / 5) + f * (1 / 2)) ∧
      zAmp Ng NΔ ((1 - f) * (3 / 5) + f * (1 / 2)) ≤ zAmp Ng NΔ (1 / 2) := by
  have hc : 0 < Ng * NΔ := mul_pos hg hΔ
  have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → zAmp Ng NΔ b ≤ zAmp Ng NΔ a := by
    intro a b ha hab
    simp only [zAmp]
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact Real.rpow_le_rpow_of_nonpos (div_pos ha hΔ) (div_le_div_of_nonneg_right hab hΔ.le)
      (by norm_num)
  refine ⟨?_, hmono _ _ (by nlinarith) (by nlinarith), hmono _ _ (by norm_num) (by nlinarith)⟩
  simp only [zAmp]
  rw [mul_div_mul_left _ _ hc.ne', ← Real.div_rpow (by positivity) (by positivity)]
  rw [show (1 / 2 / NΔ) / (3 / 5 / NΔ) = (6 / 5)⁻¹ by field_simp; norm_num,
    Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, Real.sqrt_eq_rpow]

/-! ## Prop. 13.9: quadratic onset of the field energy -/

/-- **Quadratic onset.** For `∇Φ = ε a + ε² b`, `‖∇Φ‖² = ε²‖a‖² + ε³ (2⟨a,b⟩ + ε‖b‖²)`. -/
theorem quadratic_onset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E)
    (ε : ℝ) :
    ‖ε • a + ε ^ 2 • b‖ ^ 2 = ε ^ 2 * ‖a‖ ^ 2 + ε ^ 3 * (2 * inner ℝ a b + ε * ‖b‖ ^ 2) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
  simp only [Real.norm_eq_abs, conj_trivial, mul_pow, sq_abs, abs_pow]
  ring

/-! ## Prop. 13.10: the reduced scalar-mode equation -/

/-- **Euler–Lagrange with expansion.** `d(a³ K Ṁ)/dt = a³ (K M̈ + (3HK + K̇) Ṁ)` with `H = ȧ/a`. -/
theorem memory_equation (a K Md : ℝ → ℝ) (t da dK Mdd : ℝ) (ha : HasDerivAt a da t)
    (hK : HasDerivAt K dK t) (hM : HasDerivAt Md Mdd t) (ha0 : a t ≠ 0) :
    HasDerivAt (fun s => a s ^ 3 * K s * Md s)
      (a t ^ 3 * (K t * Mdd + (3 * (da / a t) * K t + dK) * Md t)) t := by
  have h := (((ha.pow 3).mul hK).mul hM)
  convert h using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  push_cast
  ring

/-! ## Thm. 13.11: memory response and scalar activation -/

/-- **One-pole static transfer** `H/(H + Z k²/a²) = k*²/(k² + k*²)`, `k*² = a² H/Z`. -/
theorem one_pole (HM ZM k a : ℝ) (hH : 0 < HM) (hZ : 0 < ZM) (ha : a ≠ 0) :
    HM / (HM + ZM * k ^ 2 / a ^ 2) = (a ^ 2 * HM / ZM) / (k ^ 2 + a ^ 2 * HM / ZM) := by
  have h1 : HM + ZM * k ^ 2 / a ^ 2 ≠ 0 := by positivity
  have h2 : k ^ 2 + a ^ 2 * HM / ZM ≠ 0 := by positivity
  field_simp
  ring

/-! ## Prop. 13.13: the retarded impulse kernel -/

/-- **Retarded kernel.** `g(t) = e^{-βt} sin(ωt)/(Kω)` solves
`K g'' + 2βK g' + K(ω² + β²) g = 0` with `g(0) = 0`, `g'(0) = 1/K`. -/
theorem retarded_kernel (K β ω : ℝ) (hK : K ≠ 0) (hω : ω ≠ 0) :
    let g := fun t : ℝ => exp (-β * t) * sin (ω * t) / (K * ω)
    let g' := fun t : ℝ => exp (-β * t) * (ω * cos (ω * t) - β * sin (ω * t)) / (K * ω)
    let g'' := fun t : ℝ =>
      exp (-β * t) * ((β ^ 2 - ω ^ 2) * sin (ω * t) - 2 * β * ω * cos (ω * t)) / (K * ω)
    (∀ t, HasDerivAt g (g' t) t) ∧ (∀ t, HasDerivAt g' (g'' t) t) ∧
      (∀ t, K * g'' t + 2 * β * K * g' t + K * (ω ^ 2 + β ^ 2) * g t = 0) ∧
      g 0 = 0 ∧ g' 0 = 1 / K := by
  intro g g' g''
  have he : ∀ t, HasDerivAt (fun t => exp (-β * t)) (exp (-β * t) * (-β)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (-β)).exp
  have hs : ∀ t, HasDerivAt (fun t => sin (ω * t)) (cos (ω * t) * ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).sin
  have hc : ∀ t, HasDerivAt (fun t => cos (ω * t)) (-sin (ω * t) * ω) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul ω).cos
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, by simp [g], ?_⟩
  · have := ((he t).mul (hs t)).div_const (K * ω)
    convert this using 1; simp only [g']; ring
  · have := ((he t).mul (((hc t).const_mul ω).sub ((hs t).const_mul β))).div_const (K * ω)
    convert this using 1
    simp only [g'', Pi.sub_apply]; ring
  · simp only [g, g', g'']; field_simp; ring
  · simp only [g']; field_simp; simp

/-! ## Prop. 13.12 (ii): the matter-era retarded amplitude -/

/-- `t⁻¹ ∫₀ᵗ t'^{-1/3} (t - t') dt' = (9/10) t^{2/3}`. -/
theorem matter_era_amplitude (t : ℝ) (ht : 0 < t) :
    t⁻¹ * ∫ s in (0 : ℝ)..t, s ^ (-(1 / 3 : ℝ)) * (t - s) = 9 / 10 * t ^ (2 / 3 : ℝ) := by
  have e : ∀ s ∈ uIcc (0 : ℝ) t, s ^ (-(1 / 3 : ℝ)) * (t - s) =
      t * s ^ (-(1 / 3 : ℝ)) - s ^ (2 / 3 : ℝ) := by
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    rcases eq_or_lt_of_le hs.1 with h0 | hs0
    · subst h0; simp
    · rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, Real.rpow_add hs0, Real.rpow_one]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub
    ((intervalIntegrable_rpow' (by norm_num)).const_mul t) (intervalIntegrable_rpow' (by norm_num)),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
  rw [show (-(1 / 3 : ℝ)) + 1 = 2 / 3 by norm_num, show (2 / 3 : ℝ) + 1 = 5 / 3 by norm_num,
    show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num, Real.rpow_add ht, Real.rpow_one]
  field_simp
  ring

/-! ## Prop. 13.14: monotone passive scalar crossover (finite spectrum) -/

/-- The passive readout `F(λ) = ∑ wᵢ λ/(λ + sᵢ) / ∑ wᵢ` of a finite positive spectral measure. -/
noncomputable def passiveF {ι : Type*} (s : Finset ι) (w σ : ι → ℝ) (l : ℝ) : ℝ :=
  (∑ i ∈ s, w i * (l / (l + σ i))) / ∑ i ∈ s, w i

/-- **Monotone crossover.** With weights `wᵢ > 0`, spectrum `σᵢ ≥ 0` and some `σⱼ > 0`,
`0 < F(λ) < 1` and `F` is strictly increasing. -/
theorem passive_crossover {ι : Type*} (s : Finset ι) (w σ : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hσ : ∀ i ∈ s, 0 ≤ σ i) (j : ι) (hj : j ∈ s) (hσj : 0 < σ j) {l₁ l₂ : ℝ} (h1 : 0 < l₁)
    (h12 : l₁ < l₂) :
    0 < passiveF s w σ l₁ ∧ passiveF s w σ l₁ < 1 ∧ passiveF s w σ l₁ < passiveF s w σ l₂ := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos (fun i hi => hw i hi) ⟨j, hj⟩
  have hterm : ∀ l > 0, ∀ i ∈ s, 0 < l / (l + σ i) := fun l hl i hi =>
    div_pos hl (by linarith [hσ i hi])
  unfold passiveF
  refine ⟨?_, ?_, ?_⟩
  · exact div_pos (Finset.sum_pos (fun i hi => mul_pos (hw i hi) (hterm l₁ h1 i hi)) ⟨j, hj⟩) hW
  · rw [div_lt_one hW]
    apply Finset.sum_lt_sum
    · intro i hi
      have := hσ i hi
      have : l₁ / (l₁ + σ i) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith [hw i hi]
    · refine ⟨j, hj, ?_⟩
      have : l₁ / (l₁ + σ j) < 1 := by rw [div_lt_one (by linarith)]; linarith
      nlinarith [hw j hj]
  · apply div_lt_div_of_pos_right _ hW
    apply Finset.sum_lt_sum
    · intro i hi
      have hσi := hσ i hi
      have : l₁ / (l₁ + σ i) ≤ l₂ / (l₂ + σ i) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      exact mul_le_mul_of_nonneg_left this (hw i hi).le
    · refine ⟨j, hj, ?_⟩
      have : l₁ / (l₁ + σ j) < l₂ / (l₂ + σ j) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      exact mul_lt_mul_of_pos_left this (hw j hj)

/-! ## Cor. 13.15: the completely monotone memory kernel -/

/-- **Laplace form** `z/(z + s) = 1 - ∫₀^∞ s e^{-(z+s)t} dt` for `z, s > 0`. -/
theorem laplace_crossover (z s : ℝ) (hz : 0 < z) (hs : 0 ≤ s) :
    z / (z + s) = 1 - ∫ t in Ioi (0 : ℝ), s * exp (-(z + s) * t) := by
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  have : z + s ≠ 0 := by linarith
  field_simp
  ring

/-! ## Thm. 13.17: conserved split of the response fraction -/

/-- **Bianchi transfer.** For a conserved matter density `T` (`T' = 0`) and the activation
`X`, the coherent part `(1 - X/6) T` and the shear part `(X/6) T` exchange `Q = X' T/6` and have a
conserved sum. -/
theorem bianchi_split (T X : ℝ → ℝ) (t dX : ℝ) (hT : HasDerivAt T 0 t) (hX : HasDerivAt X dX t) :
    HasDerivAt (fun s => (1 - X s / 6) * T s) (-(dX * T t / 6)) t ∧
      HasDerivAt (fun s => X s / 6 * T s) (dX * T t / 6) t ∧
      (fun s => (1 - X s / 6) * T s + X s / 6 * T s) = T := by
  refine ⟨?_, ?_, funext fun s => by ring⟩
  · have := ((hX.div_const 6).const_sub 1).mul hT
    convert this using 1; ring
  · have := (hX.div_const 6).mul hT
    convert this using 1; ring

/-- **The density split** `ρ_sh/ρ_m = X/6 ≤ 1/6` and `ρ_sh/ρ_coh = X/(6 - X) ≤ 1/5`. -/
theorem reservoir_bounds (X ρ : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hρ : 0 < ρ) :
    X / 6 * ρ / ρ ≤ 1 / 6 ∧ (X / 6 * ρ) / ((1 - X / 6) * ρ) = X / (6 - X) ∧
      X / (6 - X) ≤ 1 / 5 := by
  have h6 : 0 < 6 - X := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc, div_self hρ.ne', mul_one]; linarith
  · field_simp
    try ring
  · rw [div_le_div_iff₀ h6 (by norm_num)]; linarith

/-! ## Prop. 13.18: luminal tensor propagation -/

/-- **Phase speed.** `K ω² = Z c² k²/a²` gives `ω a/k = c √(Z/K)`; for `K = Z` it is `c`. -/
theorem tensor_speed (K Z c k a ω : ℝ) (hK : 0 < K) (hZ : 0 < Z) (hc : 0 < c) (hk : 0 < k)
    (ha : 0 < a) (hω : 0 < ω) (hdisp : K * ω ^ 2 = Z * c ^ 2 * k ^ 2 / a ^ 2) :
    ω * a / k = c * Real.sqrt (Z / K) := by
  have hd : K * ω ^ 2 * a ^ 2 = Z * c ^ 2 * k ^ 2 := by rw [hdisp]; field_simp
  have h : (ω * a / k) ^ 2 = (c * Real.sqrt (Z / K)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    linear_combination hd
  have h1 : 0 ≤ ω * a / k := by positivity
  have h2 : 0 ≤ c * Real.sqrt (Z / K) := by positivity
  nlinarith [sq_nonneg (ω * a / k - c * Real.sqrt (Z / K)), sq_nonneg (ω * a / k + c * Real.sqrt (Z / K))]

/-! ## Thm. 13.19: universal two-TT infrared memory law -/

/-- **The cubic record–TT density.** On the record background `s_M = 1 - M/3` the TT density
`½(s^{-1/2} a - s^{-3/2} b)` (`a = (∂₀q)²`, `b = (∂₃q)²`) has linear term `(M/12)(a - 3b)`. -/
theorem record_TT_density (a b : ℝ) :
    HasDerivAt (fun M : ℝ => 1 / 2 * ((1 - M / 3) ^ (-(1 / 2 : ℝ)) * a -
      (1 - M / 3) ^ (-(3 / 2 : ℝ)) * b)) (1 / 12 * (a - 3 * b)) 0 := by
  have hs : HasDerivAt (fun M : ℝ => 1 - M / 3) (-(1 / 3)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).div_const 3).const_sub 1
  have h1 := hs.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
  have h2 := hs.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by norm_num))
  have := ((h1.mul_const a).sub (h2.mul_const b)).const_mul (1 / 2)
  convert this using 1
  norm_num
  ring

/-- **The pair amplitude.** On the null cone `Ω = |q|` the bracket contributes
`-Ω - 3|q|²/Ω = -4|q|`, so `|g| = |q|/3`. -/
theorem TT_pair_amplitude (q : ℝ) (hq : 0 < q) : |1 / 12 * (-q - 3 * q ^ 2 / q)| = q / 3 := by
  rw [show -q - 3 * q ^ 2 / q = -(4 * q) by field_simp; ring]
  rw [abs_of_neg (by nlinarith)]; ring

/-- **The spectral coefficient** `∑_A ½ · 4π (1/9)/((2π)³ 2⁵) = 1/(576π²)`. -/
theorem TT_spectral_coefficient :
    2 * (1 / 2 * (4 * π * (1 / 9) / ((2 * π) ^ 3 * 2 ^ 5))) = 1 / (576 * π ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp; ring

/-- **No infrared damping.** `π ρ'(ω)/ω = π ω³/(576π² c³) → 0` as `ω ↓ 0`. -/
theorem TT_gamma_zero (cT : ℝ) (hc : 0 < cT) :
    Tendsto (fun ω : ℝ => π * (ω ^ 4 / (576 * π ^ 2 * cT ^ 3)) / ω) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ω : ℝ => π * (ω ^ 3 / (576 * π ^ 2 * cT ^ 3))) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun ω : ℝ => π * (ω ^ 3 / (576 * π ^ 2 * cT ^ 3))) := by fun_prop
    simpa using this.tendsto 0
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  have : ω ≠ 0 := ne_of_gt hω
  field_simp

/-! ## Thm. 13.20: canonical zero-excitation preparation -/

/-- **Minimum energy of an oscillator.** If `⟨Q²⟩⟨P²⟩ ≥ ħ²/4`, then
`⟨P²⟩/2 + ω²⟨Q²⟩/2 ≥ ħω/2`, with equality at `⟨Q²⟩ = ħ/(2ω)`, `⟨P²⟩ = ħω/2`. -/
theorem oscillator_ground (ħ ω q2 p2 : ℝ) (hħ : 0 ≤ ħ) (hω : 0 < ω) (hq : 0 ≤ q2) (hp : 0 ≤ p2)
    (hunc : ħ ^ 2 / 4 ≤ q2 * p2) :
    ħ * ω / 2 ≤ p2 / 2 + ω ^ 2 * q2 / 2 ∧
      (ħ * ω / 2) / 2 + ω ^ 2 * (ħ / (2 * ω)) / 2 = ħ * ω / 2 := by
  refine ⟨?_, by field_simp; ring⟩
  have h1 : ħ * ω ≤ 2 * ω * Real.sqrt (q2 * p2) := by
    have : ħ / 2 ≤ Real.sqrt (q2 * p2) := by
      rw [show ħ / 2 = Real.sqrt ((ħ / 2) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    nlinarith
  have h2 : 2 * ω * Real.sqrt (q2 * p2) ≤ p2 + ω ^ 2 * q2 := by
    rw [Real.sqrt_mul hq]
    nlinarith [sq_nonneg (Real.sqrt p2 - ω * Real.sqrt q2), Real.sq_sqrt hq, Real.sq_sqrt hp]
  linarith

/-! ## Thm. 13.21: Einstein–Boltzmann interface -/

/-- **The lensing response** `Σ = μ_coh (1 + η_slip)/2` from the Poisson and lensing equations. -/
theorem lensing_response (k a G ρΔ μ η Sg Ψ : ℝ) (hc : a ^ 2 * G * ρΔ ≠ 0)
    (hΨ : -k ^ 2 * Ψ = 4 * π * a ^ 2 * G * μ * ρΔ)
    (hSg : -k ^ 2 * (η * Ψ + Ψ) = 8 * π * a ^ 2 * G * Sg * ρΔ) : Sg = μ / 2 * (1 + η) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have : 8 * π * (a ^ 2 * G * ρΔ) * Sg = 8 * π * (a ^ 2 * G * ρΔ) * (μ / 2 * (1 + η)) := by
    linear_combination -hSg + (1 + η) * hΨ
  exact mul_left_cancel₀ (by positivity) this

/-! ## Prop. 13.22: exterior reading of a primitive one-quantum vertex -/

/-- **Exterior vertex.** The displacement parameter `β_X = δQ (M ω_X/(2ħ))^{1/2}` with
`ω_X = (σ_X k/M)^{1/2}` scales as `σ_X^{1/4}`; the exterior/formation ratio is `(5/6)^{1/4}`. -/
theorem exterior_vertex (δQ M k ħ : ℝ) (hM : 0 < M) (hk : 0 < k) (hħ : 0 < ħ) (hδ : 0 < δQ) :
    let β := fun σ : ℝ => δQ * (M * (σ * k / M) ^ (1 / 2 : ℝ) / (2 * ħ)) ^ (1 / 2 : ℝ)
    β (1 / 2) / β (3 / 5) = (5 / 6 : ℝ) ^ (1 / 4 : ℝ) := by
  intro β
  simp only [β]
  have key : ∀ σ : ℝ, 0 < σ → δQ * (M * (σ * k / M) ^ (1 / 2 : ℝ) / (2 * ħ)) ^ (1 / 2 : ℝ) =
      δQ * (M * (k / M) ^ (1 / 2 : ℝ) / (2 * ħ)) ^ (1 / 2 : ℝ) * σ ^ (1 / 4 : ℝ) := by
    intro σ hσ
    rw [mul_div_assoc σ k M, Real.mul_rpow hσ.le (by positivity),
      show M * (σ ^ (1 / 2 : ℝ) * (k / M) ^ (1 / 2 : ℝ)) / (2 * ħ) =
        σ ^ (1 / 2 : ℝ) * (M * (k / M) ^ (1 / 2 : ℝ) / (2 * ħ)) by ring,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hσ.le]
    norm_num; ring
  rw [key _ (by norm_num), key _ (by norm_num), mul_div_mul_left _ _ (by positivity),
    ← Real.div_rpow (by norm_num) (by norm_num)]
  norm_num

end QEG.PaperV
