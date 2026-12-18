module

public import Mathlib

/-!
# Paper IV, Section 12: nonlinear thermodynamics and entropy production

* Planck integral and the Stefan–Boltzmann law: `moment_three`, `bose_series`, `bose_integral`,
  `stefan_boltzmann`; Wien's displacement condition: `wien_condition`.
* Natural-volume covector: `natural_volume_covector`.
* Memory kernel of a finite eliminated block: `memory_selfadjoint`.
* Telegrapher dispersion: `telegrapher_roots`, `telegrapher_decay`, `telegrapher_phase_speed`.
* Unruh, horizon entropy and Schwarzschild identities: `unruh_zero_point`, `horizon_entropy`,
  `schwarzschild_identities`.
-/

@[expose] public section

open Real MeasureTheory Set Filter Topology Matrix

namespace QEG.PaperIV

theorem moment_three (a : ℝ) (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(a * x)) = 6 / a ^ 4 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 3) (b := a) one_pos
    (by norm_num) ha
  have hcongr : ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(a * x)) =
      ∫ x in Ioi (0 : ℝ), x ^ (3 : ℝ) * exp (-a * x ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [rpow_one, neg_mul]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  rw [hcongr, h]
  have hG : Gamma ((3 + 1) / 1) = 6 := by
    rw [show ((3 : ℝ) + 1) / 1 = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG, show (-(3 + 1) / 1 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, rpow_intCast]
  rw [_root_.zpow_neg, zpow_ofNat]
  field_simp

theorem moment_three_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 3 * exp (-(a * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := a) (by norm_num)
    one_pos ha
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [rpow_one, neg_mul]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- `x³/(eˣ − 1) = Σₙ x³ e^{−(n+1)x}`. -/
theorem bose_series (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, x ^ 3 * exp (-(((n : ℝ) + 1) * x)) = x ^ 3 / (exp x - 1) := by
  have hr : ‖exp (-x)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ n : ℕ, x ^ 3 * exp (-(((n : ℝ) + 1) * x)) = x ^ 3 * exp (-x) * exp (-x) ^ n := by
    intro n; rw [← exp_natCast_mul, mul_assoc, ← exp_add]; ring_nf
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr]
  have hex : exp x - 1 ≠ 0 := by have := add_one_lt_exp hx.ne'; linarith
  have hE : exp x ≠ 0 := (exp_pos x).ne'
  rw [exp_neg]; field_simp

/-- `∫₀^∞ x³/(eˣ − 1) dx = π⁴/15`. -/
theorem bose_integral : ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) = π ^ 4 / 15 := by
  let F : ℕ → ℝ → ℝ := fun n x => x ^ 3 * exp (-(((n : ℝ) + 1) * x))
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    moment_three_integrable _ (hn1 n)
  have hval : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = 6 * (1 / (((n + 1 : ℕ) : ℝ)) ^ 4) := fun n => by
    simp only [F]; rw [moment_three _ (hn1 n)]; push_cast; field_simp
  have hnorm : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = 6 * (1 / (((n + 1 : ℕ) : ℝ)) ^ 4) := by
    intro n; rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have : 0 ≤ F n x := mul_nonneg (pow_nonneg (le_of_lt hx) 3) (exp_pos _).le
    exact Real.norm_of_nonneg this
  have hz : HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)) ^ 4) (π ^ 4 / 90) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simpa using this
  have hsum : HasSum (fun n : ℕ => 6 * (1 / (((n + 1 : ℕ) : ℝ)) ^ 4)) (6 * (π ^ 4 / 90)) :=
    hz.mul_left 6
  have hS : Summable fun n => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp only [hnorm]; exact hsum.summable
  have hmain := hasSum_integral_of_summable_integral_norm hint hS
  simp only [hval] at hmain
  have heq : ∫ x in Ioi (0 : ℝ), (∑' n, F n x) = ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => bose_series x hx
  rw [← heq, hmain.unique hsum]
  ring

/-- Wien's displacement condition: stationarity of `x⁵/(eˣ−1)` and a root in `(4, 5)`. -/
theorem wien_condition :
    (∀ x : ℝ, 0 < x → (5 * x ^ 4 * (exp x - 1) - x ^ 5 * exp x = 0 ↔ 5 * (1 - exp (-x)) = x)) ∧
    ∃ x ∈ Ioo (4 : ℝ) 5, 5 * (1 - exp (-x)) = x := by
  constructor
  · intro x hx
    have hE : exp x ≠ 0 := (exp_pos x).ne'
    have hx4 : x ^ 4 ≠ 0 := by positivity
    rw [exp_neg]
    constructor
    · intro h; field_simp
      have : x ^ 4 * (5 * (exp x - 1) - x * exp x) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' hx4
      · linarith
    · intro h; field_simp at h; linear_combination x ^ 4 * h
  · have hc : ContinuousOn (fun x : ℝ => 5 * (1 - exp (-x)) - x) (Icc 4 5) := by fun_prop
    have h4 : 0 < 5 * (1 - exp (-(4:ℝ))) - 4 := by
      have : exp (4:ℝ) > 5 := by
        have := Real.add_one_le_exp (4:ℝ)
        have h2 := Real.add_one_lt_exp (show (2:ℝ) ≠ 0 by norm_num)
        have : exp (4:ℝ) = exp 2 * exp 2 := by rw [← exp_add]; norm_num
        nlinarith
      rw [exp_neg]
      have : (exp 4)⁻¹ < 1 / 5 := by rw [inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) this
      linarith
    have h5 : 5 * (1 - exp (-(5:ℝ))) - 5 < 0 := by
      have := exp_pos (-(5:ℝ)); linarith
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Ioo' (by norm_num : (4:ℝ) ≤ 5) hc ⟨h5, h4⟩
    exact ⟨x, hx, by linarith [hx0]⟩

/-- Stefan–Boltzmann law of the thermal mode state. -/
theorem stefan_boltzmann {ħ c θ : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hθ : 0 < θ) :
    ħ / (π ^ 2 * c ^ 3) * ∫ ω in Ioi (0 : ℝ), ω ^ 3 / (exp (ħ * ω / θ) - 1)
      = π ^ 2 * θ ^ 4 / (15 * ħ ^ 3 * c ^ 3) := by
  set b := ħ / θ with hb
  have hb0 : 0 < b := div_pos hħ hθ
  have h1 : ∫ ω in Ioi (0 : ℝ), ω ^ 3 / (exp (ħ * ω / θ) - 1)
      = (b ^ 3)⁻¹ * ∫ ω in Ioi (0 : ℝ), (b * ω) ^ 3 / (exp (b * ω) - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ω _ => ?_
    simp only [hb]; field_simp
  have h2 := integral_comp_mul_left_Ioi (fun x : ℝ => x ^ 3 / (exp x - 1)) 0 hb0
  simp only [mul_zero, smul_eq_mul] at h2
  rw [h1, h2, bose_integral]
  simp only [hb]; field_simp

/-- Natural-volume covector `D(½ I₁)(R)[H] = ½ tr(R⁻¹ H)` in dimension three. -/
theorem natural_volume_covector (R H : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsUnit R.det) :
    HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (R + t • H).det) ((1 / 2 : ℝ) * (R⁻¹ * H).trace) 0 := by
  set A := R⁻¹ * H
  have hfac : ∀ t : ℝ, (R + t • H).det = R.det * (1 + t * A.trace + t ^ 2 * ((A.trace ^ 2 - (A * A).trace) / 2)
      + t ^ 3 * A.det) := by
    intro t
    have : R + t • H = R * (1 + t • A) := by
      rw [mul_add, mul_one, mul_smul_comm, ← mul_assoc, mul_nonsing_inv _ hR, one_mul]
    rw [this, det_mul]; congr 1
    simp [det_fin_three, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.one_apply]; ring
  have hp : HasDerivAt (fun t : ℝ => R.det * (1 + t * A.trace + t ^ 2 * ((A.trace ^ 2 - (A * A).trace) / 2)
      + t ^ 3 * A.det)) (R.det * A.trace) 0 := by
    have := ((((hasDerivAt_id' (0:ℝ)).mul_const A.trace).const_add 1).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const ((A.trace ^ 2 - (A * A).trace) / 2))).add
      ((hasDerivAt_pow 3 (0:ℝ)).mul_const A.det) |>.const_mul R.det
    convert this using 1; simp
  have hne : R.det * (1 + 0 * A.trace + 0 ^ 2 * ((A.trace ^ 2 - (A * A).trace) / 2) + 0 ^ 3 * A.det) ≠ 0 := by
    simpa using hR.ne_zero
  have hl := (hp.log hne).const_mul (1 / 2 : ℝ)
  have hfun : (fun t : ℝ => (1 / 2 : ℝ) * Real.log (R + t • H).det) = fun t => (1 / 2 : ℝ) *
      Real.log (R.det * (1 + t * A.trace + t ^ 2 * ((A.trace ^ 2 - (A * A).trace) / 2) + t ^ 3 * A.det)) := by
    funext t; rw [hfac]
  rw [hfun]; convert hl using 1; field_simp [hR.ne_zero]; ring

/-- The memory kernel of a finite self-adjoint block is self-adjoint at real frequency. -/
theorem memory_selfadjoint {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (V : Matrix n m ℂ) (H : Matrix n n ℂ) (hH : Hᴴ = H) (z : ℝ) :
    (Vᴴ * ((z : ℂ) • 1 - H)⁻¹ * V)ᴴ = Vᴴ * ((z : ℂ) • 1 - H)⁻¹ * V := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv,
    conjTranspose_sub, hH, conjTranspose_smul, conjTranspose_one]
  simp only [Complex.star_def, Complex.conj_ofReal]
  exact (Matrix.mul_assoc _ _ _).symm

/-- Telegrapher dispersion: roots, decay of every mode, oscillation criterion. -/
theorem telegrapher_roots {τ c K : ℝ} (hτ : 0 < τ) (hK : 0 < K) (a : ℂ)
    (ha : a ^ 2 = (c ^ 2 * K - 1 / (4 * τ ^ 2) : ℝ)) :
    let ω := -Complex.I / (2 * τ) + a
    (τ : ℂ) * ω ^ 2 + Complex.I * ω - (c ^ 2 * τ * K : ℝ) = 0 := by
  intro ω
  simp only [ω]
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have hE : (τ : ℂ) * (-Complex.I / (2 * τ) + a) ^ 2 + Complex.I * (-Complex.I / (2 * τ) + a)
      - (c ^ 2 * τ * K : ℝ) = ((2 * τ * a) ^ 2 + 1 - 4 * c ^ 2 * τ ^ 2 * K - (Complex.I ^ 2 + 1)) / (4 * τ) := by
    push_cast; field_simp; ring
  have hb : (2 * (τ : ℂ) * a) ^ 2 = 4 * c ^ 2 * τ ^ 2 * K - 1 := by
    rw [mul_pow, ha]; push_cast; field_simp; ring
  rw [hE, Complex.I_sq, hb]; ring

theorem telegrapher_decay {τ c K : ℝ} (hτ : 0 < τ) (hc : 0 < c) (hK : 0 < K) :
    (0 ≤ c ^ 2 * K - 1 / (4 * τ ^ 2) → ∀ s : ℝ, s = 1 ∨ s = -1 →
      (-Complex.I / (2 * τ) + (s * √(c ^ 2 * K - 1 / (4 * τ ^ 2)) : ℝ)).im < 0) ∧
    (c ^ 2 * K - 1 / (4 * τ ^ 2) < 0 → ∀ s : ℝ, s = 1 ∨ s = -1 →
      (-Complex.I / (2 * τ) + Complex.I * (s * √(-(c ^ 2 * K - 1 / (4 * τ ^ 2))) : ℝ)).im < 0) := by
  have him : ∀ x : ℝ, (-Complex.I / (2 * τ) + (x : ℂ)).im = -(1 / (2 * τ)) := by
    intro x; simp [Complex.div_im]; field_simp
  have him2 : ∀ x : ℝ, (-Complex.I / (2 * τ) + Complex.I * (x : ℂ)).im = -(1 / (2 * τ)) + x := by
    intro x; simp [Complex.div_im]; field_simp
  have hpos : 0 < 1 / (2 * τ) := by positivity
  constructor
  · intro _ s _
    rw [him]; linarith
  · intro hneg s hs
    have hlt : √(-(c ^ 2 * K - 1 / (4 * τ ^ 2))) < 1 / (2 * τ) := by
      rw [Real.sqrt_lt' hpos]
      have : 0 < c ^ 2 * K := by positivity
      have e : (1 / (2 * τ)) ^ 2 = 1 / (4 * τ ^ 2) := by field_simp; ring
      rw [e]; linarith
    have hnn := Real.sqrt_nonneg (-(c ^ 2 * K - 1 / (4 * τ ^ 2)))
    rw [him2]
    rcases hs with rfl | rfl
    · linarith
    · linarith

/-- The phase speed of the oscillating branch tends to `c`. -/
theorem telegrapher_phase_speed {τ c μ : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℝ => √(c ^ 2 * (k ^ 2 + μ ^ 2) - 1 / (4 * τ ^ 2)) / k) atTop (𝓝 c) := by
  have h : ∀ᶠ k : ℝ in atTop, √(c ^ 2 * (k ^ 2 + μ ^ 2) - 1 / (4 * τ ^ 2)) / k
      = √(c ^ 2 + (c ^ 2 * μ ^ 2 - 1 / (4 * τ ^ 2)) * (k⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    conv_lhs => rw [show k = √(k ^ 2) from (Real.sqrt_sq hk.le).symm]
    rw [← Real.sqrt_div' _ (sq_nonneg k)]
    congr 1; field_simp; rw [Real.sq_sqrt (sq_nonneg k)]; ring
  rw [tendsto_congr' h]
  have : Tendsto (fun k : ℝ => c ^ 2 + (c ^ 2 * μ ^ 2 - 1 / (4 * τ ^ 2)) * (k⁻¹) ^ 2) atTop (𝓝 (c ^ 2)) := by
    have := ((tendsto_inv_atTop_zero.pow 2).const_mul (c ^ 2 * μ ^ 2 - 1 / (4 * τ ^ 2))).const_add (c ^ 2)
    simpa using this
  have h2 := this.sqrt
  rwa [Real.sqrt_sq hc.le] at h2

/-- Unruh temperature: zero-point energy equals `π` times the Unruh energy at `a = cω`. -/
theorem unruh_zero_point {ħ c ω : ℝ} (hc : c ≠ 0) :
    ħ * ω / 2 = π * (ħ * (c * ω) / (2 * π * c)) := by
  have := pi_pos.ne'; field_simp

/-- Horizon entropy per unit area. -/
theorem horizon_entropy {k c ħ G : ℝ} (hħ : ħ ≠ 0) (hG : G ≠ 0) (hc : c ≠ 0) :
    k * c ^ 3 / (4 * ħ * G) = k / (4 * (ħ * G / c ^ 3)) := by
  field_simp

/-- Schwarzschild boundary identities. -/
theorem schwarzschild_identities {G M c ħ k : ℝ} (hG : 0 < G) (hM : 0 < M) (hc : 0 < c) (hħ : 0 < ħ)
    (hk : 0 < k) :
    let Rs := 2 * G * M / c ^ 2
    let TH := fun M : ℝ => ħ * c ^ 3 / (8 * π * k * G * M)
    let SH := k * c ^ 3 * (4 * π * Rs ^ 2) / (4 * ħ * G)
    let F := M * c ^ 2 / (2 * Rs)
    F = c ^ 4 / (4 * G) ∧ c * F = c ^ 5 / (4 * G) ∧ M * c ^ 2 = 2 * TH M * SH ∧ M * c ^ 2 = 2 * F * Rs ∧
    k * TH M = ħ * (c ^ 4 / (4 * G * M)) / (2 * π * c) ∧
    HasDerivAt (fun T => ħ * c ^ 3 / (8 * π * k * G * T) * c ^ 2) (-(2 * SH)) (TH M) := by
  intro Rs TH SH F
  have hpi := pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [F, Rs]; field_simp; ring
  · simp only [F, Rs]; field_simp; ring
  · simp only [TH, SH, Rs]; field_simp; ring
  · simp only [F, Rs]; field_simp
  · simp only [TH]; field_simp; ring
  · have hT : TH M ≠ 0 := by simp only [TH]; positivity
    have := ((hasDerivAt_inv hT).const_mul (ħ * c ^ 3 / (8 * π * k * G))).mul_const (c ^ 2)
    convert this using 1
    · funext T; simp only [div_eq_mul_inv]; ring_nf
    · simp only [TH, SH, Rs]; field_simp; ring

end QEG.PaperIV
