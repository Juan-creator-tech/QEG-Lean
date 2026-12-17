module

public import Mathlib

/-!
# Paper V, Sections 6–11: vacuum, thermal and low-energy phenomenology

* Prop. 6.1 (zero-point pressure): `zero_point_pressure`.
* Thm. 7.1 (ideal parallel plates): `zeta_neg_three`, `gamma_ratio`, `casimirEnergy`,
  `casimir_energy`, `casimir_pressure`.
* Cor. 7.2 (bulk-pressure residue): `casimir_bulk_ratio`.
* Thm. 8.1 (Planck spectrum, Stefan–Boltzmann, Wien): `moment_three`, `bose_series`,
  `bose_integral` (`∫₀^∞ x³/(eˣ-1) dx = π⁴/15`), `planck`, `stefan_boltzmann`,
  `wien_condition`.
* Prop. 9.1 (photoelectric threshold): `photoelectric`.
* Prop. 10.1 (Hall drift and Aharonov–Bohm phase): `hall_field`, `ab_phase`.
* Thm. 10.2 (iii) (Compton shift): `compton`.
* Prop. 11.1 (emission–dispersion identity): `emission_dispersion`.
-/

@[expose] public section

open Real MeasureTheory Set

namespace QEG.PaperV

/-! ## Prop. 6.1: fixed-action spherical zero-point pressure -/

/-- **Zero-point pressure.** With `E₀(R) = ħc/(2R)` and `V(R) = 4πR³/3`,
`-dE₀/dV = ħc/(8πR⁴)`. -/
theorem zero_point_pressure (hc R : ℝ) (hR : 0 < R) :
    HasDerivAt (fun r : ℝ => hc / (2 * r)) (-(hc / (8 * π * R ^ 4)) * (4 * π * R ^ 2)) R ∧
    HasDerivAt (fun r : ℝ => 4 * π * r ^ 3 / 3) (4 * π * R ^ 2) R := by
  have hR0 : R ≠ 0 := hR.ne'
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id R).const_mul 2).inv (by simpa using hR0)
    have h2 := h.const_mul hc
    convert h2 using 1
    · funext r; simp [div_eq_mul_inv]
    · simp only [id]; field_simp; ring
  · have := ((hasDerivAt_pow 3 R).const_mul (4 * π)).div_const 3
    convert this using 1; ring

/-! ## Thm. 7.1: ideal parallel plates -/

/-- `ζ(-3) = 1/120`. -/
theorem zeta_neg_three : riemannZeta (-3) = 1 / 120 := by
  have h := riemannZeta_neg_nat_eq_bernoulli' 3
  push_cast at h
  rw [h, bernoulli'_four]
  norm_num

/-- `Γ(-3/2)/Γ(-1/2) = -2/3`. -/
theorem gamma_ratio : Real.Gamma (-3 / 2) / Real.Gamma (-1 / 2) = -2 / 3 := by
  have h := Real.Gamma_add_one (s := -3 / 2) (by norm_num)
  rw [show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num] at h
  have hne : Real.Gamma (-3 / 2) ≠ 0 := by
    apply Real.Gamma_ne_zero
    intro m hm
    have : (2 : ℝ) * m = 3 := by linarith
    have h3 : (2 * m : ℤ) = 3 := by exact_mod_cast this
    omega
  have hne' : Real.Gamma (-(3 / 2)) ≠ 0 := by simpa [neg_div] using hne
  rw [h]
  field_simp

/-- The analytically regularized plate energy per area: the transverse integral at `s = 0`
times the zeta-regularized sum of `(nπ/d)³`. -/
noncomputable def casimirEnergy (hc d : ℝ) : ℝ :=
  hc * (Real.Gamma (-3 / 2) / (4 * π * Real.Gamma (-1 / 2))) * (π / d) ^ 3 *
    (riemannZeta (-3)).re

/-- **The Casimir energy per area**, `-π² ħc/(720 d³)`. -/
theorem casimir_energy (hc d : ℝ) (hd : d ≠ 0) :
    casimirEnergy hc d = -(π ^ 2 / 720) * hc / d ^ 3 := by
  have hg : Real.Gamma (-3 / 2) / (4 * π * Real.Gamma (-1 / 2)) = (-2 / 3) / (4 * π) := by
    rw [← gamma_ratio]; field_simp
  rw [casimirEnergy, hg, zeta_neg_three]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  simp only [div_pow]
  norm_num
  field_simp
  ring

/-- **The Casimir pressure** `-∂_d(E/A) = -π² ħc/(240 d⁴)`. -/
theorem casimir_pressure (hc d : ℝ) (hd : 0 < d) :
    HasDerivAt (fun x => -(π ^ 2 / 720) * hc / x ^ 3) (π ^ 2 / 240 * hc / d ^ 4) d := by
  have h := ((hasDerivAt_pow 3 d).inv (by positivity)).const_mul (-(π ^ 2 / 720) * hc)
  convert h using 1
  · funext x; simp [div_eq_mul_inv]
  · field_simp; ring

/-- **Cor. 7.2.** The ratio of the plate and spherical-cell coefficients is `π³/30`. -/
theorem casimir_bulk_ratio : (π ^ 2 / 240) / (1 / (8 * π)) = π ^ 3 / 30 := by
  field_simp; ring

/-! ## Prop. 9.1: photoelectric threshold -/

/-- **Emission threshold.** Energy conservation `hν = W + K` with `K ≥ 0` gives
`K_max = hν - W` and emission exactly from `ν ≥ W/h`. -/
theorem photoelectric (h ν W : ℝ) (hh : 0 < h) :
    (h * ν - W ≥ 0 ↔ ν ≥ W / h) := by
  rw [ge_iff_le, ge_iff_le, div_le_iff₀ hh]; constructor <;> intro <;> linarith

/-! ## Prop. 10.1: Hall drift and the Aharonov–Bohm phase -/

/-- **Hall field.** Transverse equilibrium `E_y = v_x B_z` with `j_x = n q v_x` gives
`E_y = j_x B_z/(n q)`. -/
theorem hall_field (n q vx Bz : ℝ) (hn : n ≠ 0) (hq : q ≠ 0) :
    vx * Bz = (n * q * vx) * Bz / (n * q) := by
  field_simp

/-- **Aharonov–Bohm phase.** The holonomy `exp(i q ∮A/ħ)` around a path enclosing flux `Φ`
(Stokes: `∮A = Φ`) is the phase `qΦ/ħ`. -/
theorem ab_phase (q Φ ħ : ℝ) : Complex.exp (Complex.I * ((q * Φ / ħ : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((q / ħ : ℝ) : ℂ) * (Φ : ℂ)) := by
  congr 1; push_cast; ring

/-! ## Thm. 10.2 (iii): the Compton shift -/

/-- **Compton shift.** Energy and momentum conservation for a photon of energy `E` scattered by
`θ` off a defect of rest energy `mc²` gives `E E'(1 - cos θ) = mc² (E - E')`, hence
`λ' - λ = (h/mc)(1 - cos θ)` with `λ = hc/E`. -/
theorem compton (h c m E E' θ : ℝ) (hE : E ≠ 0) (hE' : E' ≠ 0) (hm : m ≠ 0) (hc : c ≠ 0)
    (hcons : (E + m * c ^ 2 - E') ^ 2 =
      (E ^ 2 + E' ^ 2 - 2 * E * E' * Real.cos θ) + (m * c ^ 2) ^ 2) :
    h * c / E' - h * c / E = h / (m * c) * (1 - Real.cos θ) := by
  have key : E * E' * (1 - Real.cos θ) = m * c ^ 2 * (E - E') := by nlinarith [hcons]
  have h1 : 1 - Real.cos θ = m * c ^ 2 * (E - E') / (E * E') := by
    field_simp; linarith [key]
  rw [h1]
  field_simp

/-! ## Prop. 11.1: the typed emission–dispersion identity -/

/-- **Emission–dispersion identity.** With `σ = π² k_B⁴/(60 ħ³ c²)`, `C₆ = ħ c L⁵/(2π)`,
`k_B = (μ/c²) F_T` and `ħ = L²/c⁴`: `σ C₆ = (π/120) μ⁴ L F_T⁴ / c`. -/
theorem emission_dispersion (μ c L FT : ℝ) (hc : c ≠ 0) (hL : L ≠ 0) :
    let kB := μ / c ^ 2 * FT
    let ħ := L ^ 2 / c ^ 4
    (π ^ 2 * kB ^ 4 / (60 * ħ ^ 3 * c ^ 2)) * (ħ * c * L ^ 5 / (2 * π)) =
      π / 120 * μ ^ 4 * L / c * FT ^ 4 := by
  intro kB ħ
  simp only [kB, ħ]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- `∫₀^∞ x³ e^{-a x} dx = 6/a⁴`. -/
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
  rw [zpow_neg, zpow_ofNat]
  field_simp

theorem moment_three_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x ^ 3 * exp (-(a * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1) (b := a) (by norm_num)
    one_pos ha
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [rpow_one, neg_mul]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]

/-- The Bose series: `x³/(eˣ - 1) = ∑ₙ x³ e^{-(n+1)x}` for `x > 0`. -/
theorem bose_series (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, x ^ 3 * exp (-(((n : ℝ) + 1) * x)) = x ^ 3 / (exp x - 1) := by
  have hr : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr0 : 0 ≤ exp (-x) := (exp_pos _).le
  have hterm : ∀ n : ℕ, x ^ 3 * exp (-(((n : ℝ) + 1) * x)) = x ^ 3 * exp (-x) * exp (-x) ^ n := by
    intro n
    rw [← exp_natCast_mul, mul_assoc, ← exp_add]
    congr 2; ring
  simp only [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
  have hex : exp x - 1 ≠ 0 := by have := add_one_lt_exp hx.ne'; linarith
  have h1 : 1 - exp (-x) ≠ 0 := by linarith
  rw [exp_neg]
  field_simp

/-- **The Bose integral** `∫₀^∞ x³/(eˣ - 1) dx = π⁴/15`. -/
theorem bose_integral : ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) = π ^ 4 / 15 := by
  let F : ℕ → ℝ → ℝ := fun n x => x ^ 3 * exp (-(((n : ℝ) + 1) * x))
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n =>
    moment_three_integrable _ (hpos n)
  have hval : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = 6 / ((n : ℝ) + 1) ^ 4 := fun n =>
    moment_three _ (hpos n)
  have hnorm : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = 6 / ((n : ℝ) + 1) ^ 4 := by
    intro n
    rw [← hval n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have : 0 ≤ F n x := by
      simp only [F]; exact mul_nonneg (pow_nonneg (le_of_lt hx) 3) (exp_pos _).le
    exact Real.norm_of_nonneg this
  have hz : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
    simpa using this
  have hsum6 : HasSum (fun n : ℕ => 6 / ((n : ℝ) + 1) ^ 4) (6 * (π ^ 4 / 90)) := by
    have := hz.mul_left 6
    convert this using 1
    funext n; ring
  have hS : Summable fun n => ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    simp only [hnorm]; exact hsum6.summable
  have hmain := hasSum_integral_of_summable_integral_norm hint hS
  simp only [hval] at hmain
  have heq : ∫ x in Ioi (0 : ℝ), (∑' n, F n x) = ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => bose_series x hx
  rw [← heq, hmain.unique hsum6]
  ring


/-- The Planck spectral density `u_ω = ħ ω³/(π² c³) · 1/(e^{ħω/(k_B T)} - 1)`. -/
noncomputable def planck (ħ c kB T ω : ℝ) : ℝ :=
  ħ * ω ^ 3 / (π ^ 2 * c ^ 3) / (exp (ħ * ω / (kB * T)) - 1)

/-- **Stefan–Boltzmann (Thm. 8.1).** The integrated energy density is
`π² k_B⁴ T⁴/(15 ħ³ c³)`, and the isotropic flux `c u/4` is `σ T⁴` with
`σ = π² k_B⁴/(60 ħ³ c²)`. -/
theorem stefan_boltzmann (ħ c kB T : ℝ) (hħ : 0 < ħ) (hc : 0 < c) (hk : 0 < kB) (hT : 0 < T) :
    ∫ ω in Ioi (0 : ℝ), planck ħ c kB T ω = π ^ 2 * kB ^ 4 / (15 * ħ ^ 3 * c ^ 3) * T ^ 4 ∧
      c / 4 * (π ^ 2 * kB ^ 4 / (15 * ħ ^ 3 * c ^ 3) * T ^ 4) =
        π ^ 2 * kB ^ 4 / (60 * ħ ^ 3 * c ^ 2) * T ^ 4 := by
  refine ⟨?_, by field_simp; ring⟩
  set b : ℝ := kB * T / ħ with hb
  have hb0 : 0 < b := by positivity
  have hsub := integral_comp_mul_left_Ioi (planck ħ c kB T) 0 hb0
  rw [mul_zero] at hsub
  have hint : ∫ ω in Ioi (0 : ℝ), planck ħ c kB T ω =
      b * ∫ x in Ioi (0 : ℝ), planck ħ c kB T (b * x) := by
    rw [hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hb0.ne', one_mul]
  have hcongr : ∫ x in Ioi (0 : ℝ), planck ħ c kB T (b * x) =
      ∫ x in Ioi (0 : ℝ), ħ * b ^ 3 / (π ^ 2 * c ^ 3) * (x ^ 3 / (exp x - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [planck]
    have hx' : ħ * (b * x) / (kB * T) = x := by rw [hb]; field_simp
    rw [hx']
    ring
  rw [hint, hcongr, integral_const_mul, bose_integral, hb]
  field_simp


/-- **Wien condition.** The wavelength density is proportional to `x⁵/(eˣ - 1)` with
`x = h c/(λ k_B T)`; its stationary points with `x > 0` are exactly the roots of
`5(1 - e^{-x}) = x`. -/
theorem wien_condition (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y => y ^ 5 / (exp y - 1))
      ((5 * x ^ 4 * (exp x - 1) - x ^ 5 * exp x) / (exp x - 1) ^ 2) x ∧
    ((5 * x ^ 4 * (exp x - 1) - x ^ 5 * exp x) / (exp x - 1) ^ 2 = 0 ↔
      5 * (1 - exp (-x)) = x) := by
  have hex : exp x - 1 ≠ 0 := by have := add_one_lt_exp hx.ne'; linarith
  refine ⟨?_, ?_⟩
  · have h := (hasDerivAt_pow 5 x).div ((hasDerivAt_exp x).sub_const 1) hex
    convert h using 1
  · rw [div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hex)]
    have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx.ne'
    have hexp : exp x ≠ 0 := (exp_pos x).ne'
    rw [exp_neg]
    constructor
    · intro h
      have : x ^ 4 * (5 * (exp x - 1) - x * exp x) = 0 := by linear_combination h
      have h2 := (mul_eq_zero.mp this).resolve_left hx4
      field_simp
      linarith
    · intro h
      field_simp at h
      linear_combination x ^ 4 * h

end QEG.PaperV
