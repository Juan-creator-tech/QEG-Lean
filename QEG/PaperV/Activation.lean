module

public import Mathlib

/-!
# Paper V: activation, growth coupling, memory pole and the expansion rate

* `muCoh`, `readout_window`, `negative_excluded`, `unnormalized_excluded` (Prop.
  `prop:v63activationreadout`): the normalized positive readout `0 < X < 1` keeps `5/6 < μ_coh < 1`;
  the raw retarded kernel and an unnormalized response are excluded;
* `growth_coupling` (Prop. `prop:v54growth`(i)): the growth source lies in `[(5/4)Ω_m, (3/2)Ω_m]`;
* `expansion_rate`, `matter_term` (Prop. `prop:v96storageflux`): `h ∈ (0.6744, 0.6746)`,
  `Ω_Λ ∈ (0.691, 0.692)`; `chi_squares` (Prop. `prop:v106predicted`);
* `memory_pole`, `memory_frequency`, `memory_frequency_value` (Prop. `prop:v54activationvalue`(i)):
  `k_*²/a² = 4Λ`, the carrier-trace reading `-24Λ` excluded, `ω_M = √(12Ω_Λ)H₀ ∈ (2.87, 2.89)H₀`.
-/

@[expose] public section
namespace QEG.PaperV.Activation

/-- The coherent coefficient of the exterior determination, `μ_coh = 1 - X/6`. -/
noncomputable def muCoh (X : ℝ) : ℝ := 1 - X / 6

/-- **Activation as passive readout** (Prop. `prop:v63activationreadout`): a normalized positive
response `0 < X < 1` keeps `5/6 < μ_coh < 1`; a sign-changing raw kernel (`X < 0`) gives
`μ_coh > 1`, above the formation value, and an unnormalized response (`X > 1`) gives
`μ_coh < 5/6`, below the exterior share `5/6`; both are excluded. -/
theorem readout_window {X : ℝ} : (0 < X ∧ X < 1) ↔ (5 / 6 < muCoh X ∧ muCoh X < 1) := by
  unfold muCoh; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem negative_excluded {X : ℝ} (h : X < 0) : 1 < muCoh X := by unfold muCoh; linarith

theorem unnormalized_excluded {X : ℝ} (h : 1 < X) : muCoh X < 5 / 6 := by unfold muCoh; linarith

/-- **Activated growth, (i) never enhanced** (Prop. `prop:v54growth`): for `0 ≤ ξ ≤ 1` the source
coefficient `(3/2)Ω_m(1 - ξ/6)` of the growth equation lies between `(5/4)Ω_m` and `(3/2)Ω_m`. -/
theorem growth_coupling {Ω ξ : ℝ} (hΩ : 0 ≤ Ω) (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    5 / 4 * Ω ≤ 3 / 2 * Ω * (1 - ξ / 6) ∧ 3 / 2 * Ω * (1 - ξ / 6) ≤ 3 / 2 * Ω := by
  constructor <;> nlinarith

/-! ### Expansion rate (Props. `prop:v96storageflux`, `prop:v106predicted`) -/

/-- The lapse constraint at `H₀ = 100h`: `h² = ρ_vac/ρ₁₀₀ + ω_m = 0.314476 + 0.140463`, so
`h ∈ (0.6744, 0.6745)` and `Ω_Λ = 0.314476/h² ∈ (0.691, 0.692)`. -/
theorem expansion_rate {h : ℝ} (hpos : 0 < h) (hh : h ^ 2 = 0.314476 + 0.140463) :
    0.6744 < h ∧ h < 0.6746 ∧ 0.691 < 0.314476 / h ^ 2 ∧ 0.314476 / h ^ 2 < 0.692 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · rw [hh, lt_div_iff₀ (by norm_num)]; norm_num
  · rw [hh, div_lt_iff₀ (by norm_num)]; norm_num

/-- The matter term `ω_b(1 + Ω_c/Ω_b) + ω_ν = 0.02218·6.304 + 0.00064`. -/
theorem matter_term : (0.02218 : ℝ) * (1 + 5.304) + 0.00064 = 0.14046272 := by norm_num

/-- The three comparisons `(H_QEG - H_X)²/(σ_QEG² + σ_X²)`. -/
theorem chi_squares :
    (67.45 - 67.36 : ℝ) ^ 2 / (0.26 ^ 2 + 0.54 ^ 2) < 0.03 ∧
      (2.77 : ℝ) < (68.51 - 67.45) ^ 2 / (0.26 ^ 2 + 0.58 ^ 2) ∧
      (68.51 - 67.45 : ℝ) ^ 2 / (0.26 ^ 2 + 0.58 ^ 2) < 2.79 ∧
      (2.61 : ℝ) < (69.96 - 67.45) ^ 2 / (0.26 ^ 2 + 1.53 ^ 2) ∧
      (69.96 - 67.45 : ℝ) ^ 2 / (0.26 ^ 2 + 1.53 ^ 2) < 2.62 := by
  norm_num

/-! ### Evaluated memory pole (Prop. `prop:v54activationvalue`(i)) -/

/-- With `H_M = ρ_vac = Λc⁴/(8πG)` per unit record and `Z_M = c⁴/(32πG)`, the pole is
`k_*²/a² = H_M/Z_M = 4Λ`; reading the memory as the carrier trace multiplies the comparison by
`-1/6` and gives `-24Λ`, a growing mode excluded by passivity. -/
theorem memory_pole {Λ c G : ℝ} (hc : c ≠ 0) (hG : G ≠ 0) :
    (Λ * c ^ 4 / (8 * Real.pi * G)) / (c ^ 4 / (32 * Real.pi * G)) = 4 * Λ ∧
      (Λ * c ^ 4 / (8 * Real.pi * G)) / (-(1 / 6) * (c ^ 4 / (32 * Real.pi * G))) = -(24 * Λ) := by
  have := Real.pi_pos.ne'
  constructor <;> field_simp <;> ring

/-- The memory frequency `ω_M = 2√Λ c`, with `Λ = 3Ω_ΛH₀²/c²`, is `√(12Ω_Λ)H₀`, and at
`Ω_Λ = 0.691` it lies in `(2.87, 2.89)·H₀`. -/
theorem memory_frequency {Ω H c : ℝ} (hΩ : 0 ≤ Ω) (hH : 0 ≤ H) (hc : 0 < c) :
    2 * Real.sqrt (3 * Ω * H ^ 2 / c ^ 2) * c = Real.sqrt (12 * Ω) * H := by
  have e : 3 * Ω * H ^ 2 / c ^ 2 = (Real.sqrt (3 * Ω) * H / c) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [e, Real.sqrt_sq (by positivity)]
  have : Real.sqrt (12 * Ω) = 2 * Real.sqrt (3 * Ω) := by
    rw [show 12 * Ω = 2 ^ 2 * (3 * Ω) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [this]; field_simp

theorem memory_frequency_value : 2.87 < Real.sqrt (12 * 0.691) ∧ Real.sqrt (12 * 0.691) < 2.89 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

end QEG.PaperV.Activation
