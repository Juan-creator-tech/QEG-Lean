module

public import Mathlib
public import QEG.PaperV.Partials3

/-!
# Paper V, main Prop. 13.26: the evaluated memory pole and the bound on the activation

* `memory_coefficients`: with `Z_M = c⁴/(32πG)` (half the Einstein coefficient `ζ = c³/(16πG)` in
  physical time), `K_M = Z_M/c²`, `H_M = ρ_vac` (unit trace weight) and the vacuum channel
  `ρ_vac = Λc⁴/(8πG)`: `H_M/Z_M = 4Λ`, `H_M/K_M = 4Λc²`, and with `Λc² = 3Ω_ΛH₀²`,
  `ω_M² = H_M/K_M = 12Ω_ΛH₀²`.
* `dewitt_trace`: the DeWitt comparison `h·h − ½(tr h)²` on the carrier trace `E = (I₁/3)𝟙₃` is `−I₁²/6`;
  with it the pole would be `−24Λ` (`Activation.memory_pole`), a growing mode excluded by passivity.
* `omega_value`, `kstar_value`: at `Ω_Λ ∈ [0.6911, 0.6914]` (Prop. 13.4), `√(12Ω_Λ) ∈ (2.879, 2.881)` and
  `k_* = 2√Λ = 2√(3Ω_Λ)·(100 km s⁻¹ Mpc⁻¹)/c ∈ (9.605, 9.609)·10⁻⁴ h Mpc⁻¹`.
* `activation_le_amplitude`: for a spectral measure supported in `[1, ∞)` (the static stiffness in units
  of `H_M` is at least one) the passive readout obeys `F(λ) ≤ λ`.

*Superseded values (old unit trace weight `a = 1`)*: with the vacuum volume weight `c₂ = ρ_vac/8` (`a = 1/4`)
the evaluated statements are in `PaperVN/MemoryVolN`.
-/

@[expose] public section

open Real MeasureTheory

namespace QEG.PaperVN.MemoryPoleN

/-- **The memory coefficients and the pole.** -/
theorem memory_coefficients {Λ c G OL H0 : ℝ} (hc : 0 < c) (hG : 0 < G)
    (hΛ : Λ * c ^ 2 = 3 * OL * H0 ^ 2) :
    let Z := c ^ 4 / (32 * π * G)
    let K := Z / c ^ 2
    let H := Λ * c ^ 4 / (8 * π * G)
    H / Z = 4 * Λ ∧ H / K = 4 * Λ * c ^ 2 ∧ H / K = 12 * OL * H0 ^ 2 ∧ 0 < Z ∧ 0 < K := by
  intro Z K H
  have hπ : 0 < π := pi_pos
  have h1 : H / Z = 4 * Λ := by simp only [H, Z]; field_simp; ring
  have h2 : H / K = 4 * Λ * c ^ 2 := by simp only [H, K, Z]; field_simp; ring
  refine ⟨h1, h2, by rw [h2]; linear_combination 4 * hΛ, by positivity, by positivity⟩

/-- **The DeWitt comparison on the carrier trace** is `−I₁²/6`. -/
theorem dewitt_trace (t : ℝ) :
    let E : Matrix (Fin 3) (Fin 3) ℝ := (t / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    Matrix.trace (E * E) - (Matrix.trace E) ^ 2 / 2 = -(t ^ 2 / 6) := by
  intro E
  simp only [E, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast; ring

/-- **The memory frequency** `√(12Ω_Λ) ∈ (2.879, 2.881)`. -/
theorem omega_value {OL : ℝ} (h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) :
    2.879 < Real.sqrt (12 * OL) ∧ Real.sqrt (12 * OL) < 2.881 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- **The present memory wave number** `k_* = 2√(3Ω_Λ)·100/c` in `h Mpc⁻¹` (with `c` in km/s). -/
theorem kstar_value {OL : ℝ} (h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) :
    9.605e-4 < 2 * Real.sqrt (3 * OL) * (100 / 299792.458) ∧
      2 * Real.sqrt (3 * OL) * (100 / 299792.458) < 9.609e-4 := by
  have s1 : 1.43989 < Real.sqrt (3 * OL) := by rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have s2 : Real.sqrt (3 * OL) < 1.44021 := by rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  constructor <;> nlinarith

/-- **The activation is bounded by the retarded amplitude**: for a finite spectral measure supported in
`[1, ∞)`, `∫ λ/(λ+s) dμ ≤ λ μ(ℝ)`, i.e. `F(λ) ≤ λ`. -/
theorem activation_le_amplitude {μ : Measure ℝ} [IsFiniteMeasure μ] (hge : ∀ᵐ s ∂μ, 1 ≤ s)
    {L : ℝ} (hL : 0 < L) :
    QEG.PaperV.Partials.passiveInt μ L ≤ L * (μ Set.univ).toReal := by
  have hpos : ∀ᵐ s ∂μ, 0 < s := by filter_upwards [hge] with s hs using by linarith
  have hbd : ∀ᵐ s ∂μ, ‖s⁻¹‖ ≤ 1 := by
    filter_upwards [hge] with s hs
    rw [norm_inv, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_le_one_of_one_le₀ hs
  have hmeas : AEStronglyMeasurable (fun s : ℝ => s⁻¹) μ := measurable_inv.aestronglyMeasurable
  have hinv : Integrable (fun s : ℝ => s⁻¹) μ := Integrable.of_bound hmeas 1 hbd
  have h1 := QEG.PaperV.Partials.passive_le_linear hpos hinv hL
  have h2 : ∫ s, s⁻¹ ∂μ ≤ (μ Set.univ).toReal := by
    have : ∫ s, s⁻¹ ∂μ ≤ ∫ _s, (1 : ℝ) ∂μ :=
      integral_mono_ae hinv (integrable_const 1) (by
        filter_upwards [hge] with s hs using inv_le_one_of_one_le₀ hs)
    simpa [integral_const, smul_eq_mul, Measure.real] using this
  calc QEG.PaperV.Partials.passiveInt μ L ≤ L * ∫ s, s⁻¹ ∂μ := h1
    _ ≤ L * (μ Set.univ).toReal := mul_le_mul_of_nonneg_left h2 hL.le

end QEG.PaperVN.MemoryPoleN
