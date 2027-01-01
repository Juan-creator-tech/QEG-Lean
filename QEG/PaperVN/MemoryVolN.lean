module

public import Mathlib
public import QEG.PaperVN.UnitWeightsN
public import QEG.PaperV.SupplementI

/-!
# Paper V, main Props. 13.12, 13.14, 13.26 with the vacuum volume weight; the trace–curvature identity

The on-site trace weight is the quadratic coefficient of the vacuum volume term, `c₂ = ρ_vac/8`
(`UnitWeightsN.trace_weight_vac`, from Paper IV Prop. 9.2), so the Hessian of the potential on the unit
record line `I₁ = 1` is `H_M = 2c₂ = ρ_vac/4`, i.e. `a = 1/4`.

* `memory_hessian_vol`: the Hessian of the vacuum potential along a unit trace line is `ρ_vac/4`.
* `memory_coefficients_vol`: with `Z_M = c⁴/(32πG)`, `K_M = Z_M/c²` and the vacuum channel
  `ρ_vac = Λc⁴/(8πG)`: `H_M/Z_M = Λ`, `ω_M² = H_M/K_M = Λc² = 3Ω_ΛH₀²`.
* `omega_value_vol`, `kstar_value_vol`, `memory_frequency_value_vol`: `ω_M/H₀ = √(3Ω_Λ) ∈ (1.4398, 1.4403)`,
  `k_*(a₀) = √(3Ω_Λ)·(100 km s⁻¹ Mpc⁻¹)/c ∈ (4.802, 4.805)·10⁻⁴ h Mpc⁻¹`.
* `rescaled_frequency_vol`, `kernel_phase_vol`: `q = (3/4)Ω_ΛH₀² + (3/4)Ω_rH₀²a⁻⁴`, and `ω_q t₀ < 0.73`,
  below `j_{1/4,1} = 2.7809` and `π`.
* `trace_curvature`: in the cell chart, `(2/3)μ_{τ,0} = λ_Λ(1 − 4δ)/b_Λ` with `a₀ = 1/4 − δ`,
  `λ_Λ = ΛL_ref²`, `b_Λ = 16πGc`; at primitive order (`16πGc = 1`) `(2/3)μ_{τ,0} = ΛL_ref²(1 − 4δ)`.
* `trace_curvature_digits`: with the cell digits of S1.30 (`δ ∈ (1.5853635, 1.5853645)·10⁻⁴³`).
* `memory_trace_chart`: per unit of the common modulus the cell-chart trace entry `μ_{τ,0}/3` is
  `2λ_Λ/4`-fold, i.e. `H_M/Z_M = Λ` is the same identity read on the memory record.
-/

@[expose] public section

open Real

namespace QEG.PaperVN.MemoryVolN

/-- **The memory Hessian**: along a line `Ḡ + th` with unit trace `tr(Ḡ⁻¹h) = 1` the Hessian of the
vacuum potential is `2c₂ = ρ_vac/4`, i.e. `a = 1/4` (`trace_weight_vac`). -/
theorem memory_hessian_vol (V₀ ρ c₄ : ℝ) (Gb h : Matrix (Fin 3) (Fin 3) ℝ) (hGb : Gb.PosDef)
    (hunit : (Gb⁻¹ * h).trace = 1) :
    deriv (deriv (fun t : ℝ => QEG.PaperIV.ScalarNine.fvac V₀ ρ c₄
      (Real.log (Gb⁻¹ * (Gb + t • h)).det))) 0 = ρ * (1 / 4) := by
  obtain ⟨c₂, hH, hc, h2, -⟩ :=
    QEG.PaperVN.UnitWeightsN.trace_weight_vac V₀ ρ c₄ Gb h hGb 1 1 one_pos one_pos
  rw [hH, hunit, hc]; ring

/-- **The memory coefficients with the volume weight**: `H_M = 2·(ρ_vac/8)`, `ρ_vac = Λc⁴/(8πG)`,
`Z_M = c⁴/(32πG)`, `K_M = Z_M/c²` give `H_M/Z_M = Λ` and `ω_M² = Λc² = 3Ω_ΛH₀²`. -/
theorem memory_coefficients_vol {Λ c G OL H0 : ℝ} (hc : 0 < c) (hG : 0 < G)
    (hΛ : Λ * c ^ 2 = 3 * OL * H0 ^ 2) :
    let Z := c ^ 4 / (32 * π * G)
    let K := Z / c ^ 2
    let ρ := Λ * c ^ 4 / (8 * π * G)
    let H := 2 * (ρ / 8)
    H / Z = Λ ∧ H / K = Λ * c ^ 2 ∧ H / K = 3 * OL * H0 ^ 2 ∧ 0 < Z ∧ 0 < K := by
  intro Z K ρ H
  have hπ : 0 < π := pi_pos
  have h1 : H / Z = Λ := by simp only [H, ρ, Z]; field_simp; ring
  have h2 : H / K = Λ * c ^ 2 := by simp only [H, ρ, K, Z]; field_simp; ring
  exact ⟨h1, h2, by rw [h2, hΛ], by positivity, by positivity⟩

/-- **The memory frequency** `ω_M/H₀ = √(3Ω_Λ) ∈ (1.4398, 1.4403)`. -/
theorem omega_value_vol {OL : ℝ} (h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) :
    1.4398 < Real.sqrt (3 * OL) ∧ Real.sqrt (3 * OL) < 1.4403 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; nlinarith
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- **The present memory wave number** `k_* = √Λ = √(3Ω_Λ)·100/c` in `h Mpc⁻¹` (`c` in km/s). -/
theorem kstar_value_vol {OL : ℝ} (h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) :
    4.802e-4 < Real.sqrt (3 * OL) * (100 / 299792.458) ∧
      Real.sqrt (3 * OL) * (100 / 299792.458) < 4.805e-4 := by
  obtain ⟨s1, s2⟩ := omega_value_vol h1 h2
  constructor <;> nlinarith

/-- **Prop. 13.12 value**: `√(3·0.691) ∈ (1.43, 1.45)`, so `ω_M ≤ 1.45H` on the whole history. -/
theorem memory_frequency_value_vol : 1.43 < Real.sqrt (3 * 0.691) ∧ Real.sqrt (3 * 0.691) < 1.45 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The rescaled frequency with the volume weight**: `ω_M² = 3Ω_ΛH₀²` gives
`q = (3/4)Ω_ΛH₀² + (3/4)Ω_rH₀²a⁻⁴`; the matter density cancels. -/
theorem rescaled_frequency_vol {H Hd ω a H0 Or Om OL : ℝ}
    (hH : H ^ 2 = H0 ^ 2 * (Or * a⁻¹ ^ 4 + Om * a⁻¹ ^ 3 + OL))
    (hHd : Hd = -H0 ^ 2 * (2 * Or * a⁻¹ ^ 4 + 3 / 2 * Om * a⁻¹ ^ 3))
    (hω : ω ^ 2 = 3 * OL * H0 ^ 2) :
    ω ^ 2 - 9 / 4 * H ^ 2 - 3 / 2 * Hd = 3 / 4 * OL * H0 ^ 2 + 3 / 4 * Or * H0 ^ 2 * a⁻¹ ^ 4 := by
  rw [hω, hH, hHd]; ring

/-- **The phase of the kernel at the present age**: `ω_q t₀ < 0.73` (with `H₀t₀ < 1`,
`MemoryKernelN.age_bound`), below `j_{1/4,1} = 2.7809` and below `π`. -/
theorem kernel_phase_vol {OL x : ℝ} (_h1 : 0.6911 ≤ OL) (h2 : OL ≤ 0.6914) (hx0 : 0 ≤ x) (hx : x < 1) :
    Real.sqrt (3 / 4 * OL) * x < 0.73 ∧ (0.73 : ℝ) < 2.7809 ∧ (0.73 : ℝ) < π := by
  have hs : Real.sqrt (3 / 4 * OL) < 0.73 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  refine ⟨?_, by norm_num, by linarith [Real.pi_gt_three]⟩
  have := Real.sqrt_nonneg (3 / 4 * OL)
  nlinarith

/-- **The trace–curvature identity** (cell chart, syzygies `ℓ = L/c²`, `E_* = cℓ`,
`ρ_vac = 1/(2πcL²)`, `ν = ρ_vac ℓ³/E_*`, Einstein vacuum relation `Λ = 8πGρ_vac/c⁴`, as in
`shear_cosmological_ratio`): with `μ_{τ,0} = 3νa₀` and `a₀ = 1/4 − δ`,
`(2/3)μ_{τ,0} = λ_Λ(1 − 4δ)/b_Λ`, `λ_Λ = ΛL²`, `b_Λ = 16πGc`; at primitive order `16πGc = 1` it is
`(2/3)μ_{τ,0} = ΛL²(1 − 4δ)`. -/
theorem trace_curvature {c L G δ : ℝ} (hc : 0 < c) (hL : 0 < L) (hG : G ≠ 0) :
    let ℓ := L / c ^ 2
    let E := c * ℓ
    let ρ := 1 / (2 * π * c * L ^ 2)
    let ν := ρ * ℓ ^ 3 / E
    let Λ := 8 * π * G * ρ / c ^ 4
    let μτ0 := 3 * ν * (1 / 4 - δ)
    2 / 3 * μτ0 = Λ * L ^ 2 * (1 - 4 * δ) / (16 * π * G * c) ∧
      (16 * π * G * c = 1 → 2 / 3 * μτ0 = Λ * L ^ 2 * (1 - 4 * δ)) := by
  intro ℓ E ρ ν Λ μτ0
  obtain ⟨h1, h2, -, -⟩ := QEG.PaperV.shear_cosmological_ratio (b := 1) hc hL hG
  have hπ := pi_pos.ne'
  have key : 2 / 3 * μτ0 = Λ * L ^ 2 * (1 - 4 * δ) / (16 * π * G * c) := by
    have hlΛ : Λ * L ^ 2 = 4 * G / c ^ 5 := h2
    simp only [μτ0]
    rw [show ν = 1 / (2 * π * c ^ 6) from h1, hlΛ]
    field_simp; ring
  refine ⟨key, fun hb => ?_⟩
  rw [key, hb, div_one]

/-- **The trace–curvature identity with the cell digits of S1.30**: if
`1/4 − μ_{τ,0}/(3ν) ∈ (1.5853635, 1.5853645)·10⁻⁴³` (`PoleRunning.cell_digits_R`), then
`(2/3)μ_{τ,0}·b_Λ/λ_Λ ∈ (1 − 6.341458·10⁻⁴³, 1 − 6.341454·10⁻⁴³)`; with CODATA 2022 `b_Λ = 1.00576445…`
(`Certified.b_lambda_value`) `(2/3)μ_{τ,0}/λ_Λ ∈ (0.994268, 0.994270)`. -/
theorem trace_curvature_digits {c L G μτ0 : ℝ} (hc : 0 < c) (hL : 0 < L) (hG : 0 < G)
    (hT1 : 1.5853635e-43 < 1 / 4 - μτ0 / (3 * ((1 / (2 * π * c * L ^ 2)) * (L / c ^ 2) ^ 3 / (c * (L / c ^ 2)))))
    (hT2 : 1 / 4 - μτ0 / (3 * ((1 / (2 * π * c * L ^ 2)) * (L / c ^ 2) ^ 3 / (c * (L / c ^ 2))))
      < 1.5853645e-43) :
    let ρ := 1 / (2 * π * c * L ^ 2)
    let Λ := 8 * π * G * ρ / c ^ 4
    let r := 2 / 3 * μτ0 * (16 * π * G * c) / (Λ * L ^ 2)
    1 - 6.341458e-43 < r ∧ r < 1 - 6.341454e-43 ∧
      (1.0057644524 < 16 * π * G * c → 16 * π * G * c < 1.0057644525 →
        0.994268 < 2 / 3 * μτ0 / (Λ * L ^ 2) ∧ 2 / 3 * μτ0 / (Λ * L ^ 2) < 0.994270) := by
  intro ρ Λ r
  set ν := (1 / (2 * π * c * L ^ 2)) * (L / c ^ 2) ^ 3 / (c * (L / c ^ 2)) with hν
  have hπ := pi_pos
  have hνpos : 0 < ν := by rw [hν]; positivity
  set δ := 1 / 4 - μτ0 / (3 * ν) with hδ
  have hμ : μτ0 = 3 * ν * (1 / 4 - δ) := by rw [hδ]; field_simp; ring
  obtain ⟨key, -⟩ := trace_curvature (δ := δ) hc hL hG.ne'
  have hΛL : 0 < Λ * L ^ 2 := by simp only [Λ, ρ]; positivity
  have hb : 0 < 16 * π * G * c := by positivity
  have k2 : 2 / 3 * μτ0 = Λ * L ^ 2 * (1 - 4 * δ) / (16 * π * G * c) := by
    rw [hμ, hν]; exact key
  have hr : r = 1 - 4 * δ := by
    have hΛ0 : Λ ≠ 0 := by simp only [Λ, ρ]; positivity
    simp only [r]; rw [k2]; field_simp
  refine ⟨by rw [hr]; linarith, by rw [hr]; linarith, fun hb1 hb2 => ?_⟩
  have hq : 2 / 3 * μτ0 / (Λ * L ^ 2) = r / (16 * π * G * c) := by
    simp only [r]; field_simp
  rw [hq, hr]
  constructor
  · rw [lt_div_iff₀ hb]; nlinarith
  · rw [div_lt_iff₀ hb]; nlinarith

/-- **The same identity on the memory record**: per unit of the common modulus `κ = ζ/2`, the trace entry
`μ_{τ,0}/3` of the cell chart (in units of `ζ⁽⁰⁾`) becomes `2μ_{τ,0}/3`; at primitive order and `δ = 0` it is
`λ_Λ = ΛL²`, the cell-chart form of `H_M/Z_M = Λ` (`memory_coefficients_vol`). -/
theorem memory_trace_chart {c L G : ℝ} (hc : 0 < c) (hL : 0 < L) (hG : G ≠ 0) (hb : 16 * π * G * c = 1) :
    let ρ := 1 / (2 * π * c * L ^ 2)
    let ν := ρ * (L / c ^ 2) ^ 3 / (c * (L / c ^ 2))
    let Λ := 8 * π * G * ρ / c ^ 4
    2 * (3 * ν * (1 / 4) / 3) = Λ * L ^ 2 := by
  intro ρ ν Λ
  have h := (trace_curvature (δ := 0) hc hL hG).2 hb
  linarith

end QEG.PaperVN.MemoryVolN
