module

public import Mathlib
public import QEG.N.Principle.Constants
public import QEG.PaperIV.WienN

/-!
# Paper V: the vacuum action cell, the scalar port, and the fixed-topology potential

Mathlib-only statements behind main Props. 14.2 and 15.18 and Supp. Props. S1.39, S2.2 and
Thm. S1.16.

* `cell_chain`: from `L_cell = c²ℓ_ap` (Paper III Lemma 10.41), `ħ = ℓ_ap²` (Paper III Cor. 4.11),
  `ℓ_UV = ℓ_ap` (main Def. 3.8), `E_* = ħ c/ℓ_UV` (Supp. Def. S1.14) and `E_* = 2πρ_vac L³`
  (main Prop. 14.2): `E_* = cℓ_UV = L/c`, `ħ = L²/c⁴`, `ρ_vac = 1/(2πcL²)`,
  `E_*²ρ_vac = 1/(2πc³)` and `ν = ρ_vac ℓ_UV³/E_* = 1/(2πc⁶)`.
* `nu_cell_SI`: at the SI value of `c` the cell ratio `ν` is `nuQEG`.
* `port_adjoint`, `port_gram`, `port_returned`: the readout `𝒟u = c₁∫u dϑ` on a depth interval of
  length `S` with storage `‖u‖² = c₂∫u² dϑ` has adjoint `𝒟*s = (c₁/c₂)s` and `𝒟𝒟* = c₁²S/c₂`;
  with `c₂S = 1`, `c₁ = 1 − 7α²` this is `S_ret²`.
* `lambda_loc_SI`: `λ_vac/S_ret²` with `λ_vac = ħ_bulk ρ_vac/2` is `lambdaQEG`.
* `log_one_add_sqrt5_fine`, `si_hbar_loc`: the packing depth to thirteen decimals and `ħ_loc`.
* `vsp_lower`, `vsp_coercive`, `vsp_even`, `plaquette_exact`: the on-site potential is bounded
  below by `−b₋²/(4λκ²)`, grows quartically, is even, and the oriented curl of a gradient vanishes.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperV.CellChainN

/-- **The vacuum action cell.** -/
theorem cell_chain {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    let ℓ := L / c ^ 2
    let ħ := ℓ ^ 2
    let E := ħ * (c / ℓ)
    let ρ := E / (2 * π * L ^ 3)
    E = c * ℓ ∧ E = L / c ∧ ħ = L ^ 2 / c ^ 4 ∧ ρ = 1 / (2 * π * c * L ^ 2) ∧
      E ^ 2 * ρ = 1 / (2 * π * c ^ 3) ∧ ρ * ℓ ^ 3 / E = 1 / (2 * π * c ^ 6) := by
  intro ℓ ħ E ρ
  have hπ : 0 < π := pi_pos
  have hL' : L ≠ 0 := hL.ne'
  have hc' : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ℓ, ħ, E, ρ] <;> field_simp

/-- **The cell ratio at the SI value of `c`** is `nuQEG = 1/(2πc⁶)`. -/
theorem nu_cell_SI {L : ℝ} (hL : 0 < L) :
    let c : ℝ := 299792458
    let ℓ := L / c ^ 2
    let E := ℓ ^ 2 * (c / ℓ)
    let ρ := E / (2 * π * L ^ 3)
    ρ * ℓ ^ 3 / E = QEG.N.Principle.nuQEG := by
  intro c ℓ E ρ
  have h := (cell_chain hL (by norm_num : (0 : ℝ) < 299792458)).2.2.2.2.2
  rw [h]
  unfold QEG.N.Principle.nuQEG QEG.N.Gravity.CarrierInputs.nu
  push_cast; ring

/-- **The adjoint of the readout.** `⟨𝒟u, s⟩ = ⟨u, (c₁/c₂)s⟩_H` for the readout
`𝒟u = c₁∫₀^S u` and the storage form `⟨u, v⟩_H = c₂∫₀^S uv`. -/
theorem port_adjoint (c₁ c₂ S s : ℝ) (hc₂ : c₂ ≠ 0) (u : ℝ → ℝ) :
    (c₁ * ∫ θ in (0 : ℝ)..S, u θ) * s = c₂ * ∫ θ in (0 : ℝ)..S, u θ * (c₁ / c₂ * s) := by
  rw [intervalIntegral.integral_mul_const]
  field_simp

/-- **The Gram number of the port.** `𝒟𝒟*s = (c₁²S/c₂)s`. -/
theorem port_gram (c₁ c₂ S s : ℝ) :
    c₁ * ∫ _θ in (0 : ℝ)..S, (c₁ / c₂ * s) = c₁ ^ 2 * S / c₂ * s := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **The returned normalization.** With `c₂S = 1` and `c₁ = 1 − 7α²`, `𝒟𝒟* = S_ret²`,
`S_ret = S(1 − 7α²)`. -/
theorem port_returned (S α : ℝ) (hS : S ≠ 0) :
    (1 - 7 * α ^ 2) ^ 2 * S / (1 / S) = (S * (1 - 7 * α ^ 2)) ^ 2 := by
  field_simp

/-- **The localized quartic coupling.** At `L = 1` and the SI `c`,
`λ_vac/S_ret² = (ħ_bulk ρ_vac/2)/S_ret²` is `lambdaQEG`. -/
theorem lambda_loc_SI :
    let c : ℝ := 299792458
    let ħ := 1 / c ^ 4
    let ρ := 1 / (2 * π * c)
    (ħ * ρ / 2) / (Real.log (1 + √5) * (1 - 7 * QEG.N.Principle.alphaQEG ^ 2)) ^ 2 =
      QEG.N.Principle.lambdaQEG := by
  intro c ħ ρ
  have hπ : 0 < π := pi_pos
  unfold QEG.N.Principle.lambdaQEG
  simp only [ħ, ρ, c]
  field_simp
  ring

/-- **The packing depth to thirteen decimals.** -/
theorem log_one_add_sqrt5_fine :
    1.1743590056195 < Real.log (1 + √5) ∧ Real.log (1 + √5) < 1.1743590056196 := by
  have hs1 : (2.2360679774997 : ℝ) < √5 := by
    rw [show (2.2360679774997 : ℝ) = √(2.2360679774997 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2 : √5 < (2.2360679774998 : ℝ) := by
    rw [show (2.2360679774998 : ℝ) = √(2.2360679774998 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hpos : 0 < 1 + √5 := by positivity
  constructor
  · rw [Real.lt_log_iff_exp_lt hpos]
    have e : exp 1.1743590056195 = exp 0.58717950280975 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hy : |(0.58717950280975 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (QEG.PaperIV.WienN.exp_enclosure hy 20 (by norm_num)).2
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.58717950280975)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e]
    have h2 := pow_le_pow_left₀ (exp_pos _).le h 2
    norm_num at h2 ⊢
    linarith
  · rw [Real.log_lt_iff_lt_exp hpos]
    have e : exp 1.1743590056196 = exp 0.5871795028098 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hy : |(0.5871795028098 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
    have h := (QEG.PaperIV.WienN.exp_enclosure hy 20 (by norm_num)).1
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.5871795028098)] at h
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h
    norm_num at h
    rw [e]
    have h2 := pow_le_pow_left₀ (by norm_num) h 2
    norm_num at h2 ⊢
    linarith

/-- **The localized action coordinate** `ħ_loc = ħ_bulk/S_pack` at `L = 1`, SI `c`, to the twelve
printed digits: `1.054183721765·10⁻³⁴ < ħ_loc < 1.054183721775·10⁻³⁴`. -/
theorem si_hbar_loc :
    1.054183721765e-34 < 1 / (299792458 : ℝ) ^ 4 / Real.log (1 + √5) ∧
      1 / (299792458 : ℝ) ^ 4 / Real.log (1 + √5) < 1.054183721775e-34 := by
  obtain ⟨h1, h2⟩ := log_one_add_sqrt5_fine
  have hS : 0 < Real.log (1 + √5) := by linarith
  constructor
  · rw [lt_div_iff₀ hS]
    calc 1.054183721765e-34 * Real.log (1 + √5)
        < 1.054183721765e-34 * 1.1743590056196 := by gcongr
      _ < 1 / (299792458 : ℝ) ^ 4 := by norm_num
  · rw [div_lt_iff₀ hS]
    calc 1 / (299792458 : ℝ) ^ 4 < 1.054183721775e-34 * 1.1743590056195 := by norm_num
      _ < 1.054183721775e-34 * Real.log (1 + √5) := by gcongr

/-- The on-site potential `𝒱_sp(τ, s) = (3a/2)τ² + (b/2)s + (λ/4)(3τ² + κs)²`, `s = |S|²`. -/
noncomputable def vsp (a b lam κ τ s : ℝ) : ℝ :=
  3 * a / 2 * τ ^ 2 + b / 2 * s + lam / 4 * (3 * τ ^ 2 + κ * s) ^ 2

/-- **Lower bound.** For `a > 0`, `λ > 0`, `κ > 0`, `s ≥ 0`:
`𝒱_sp ≥ −b₋²/(4λκ²)`, `b₋ = max(−b, 0)`. -/
theorem vsp_lower {a b lam κ τ s : ℝ} (ha : 0 < a) (hl : 0 < lam) (hk : 0 < κ) (hs : 0 ≤ s) :
    -(max (-b) 0) ^ 2 / (4 * lam * κ ^ 2) ≤ vsp a b lam κ τ s := by
  unfold vsp
  have hk2 : 0 < κ ^ 2 := by positivity
  have h4 : 0 < 4 * lam * κ ^ 2 := by positivity
  have ht : 0 ≤ 3 * τ ^ 2 := by positivity
  have hsq : κ ^ 2 * s ^ 2 ≤ (3 * τ ^ 2 + κ * s) ^ 2 := by
    have : κ * s ≤ 3 * τ ^ 2 + κ * s := by linarith
    have h0 : 0 ≤ κ * s := by positivity
    nlinarith
  have hτ : 0 ≤ 3 * a / 2 * τ ^ 2 := by positivity
  have key : -(max (-b) 0) ^ 2 / (4 * lam * κ ^ 2) ≤ b / 2 * s + lam / 4 * (κ ^ 2 * s ^ 2) := by
    rw [div_le_iff₀ h4]
    rcases le_or_gt 0 b with hb | hb
    · rw [max_eq_right (by linarith)]
      have : 0 ≤ b / 2 * s := by positivity
      have : 0 ≤ lam / 4 * (κ ^ 2 * s ^ 2) := by positivity
      nlinarith
    · rw [max_eq_left (by linarith)]
      nlinarith [sq_nonneg (lam * κ ^ 2 * s + b)]
  have : lam / 4 * (κ ^ 2 * s ^ 2) ≤ lam / 4 * (3 * τ ^ 2 + κ * s) ^ 2 := by gcongr
  linarith

/-- **Quartic growth.** With `m = min 3 κ`, `𝒱_sp ≥ (λ/4)m²(τ² + s)² + (b/2)s`. -/
theorem vsp_coercive {a b lam κ τ s : ℝ} (ha : 0 < a) (hl : 0 < lam) (hk : 0 < κ) (hs : 0 ≤ s) :
    lam / 4 * (min 3 κ) ^ 2 * (τ ^ 2 + s) ^ 2 + b / 2 * s ≤ vsp a b lam κ τ s := by
  unfold vsp
  have hm0 : 0 ≤ min 3 κ := le_min (by norm_num) hk.le
  have hm1 : min 3 κ ≤ 3 := min_le_left _ _
  have hm2 : min 3 κ ≤ κ := min_le_right _ _
  have hτ : 0 ≤ τ ^ 2 := sq_nonneg _
  have hle : min 3 κ * (τ ^ 2 + s) ≤ 3 * τ ^ 2 + κ * s := by nlinarith
  have h0 : 0 ≤ min 3 κ * (τ ^ 2 + s) := by positivity
  have hsq : (min 3 κ) ^ 2 * (τ ^ 2 + s) ^ 2 ≤ (3 * τ ^ 2 + κ * s) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ h0 hle 2
  have : 0 ≤ 3 * a / 2 * τ ^ 2 := by positivity
  nlinarith

/-- **Evenness.** `𝒱_sp` depends on `τ` through `τ²`, so it is invariant under `E ↦ −E`. -/
theorem vsp_even (a b lam κ τ s : ℝ) : vsp a b lam κ (-τ) s = vsp a b lam κ τ s := by
  unfold vsp; ring

/-- **The curl of a gradient vanishes** on an oriented square plaquette `p₀p₁p₂p₃`, so the magnetic
term is invariant under the local phase action `a_e ↦ a_e + ϑ_{t(e)} − ϑ_{s(e)}`. -/
theorem plaquette_exact (a₀₁ a₁₂ a₂₃ a₃₀ ϑ₀ ϑ₁ ϑ₂ ϑ₃ : ℝ) :
    (a₀₁ + (ϑ₁ - ϑ₀)) + (a₁₂ + (ϑ₂ - ϑ₁)) + (a₂₃ + (ϑ₃ - ϑ₂)) + (a₃₀ + (ϑ₀ - ϑ₃)) =
      a₀₁ + a₁₂ + a₂₃ + a₃₀ := by ring

/-- **The SI vacuum-density coordinate** `ρ_vac = 1/(2πc)` at `L = 1`, to the printed digits:
`5.308837455·10⁻¹⁰ < ρ_vac < 5.308837465·10⁻¹⁰`. -/
theorem rho_vac_SI :
    5.308837455e-10 < 1 / (2 * π * (299792458 : ℝ)) ∧
      1 / (2 * π * (299792458 : ℝ)) < 5.308837465e-10 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hπ : 0 < π := pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

end QEG.PaperV.CellChainN
