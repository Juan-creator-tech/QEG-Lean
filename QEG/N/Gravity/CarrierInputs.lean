module

public import QEG.N.Gravity.SchurSandwich
public import QEG.N.Gravity.CarrierPoint
public import QEG.N.Gravity.Remainder

/-!
# Quantum gravity, tanda 15: the inputs of the carrier point derived from `ν`, `λ_QEG` and `a₀`

Paper V fixes the initial data of the block flow at the carrier point by
`ν = 1/(2π c⁶)`, `γ₄ = ν λ_QEG`, `U₀ = 9 γ₄`, `μ_{τ,0} = 3 ν a₀`, and the first-block bound
`B₀ = B_N(N = 0)` of eq. `qeguvBN` with `C_* = 3`, `c_* = 1`, `n = 8`, `D = 42`. This file
derives the certified ranges used by `small_cell_margin`, `scale_range_margin` and
`carrier_window` from these formulas, with only `λ_QEG`, `a₀` and the shear compensation `b₀`
as inputs:

* `nu_range`: `2.1922·10⁻⁵² ≤ ν ≤ 2.1923·10⁻⁵²` at `c = 299 792 458`;
* `gamma_range`, `U_range`: `5.227·10⁻⁹⁶ ≤ γ₄ ≤ 5.228·10⁻⁹⁶` and `4.7·10⁻⁹⁵ ≤ U₀ ≤ 5·10⁻⁹⁵` for
  `λ_QEG ∈ [2.3844·10⁻⁴⁴, 2.3847·10⁻⁴⁴]`;
* `mu_range`: `μ_{τ,0} ≥ 6.5·10⁻⁵²` for `a₀ ≥ 1 - 10⁻⁴⁰`;
* `B0_range`: `B₀ ≤ 7·10⁻⁴⁶` from the explicit formula.
-/

@[expose] public section

namespace QEG.N.Gravity.CarrierInputs

open Real

/-- `ν = 1/(2π c⁶)`. -/
noncomputable def nu (c : ℝ) : ℝ := 1 / (((2 : ℕ) : ℝ) * Real.pi * c ^ (6 : ℕ))

theorem nu_range : 2.1922e-52 ≤ nu 299792458 ∧ nu 299792458 ≤ 2.1923e-52 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  unfold nu
  push_cast
  have hc : (0 : ℝ) < 299792458 ^ 6 := by positivity
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem gamma_range (ν lam : ℝ) (hν1 : 2.1922e-52 ≤ ν) (hν2 : ν ≤ 2.1923e-52)
    (hl1 : 2.3844e-44 ≤ lam) (hl2 : lam ≤ 2.3847e-44) :
    5.227e-96 ≤ ν * lam ∧ ν * lam ≤ 5.228e-96 := by
  constructor <;> nlinarith

theorem U_range (γ : ℝ) (h1 : 5.227e-96 ≤ γ) (h2 : γ ≤ 5.228e-96) :
    4.7e-95 ≤ 9 * γ ∧ 9 * γ ≤ 5e-95 := by
  constructor <;> linarith

theorem mu_range (ν a : ℝ) (hν1 : 2.1922e-52 ≤ ν) (ha : 1 - 1e-40 ≤ a) : 6.5e-52 ≤ 3 * ν * a := by
  nlinarith

/-- The fast moments `Y₂, Y₃, Y₄` for `D = 42`. -/
theorem fast_moments :
    (1 / 2) * Real.sqrt (42 * 44) ≤ 43 / 2 ∧
    Real.sqrt (42 * 44 * 46 / 8) ≤ 1031 / 10 ∧
    (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) ≤ 505 := by
  refine ⟨?_, ?_, ?_⟩
  · have : Real.sqrt (42 * 44) ≤ 43 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc (1 / 2) * Real.sqrt (42 * 44) ≤ (1 / 2) * 43 := by gcongr
      _ = 43 / 2 := by norm_num
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  · have : Real.sqrt (42 * 44 * 46 * 48) ≤ 2020 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) ≤ (1 / 4) * 2020 := by gcongr
      _ = 505 := by norm_num

/-- The quartic prefactor `C_*² / (1 - ν b₋)^{3/2}` is at most `9.0001` when `ν b₋ ≤ 10⁻⁹⁰`. -/
theorem prefactor_range (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) :
    9 / (1 - x) ^ ((3 : ℝ) / 2) ≤ 9.0001 := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ 1 := by linarith
  have hge : (1 - x) ^ (2 : ℝ) ≤ (1 - x) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge h1 h2 (by norm_num)
  have h3 : (1 - x) ^ (2 : ℝ) = (1 - x) ^ 2 := by norm_cast
  rw [h3] at hge
  have h4 : 0.99999 ≤ (1 - x) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- **The first-block bound at the carrier point.** With `γ₄ ∈ [5.227, 5.228]·10⁻⁹⁶`, the prefactor
`K ≤ 9.0001`, and the moments of `D = 42`, the explicit `B_N` at `N = 0` is below `7·10⁻⁴⁶`. -/
theorem B0_range (γ K : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96) (hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) :
    Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
      ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ ≤ 7e-46 := by
  obtain ⟨y2, y3, y4⟩ := fast_moments
  have hγ0 : 0 < γ := by linarith
  set Y2 := (1 / 2) * Real.sqrt (42 * 44)
  set Y3 := Real.sqrt (42 * 44 * 46 / 8)
  set Y4 := (1 / 4) * Real.sqrt (42 * 44 * 46 * 48)
  have hY2 : 0 ≤ Y2 := by positivity
  have hY3 : 0 ≤ Y3 := by positivity
  have hY4 : 0 ≤ Y4 := by positivity
  -- the slow moments: `γ U₂ = 8 √γ`, `U₂ ≤ 3.6·10⁴⁸`, `√U₂ ≤ 1.9·10²⁴`
  have hsg : Real.sqrt γ ≤ 2.2865e-48 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hsg0 : 2.286e-48 ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
  have hU2 : Mixing.U2 1 64 γ = 8 / Real.sqrt γ := by
    unfold Mixing.U2
    rw [Real.sqrt_div' _ hγ0.le, show Real.sqrt 64 = 8 by
      rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hU2b : Mixing.U2 1 64 γ ≤ 3.6e48 := by
    rw [hU2, div_le_iff₀ (by linarith)]; nlinarith
  have hU2n : 0 ≤ Mixing.U2 1 64 γ := by rw [hU2]; positivity
  have hsU : Real.sqrt (Mixing.U2 1 64 γ) ≤ 1.9e24 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
  have hgU : γ * Mixing.U2 1 64 γ ≤ 8 * 2.2865e-48 := by
    rw [hU2, mul_div_assoc', div_le_iff₀ (by linarith)]
    have : γ = Real.sqrt γ * Real.sqrt γ := (Real.mul_self_sqrt hγ0.le).symm
    nlinarith
  have h8 : 2.8 ≤ Real.sqrt 8 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold Mixing.BN
  simp only [Nat.cast_ofNat]
  -- three terms
  have t1 : γ * K * (Y4 / 4) ≤ 5.228e-96 * 9.0001 * (505 / 4) := by gcongr
  have t2 : γ * K * (3 * Y2 * Mixing.U2 1 64 γ / 16) ≤ 9.0001 * (3 * (43 / 2) / 16) * (8 * 2.2865e-48) := by
    have : γ * K * (3 * Y2 * Mixing.U2 1 64 γ / 16) = K * (3 * Y2 / 16) * (γ * Mixing.U2 1 64 γ) := by ring
    rw [this]; gcongr
  have t3 : γ * K * (Y3 * Real.sqrt (Mixing.U2 1 64 γ) / Real.sqrt 8) ≤
      5.228e-96 * 9.0001 * (1031 / 10 * 1.9e24 / 2.8) := by
    gcongr
  have : γ * K * (Y4 / 4 + 3 * Y2 * Mixing.U2 1 64 γ / 16 + Y3 * Real.sqrt (Mixing.U2 1 64 γ) /
      Real.sqrt 8) = γ * K * (Y4 / 4) + γ * K * (3 * Y2 * Mixing.U2 1 64 γ / 16) +
      γ * K * (Y3 * Real.sqrt (Mixing.U2 1 64 γ) / Real.sqrt 8) := by ring
  rw [this]
  norm_num at t1 t2 t3 ⊢
  linarith

/-- **The carrier point from its inputs.** With `ν = 1/(2πc⁶)` at `c = 299 792 458`,
`λ_QEG ∈ [2.3844, 2.3847]·10⁻⁴⁴`, `a₀ ≥ 1 - 10⁻⁴⁰`, a shear compensation with
`0 ≤ ν b₋ ≤ 10⁻⁹⁰` and any extraction norm `𝔎 ≤ 10³⁰`, the initial data
`γ₄ = νλ`, `U₀ = 9γ₄`, `μ_{τ,0} = 3νa₀`, `B₀ = B_N(0)` satisfy the small-cell condition, the scale
range exceeds `143` pair-blocks, and the window hypotheses of `master_flow_v3` hold for every
remainder `η ≤ 𝔎 ε²/(1-ε)`. -/
theorem carrier_from_inputs (lam a x K η : ℝ) (hl1 : 2.3844e-44 ≤ lam) (hl2 : lam ≤ 2.3847e-44)
    (ha : 1 - 1e-40 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hη0 : 0 ≤ η)
    (hη : η ≤ K * (54 * 9 ^ 2 * (9 * (nu 299792458 * lam)) * (7 / 512)) ^ 2 /
      (1 - 54 * 9 ^ 2 * (9 * (nu 299792458 * lam)) * (7 / 512))) :
    let γ := nu 299792458 * lam
    let B₀ := Mixing.BN (9 / (1 - x) ^ ((3 : ℝ) / 2)) ((1 / 2) * Real.sqrt (42 * 44))
      (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ
    (5 * B₀ < 1 ∧ K * 9 * (9 * γ) * (7 / 512) / 27 < 1 ∧
      4 * K * B₀ ^ 2 / ((1 - B₀) * (3 * nu 299792458 * a)) < 1) ∧
    143 ≤ ⌊1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512))⌋₊ ∧
    (∃ N : ℕ, 142 ≤ N ∧ ((N + 1 : ℕ) : ℝ) * (54 * 9 ^ 2 * (9 * γ) * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ (N + 1) ≤ 11 / 10) := by
  intro γ B₀
  obtain ⟨hν1, hν2⟩ := nu_range
  obtain ⟨hγ1, hγ2⟩ := gamma_range _ lam hν1 hν2 hl1 hl2
  obtain ⟨hU1, hU2⟩ := U_range γ hγ1 hγ2
  have hμ := mu_range _ a hν1 ha
  have hKp := prefactor_range x hx0 hx
  have hKp0 : 0 ≤ 9 / (1 - x) ^ ((3 : ℝ) / 2) := by
    have : 0 < 1 - x := by linarith
    positivity
  have hB := B0_range γ _ hγ1 hγ2 hKp0 hKp
  have hB0 : 0 ≤ B₀ := by
    simp only [B₀, Mixing.BN, Mixing.U2]
    have : 0 < γ := by linarith
    positivity
  refine ⟨small_cell_margin B₀ (3 * nu 299792458 * a) (9 * γ) K hB0 (hB.trans (by norm_num))
      hμ (by linarith) hU2 hK0 hK, scale_range_margin (9 * γ) (by linarith) hU2,
    Remainder.carrier_flow_hypotheses K (9 * γ) η hK hU1 hU2 hη0 hη⟩

end QEG.N.Gravity.CarrierInputs
