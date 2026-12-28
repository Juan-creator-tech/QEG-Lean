module

public import QEG.N.Gravity.CarrierInputs

/-!
# Quantum gravity, tanda 18: the local quartic coupling `λ_QEG` (Paper V chain)

Paper V obtains the local quartic coupling of the cell as `λ_QEG = ħ_ch ρ_vac / (2 S_ret)`, with
the returned depth `S_ret = S_pack (1 - 7α²)`, the localized action `(1 - 7α²) ħ_ch = ħ_loc` and
the packing relation `2π c⁵ ħ_loc ρ_vac S_pack = 1`. This file derives

* `lambda_identity`: `λ_QEG = 1 / (4π c⁵ S_pack² (1 - 7α²)²)`, so `λ_QEG` depends only on `c`,
  `S_pack` and `α`;
* `spack_range`: `1.17435 ≤ log(1 + √5) ≤ 1.17437` for the packing depth `S_pack = log(1+√5)`;
* `lambda_range`: `2.3844·10⁻⁴⁴ ≤ λ_QEG ≤ 2.3847·10⁻⁴⁴` at `c = 299 792 458`,
  `S_pack = log(1+√5)` and `α ∈ [7.29, 7.30]·10⁻³`.
-/

@[expose] public section

namespace QEG.N.Gravity.LambdaChain

open Real Finset

/-- **The local quartic coupling in closed form.** -/
theorem lambda_identity (c S α ħloc ħch ρ lam : ℝ) (hc : 0 < c) (hS : 0 < S)
    (hα : 0 < 1 - 7 * α ^ 2) (hρ : 0 < ρ)
    (hch : (1 - 7 * α ^ 2) * ħch = ħloc) (hpack : 2 * π * c ^ 5 * ħloc * ρ * S = 1)
    (hlam : lam = ħch * ρ / (2 * (S * (1 - 7 * α ^ 2)))) :
    lam = 1 / (4 * π * c ^ 5 * S ^ 2 * (1 - 7 * α ^ 2) ^ 2) := by
  have hπ : 0 < π := pi_pos
  have hloc : ħloc = 1 / (2 * π * c ^ 5 * ρ * S) := by
    field_simp; linarith
  have hch' : ħch = ħloc / (1 - 7 * α ^ 2) := by field_simp; linarith
  rw [hlam, hch', hloc]
  field_simp
  ring

/-- The golden ratio lies in `[1.61803395, 1.6180340]`. -/
theorem phi_range : 1.61803395 ≤ (1 + √5) / 2 ∧ (1 + √5) / 2 ≤ 1.6180340 := by
  have h1 : 2.2360679 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √5 ≤ 2.236068 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor <;> linarith

/-- **The packing depth.** `1.17435 ≤ log(1 + √5) ≤ 1.17437`. -/
theorem spack_range : 1.17435 ≤ Real.log (1 + √5) ∧ Real.log (1 + √5) ≤ 1.17437 := by
  obtain ⟨p1, p2⟩ := phi_range
  have hφ : 0 < (1 + √5) / 2 := by linarith
  have hsplit : Real.log (1 + √5) = Real.log 2 + Real.log ((1 + √5) / 2) := by
    rw [← Real.log_mul (by norm_num) hφ.ne']; congr 1; ring
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  -- `exp 0.48121 ≤ φ`
  have e1 : Real.exp 0.48121 ≤ (1 + √5) / 2 := by
    have := Real.exp_bound' (x := 0.48121) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  -- `φ ≤ exp 0.48122`
  have e2 : (1 + √5) / 2 ≤ Real.exp 0.48122 := by
    have := Real.sum_le_exp_of_nonneg (x := 0.48122) (by norm_num) 10
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have g1 : 0.48121 ≤ Real.log ((1 + √5) / 2) := (Real.le_log_iff_exp_le hφ).2 e1
  have g2 : Real.log ((1 + √5) / 2) ≤ 0.48122 := (Real.log_le_iff_le_exp hφ).2 e2
  rw [hsplit]
  constructor <;> linarith

/-- **The local quartic coupling at the carrier point.** -/
theorem lambda_range (α : ℝ) (hα1 : 7.29e-3 ≤ α) (hα2 : α ≤ 7.30e-3) :
    2.3844e-44 ≤ 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ∧
    1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2) ≤ 2.3847e-44 := by
  obtain ⟨s1, s2⟩ := spack_range
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  set S := Real.log (1 + √5)
  have hS0 : 0 < S := by linarith
  have ha1 : 0.99962697 ≤ 1 - 7 * α ^ 2 := by nlinarith
  have ha2 : 1 - 7 * α ^ 2 ≤ 0.999628 := by nlinarith
  have hS2a : 1.17435 ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) s1 2
  have hS2b : S ^ 2 ≤ 1.17437 ^ 2 := pow_le_pow_left₀ hS0.le s2 2
  have hA2a : 0.99962697 ^ 2 ≤ (1 - 7 * α ^ 2) ^ 2 := pow_le_pow_left₀ (by norm_num) ha1 2
  have hA2b : (1 - 7 * α ^ 2) ^ 2 ≤ 0.999628 ^ 2 := pow_le_pow_left₀ (by linarith) ha2 2
  set D := 4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * (1 - 7 * α ^ 2) ^ 2 with hD
  have hc5 : (0 : ℝ) < 299792458 ^ 5 := by positivity
  have hDlo : 4 * 3.141592 * (299792458 : ℝ) ^ 5 * 1.17435 ^ 2 * 0.99962697 ^ 2 ≤ D := by
    rw [hD]; gcongr
  have hDhi : D ≤ 4 * 3.141593 * (299792458 : ℝ) ^ 5 * 1.17437 ^ 2 * 0.999628 ^ 2 := by
    rw [hD]; gcongr
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hDlo
  constructor
  · rw [le_div_iff₀ hD0]
    calc 2.3844e-44 * D ≤ 2.3844e-44 * (4 * 3.141593 * (299792458 : ℝ) ^ 5 * 1.17437 ^ 2 *
          0.999628 ^ 2) := by gcongr
      _ ≤ 1 := by norm_num
  · rw [div_le_iff₀ hD0]
    calc (1 : ℝ) ≤ 2.3847e-44 * (4 * 3.141592 * (299792458 : ℝ) ^ 5 * 1.17435 ^ 2 *
          0.99962697 ^ 2) := by norm_num
      _ ≤ 2.3847e-44 * D := by gcongr

/-- **The carrier point from `α` alone.** With `λ_QEG = 1/(4π c⁵ S_pack² (1 - 7α²)²)`,
`S_pack = log(1+√5)`, `α ∈ [7.29, 7.30]·10⁻³`, the trace cell value `a₀ ≥ 1 - 10⁻⁴⁰`, a shear
compensation `0 ≤ ν b₋ ≤ 10⁻⁹⁰` and any extraction norm `𝔎 ≤ 10³⁰`, the small-cell condition,
the scale range and the flow window hold. -/
theorem carrier_from_alpha (α a x K η : ℝ) (hα1 : 7.29e-3 ≤ α) (hα2 : α ≤ 7.30e-3)
    (ha : 1 - 1e-40 ≤ a) (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hη0 : 0 ≤ η)
    (hη : η ≤ K * (54 * 9 ^ 2 * (9 * (CarrierInputs.nu 299792458 *
      (1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2))))
      * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * (9 * (CarrierInputs.nu 299792458 *
      (1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2))))
      * (7 / 512))) :
    let lam := 1 / (4 * π * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * α ^ 2) ^ 2)
    let γ := CarrierInputs.nu 299792458 * lam
    let B₀ := Mixing.BN (9 / (1 - x) ^ ((3 : ℝ) / 2)) ((1 / 2) * Real.sqrt (42 * 44))
      (Real.sqrt (42 * 44 * 46 / 8)) ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ
    (5 * B₀ < 1 ∧ K * 9 * (9 * γ) * (7 / 512) / 27 < 1 ∧
      4 * K * B₀ ^ 2 / ((1 - B₀) * (3 * CarrierInputs.nu 299792458 * a)) < 1) ∧
    143 ≤ ⌊1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512))⌋₊ ∧
    (∃ N : ℕ, 142 ≤ N ∧ ((N + 1 : ℕ) : ℝ) * (54 * 9 ^ 2 * (9 * γ) * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ (N + 1) ≤ 11 / 10) := by
  intro lam γ B₀
  obtain ⟨l1, l2⟩ := lambda_range α hα1 hα2
  exact CarrierInputs.carrier_from_inputs lam a x K η l1 l2 ha hx0 hx hK0 hK hη0 hη

end QEG.N.Gravity.LambdaChain
