module

public import Mathlib

/-!
# Quantum gravity, tanda 14: the higher-order quartic remainder and the window at the carrier point

* `feshbach_remainder`: if the `k`-th term of the Feshbach expansion with three or more quartic
  insertions is bounded by `A ε^{k+2}` (each further insertion costs the relative factor `ε` of a
  single quartic insertion with respect to the free fast Hamiltonian, `generated_term_bound`),
  the whole remainder is at most `A ε² / (1 - ε)`. With `A = 𝔎 U` this is the relative remainder
  `η ≤ 𝔎 ε²/(1-ε)` of the quartic beta map (Paper V, eq. `qegalphaeta3`).
* `pow_le_of_mul_small`: `(1+η)^M ≤ 11/10` whenever `M η ≤ 1/20`.
* `carrier_window`: at the carrier point (`U₀ ≤ 5·10⁻⁹⁵`, `R₀ = 9`, `𝔍₁ = 7/512`) the drift
  `δ = 54 R₀² U₀ 𝔍₁` and any remainder `η ≤ 10⁻¹²⁰` admit a window of `M ≥ 143` block steps with
  `M (δ + η) ≤ 1/2` and `(1+η)^M ≤ 11/10`: the hypotheses of `master_flow_v3` hold through every
  physical scale.
-/

@[expose] public section

namespace QEG.N.Gravity.Remainder

/-- **The Feshbach remainder of degree three and higher.** -/
theorem feshbach_remainder (T : ℕ → ℝ) (A ε : ℝ) (_hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε : ε < 1)
    (hT : ∀ k, |T k| ≤ A * ε ^ (k + 2)) :
    Summable T ∧ |∑' k, T k| ≤ A * ε ^ 2 / (1 - ε) := by
  have hg : Summable (fun k : ℕ => A * ε ^ (k + 2)) := by
    have := (summable_geometric_of_lt_one hε0 hε).mul_left (A * ε ^ 2)
    refine this.congr fun k => ?_
    ring
  have hs : Summable T := Summable.of_norm_bounded hg (fun k => by
    rw [Real.norm_eq_abs]; exact hT k)
  refine ⟨hs, ?_⟩
  have habs : Summable (fun k => |T k|) := Summable.of_nonneg_of_le (fun k => abs_nonneg _) hT hg
  calc |∑' k, T k| ≤ ∑' k, |T k| := by
        have := norm_tsum_le_tsum_norm (f := T) (by simpa [Real.norm_eq_abs] using habs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' k, A * ε ^ (k + 2) := Summable.tsum_le_tsum hT habs hg
    _ = A * ε ^ 2 * ∑' k, ε ^ k := by
        rw [← tsum_mul_left]; congr 1; funext k; ring
    _ = A * ε ^ 2 / (1 - ε) := by
        rw [tsum_geometric_of_lt_one hε0 hε]; field_simp

/-- **Accumulated remainder.** `(1 + η)^M ≤ 11/10` whenever `M η ≤ 1/20`. -/
theorem pow_le_of_mul_small (η : ℝ) (M : ℕ) (hη : 0 ≤ η) (h : M * η ≤ 1 / 20) :
    (1 + η) ^ M ≤ 11 / 10 := by
  have h1 : (1 + η) ^ M ≤ Real.exp (M * η) := by
    calc (1 + η) ^ M ≤ (Real.exp η) ^ M := by
          gcongr; linarith [Real.add_one_le_exp η]
      _ = Real.exp (M * η) := by rw [← Real.exp_natCast_mul]
  have h2 : Real.exp (M * η) ≤ Real.exp (1 / 20) := Real.exp_le_exp.2 h
  have h3 : Real.exp (1 / 20 : ℝ) ≤ 11 / 10 := by
    have := Real.exp_bound' (x := (1 / 20 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  linarith

/-- **The window at the carrier point.** With the certified range `4.7·10⁻⁹⁵ ≤ U₀ ≤ 5·10⁻⁹⁵`
and a remainder `η ≤ 10⁻¹²⁰`, there are `M ≥ 143` block steps with `M (δ + η) ≤ 1/2` and
`(1+η)^M ≤ 11/10`, where `δ = 54 R₀² U₀ 𝔍₁`. -/
theorem carrier_window (U η : ℝ) (hUlo : 4.7e-95 ≤ U) (hU : U ≤ 5e-95) (hη0 : 0 ≤ η)
    (hη : η ≤ 1e-120) :
    ∃ M : ℕ, 143 ≤ M ∧ (M : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ M ≤ 11 / 10 := by
  set δ := 54 * 9 ^ 2 * U * (7 / 512) with hδ
  have hδlo : 54 * 9 ^ 2 * 4.7e-95 * (7 / 512) ≤ δ := by rw [hδ]; gcongr
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) hδlo
  have hM : (⌊1 / (4 * δ)⌋₊ : ℝ) ≤ 1 / (4 * δ) := Nat.floor_le (by positivity)
  have hM2 : (⌊1 / (4 * δ)⌋₊ : ℝ) ≤ 1 / (4 * (54 * 9 ^ 2 * 4.7e-95 * (7 / 512))) :=
    hM.trans (by gcongr)
  have hMη : (⌊1 / (4 * δ)⌋₊ : ℝ) * η ≤ 1 / 20 := by
    calc (⌊1 / (4 * δ)⌋₊ : ℝ) * η
        ≤ 1 / (4 * (54 * 9 ^ 2 * 4.7e-95 * (7 / 512))) * 1e-120 := by gcongr
      _ ≤ 1 / 20 := by norm_num
  refine ⟨⌊1 / (4 * δ)⌋₊, ?_, ?_, pow_le_of_mul_small η _ hη0 hMη⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ (by positivity)]
    have : (143 : ℝ) * (4 * δ) ≤ 143 * (4 * (54 * 9 ^ 2 * 5e-95 * (7 / 512))) := by
      rw [hδ]; gcongr
    push_cast
    linarith [show (143 : ℝ) * (4 * (54 * 9 ^ 2 * 5e-95 * (7 / 512))) < 1 by norm_num]
  · have hMd : (⌊1 / (4 * δ)⌋₊ : ℝ) * δ ≤ 1 / 4 := by
      calc (⌊1 / (4 * δ)⌋₊ : ℝ) * δ ≤ 1 / (4 * δ) * δ := by gcongr
        _ = 1 / 4 := by field_simp
    nlinarith

/-- **The remainder at the carrier point.** Each further quartic insertion contracts two fast
propagators, so its relative size is `ε = 54 R₀² U₀ 𝔍₁` (`R₀ = 9`, `𝔍₁ = 7/512`), the single-insertion factor of the pair block (`ladder_factor`);
the remainder `𝔎 ε²/(1-ε) = 4 𝔎 R₀³ U₀² 𝔍₁² /(1-ε)` of Paper V is below `10⁻¹²⁰` for every
extraction norm `𝔎 ≤ 10³⁰` and `U₀ ≤ 5·10⁻⁹⁵`. -/
theorem carrier_remainder (K U : ℝ) (hK : K ≤ 1e30) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) :
    K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512)) ≤ 1e-120 := by
  set ε := 54 * 9 ^ 2 * U * (7 / 512) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1e-90 := by rw [hε]; nlinarith
  have h1 : 0 < 1 - ε := by linarith
  rw [div_le_iff₀ h1]
  have : ε ^ 2 ≤ (1e-90) ^ 2 := pow_le_pow_left₀ hε0 hε1 2
  have hKε : K * ε ^ 2 ≤ 1e30 * (1e-90) ^ 2 := by
    rcases le_or_gt 0 K with hK0 | hK0
    · calc K * ε ^ 2 ≤ K * (1e-90) ^ 2 := by gcongr
        _ ≤ 1e30 * (1e-90) ^ 2 := by gcongr
    · have : K * ε ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hK0.le (sq_nonneg _)
      linarith [show (0 : ℝ) ≤ 1e30 * (1e-90) ^ 2 by norm_num]
  nlinarith

/-- **The hypotheses of `master_flow_v3` at the carrier point.** With `δ = 54 R₀² U₀ 𝔍₁`, the
relative remainder `η ≤ 𝔎 ε²/(1-ε)`, `ε = 54 R₀² U₀ 𝔍₁`, and the certified ranges, there is
a scale range `N ≥ 142` with `(N+1)(δ+η) ≤ 1/2` and `(1+η)^{N+1} ≤ 11/10`. -/
theorem carrier_flow_hypotheses (K U η : ℝ) (hK : K ≤ 1e30) (hUlo : 4.7e-95 ≤ U)
    (hU : U ≤ 5e-95) (hη0 : 0 ≤ η)
    (hη : η ≤ K * (54 * 9 ^ 2 * U * (7 / 512)) ^ 2 / (1 - 54 * 9 ^ 2 * U * (7 / 512))) :
    ∃ N : ℕ, 142 ≤ N ∧ ((N + 1 : ℕ) : ℝ) * (54 * 9 ^ 2 * U * (7 / 512) + η) ≤ 1 / 2 ∧
      (1 + η) ^ (N + 1) ≤ 11 / 10 := by
  have hη' : η ≤ 1e-120 := hη.trans (carrier_remainder K U hK (by linarith) hU)
  obtain ⟨M, hM, h1, h2⟩ := carrier_window U η hUlo hU hη0 hη'
  refine ⟨M - 1, by omega, ?_, ?_⟩
  · rw [show M - 1 + 1 = M by omega]; exact h1
  · rw [show M - 1 + 1 = M by omega]; exact h2

end QEG.N.Gravity.Remainder
