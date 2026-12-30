module

public import Mathlib
public import QEG.N.Gravity.LambdaChain

/-!
# Paper V, Proposition 12.11: values of the dark-to-baryon ratio

The algebra `3N_Δ·2πρ_vacL³ = (3/2)ρ_vacL³` and `3N_Δ·2π²S(1−7α²) = (3π/2)S(1−7α²)` is
`PaperV.dark_baryon_ratio`. Here the evaluations:

* `exp_window`: `1.046917 < e^{2πα} < 1.046919` for `α⁻¹ ∈ [137.035998, 137.036]`;
* `energy_per_baryon`: with `m_n c² ∈ [0.9395629, 0.9395631]` GeV and
  `m_N = m_{N,0}e^{2πα}(1 − 21α²)` (to the order of Paper IV), `ρ_DM/n_b = (3π/2)S(1−7α²)m_{N,0}c²`
  lies in `(4.969, 4.971)` GeV;
* `density_ratio`: with the comparison mass per baryon `m̄_bc² = 0.93713` GeV,
  `Ω_c/Ω_b ∈ (5.302, 5.306)`;
* `planck_pull`: `0.89–0.96` standard deviations below the Planck 2018 ratio.
-/

@[expose] public section

namespace QEG.PaperVN.DarkRatio

open Real Finset

theorem exp_window (A : ℝ) (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036) :
    1.046917 < Real.exp (2 * π / A) ∧ Real.exp (2 * π / A) < 1.046919 := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  have hA : 0 < A := by linarith
  set x := 2 * π / A with hx
  have hx1 : 0.0458506 < x := by
    rw [hx, lt_div_iff₀ hA]; nlinarith
  have hx2 : x < 0.0458508 := by
    rw [hx, div_lt_iff₀ hA]; nlinarith
  have hb := Real.exp_bound (x := x) (by rw [abs_of_pos (by linarith)]; linarith) (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  rw [abs_of_pos (by linarith : (0:ℝ) < x)] at hb
  have hab := abs_le.mp hb
  constructor <;> nlinarith [hab.1, hab.2]

theorem energy_per_baryon (A mn : ℝ) (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036)
    (hm1 : 0.9395629 ≤ mn) (hm2 : mn ≤ 0.9395631) :
    4.969 < 3 * π / 2 * Real.log (1 + √5) * (1 - 7 * (1 / A) ^ 2) *
        (mn / (Real.exp (2 * π / A) * (1 - 21 * (1 / A) ^ 2))) ∧
      3 * π / 2 * Real.log (1 + √5) * (1 - 7 * (1 / A) ^ 2) *
        (mn / (Real.exp (2 * π / A) * (1 - 21 * (1 / A) ^ 2))) < 4.971 := by
  have hp1 := Real.pi_gt_d6; have hp2 := Real.pi_lt_d6
  obtain ⟨hS1, hS2⟩ := QEG.N.Gravity.LambdaChain.spack_range
  obtain ⟨he1, he2⟩ := exp_window A h1 h2
  have hA : 0 < A := by linarith
  have hα1 : 1 / 137.036 ≤ 1 / A := by gcongr
  have hα2 : 1 / A ≤ 1 / 137.035998 := by gcongr
  have ha2 : (1 / A) ^ 2 ≤ (1 / 137.035998) ^ 2 := pow_le_pow_left₀ (by positivity) hα2 2
  have ha1 : (1 / 137.036) ^ 2 ≤ (1 / A) ^ 2 := pow_le_pow_left₀ (by positivity) hα1 2
  have q7l : 1 - 7 * (1 / 137.035998 : ℝ) ^ 2 ≤ 1 - 7 * (1 / A) ^ 2 := by linarith
  have q7u : 1 - 7 * (1 / A) ^ 2 ≤ 1 - 7 * (1 / 137.036 : ℝ) ^ 2 := by linarith
  have q21l : 1 - 21 * (1 / 137.035998 : ℝ) ^ 2 ≤ 1 - 21 * (1 / A) ^ 2 := by linarith
  have q21u : 1 - 21 * (1 / A) ^ 2 ≤ 1 - 21 * (1 / 137.036 : ℝ) ^ 2 := by linarith
  have hq7p : (0:ℝ) < 1 - 7 * (1 / 137.035998) ^ 2 := by norm_num
  have hq21p : (0:ℝ) < 1 - 21 * (1 / 137.035998) ^ 2 := by norm_num
  set q7 := 1 - 7 * (1 / A) ^ 2
  set q21 := 1 - 21 * (1 / A) ^ 2
  set e := Real.exp (2 * π / A)
  set S := Real.log (1 + √5)
  have hrw : ∀ P : ℝ, P * (mn / (e * q21)) = P * mn / (e * q21) := fun P => by ring
  rw [hrw]
  constructor
  · have hnum : 3 * 3.141592 / 2 * 1.17435 * (1 - 7 * (1 / 137.035998 : ℝ) ^ 2) * 0.9395629 ≤
        3 * π / 2 * S * q7 * mn := by gcongr
    have hden : e * q21 ≤ 1.046919 * (1 - 21 * (1 / 137.036 : ℝ) ^ 2) := by
      gcongr
    calc (4.969 : ℝ) < 3 * 3.141592 / 2 * 1.17435 * (1 - 7 * (1 / 137.035998 : ℝ) ^ 2) * 0.9395629 /
          (1.046919 * (1 - 21 * (1 / 137.036 : ℝ) ^ 2)) := by norm_num
      _ ≤ 3 * π / 2 * S * q7 * mn / (e * q21) := by
          gcongr
  · have hnum : 3 * π / 2 * S * q7 * mn ≤
        3 * 3.141593 / 2 * 1.17437 * (1 - 7 * (1 / 137.036 : ℝ) ^ 2) * 0.9395631 := by
      gcongr <;> linarith
    have hden : 1.046917 * (1 - 21 * (1 / 137.035998 : ℝ) ^ 2) ≤ e * q21 := by
      gcongr
    calc 3 * π / 2 * S * q7 * mn / (e * q21) ≤
          3 * 3.141593 / 2 * 1.17437 * (1 - 7 * (1 / 137.036 : ℝ) ^ 2) * 0.9395631 /
          (1.046917 * (1 - 21 * (1 / 137.035998 : ℝ) ^ 2)) := by
          gcongr
      _ < 4.971 := by norm_num

theorem density_ratio (E : ℝ) (h1 : 4.969 < E) (h2 : E < 4.971) :
    5.302 < E / 0.93713 ∧ E / 0.93713 < 5.306 := by
  constructor <;> [rw [lt_div_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]] <;> linarith

/-- Comparison with Planck 2018: `Ω_ch²/Ω_bh² = 0.1200/0.02237 ± 0.065`; the pull of the derived ratio
lies in `(0.89, 0.96)` standard deviations (printed `0.93`). -/
theorem planck_pull (r : ℝ) (h1 : 5.302 < r) (h2 : r < 5.306) :
    0.89 < (0.1200 / 0.02237 - r) / 0.065 ∧ (0.1200 / 0.02237 - r) / 0.065 < 0.96 := by
  constructor <;> [rw [lt_div_iff₀ (by norm_num)]; rw [div_lt_iff₀ (by norm_num)]] <;> norm_num <;> linarith

end QEG.PaperVN.DarkRatio
