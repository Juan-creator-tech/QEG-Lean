module

public import Mathlib
public import QEG.PaperVN.PoleRunningN
public import QEG.PaperVN.RemGenN
public import QEG.PaperVN.WindowDigitsN

/-!
# Paper V v67, Supp. Prop. S1.30 with the remainders realized at the running quartic

`pole_running_Q`: `pole_running` with the higher-order parts of step `n` realized by the fast block at the
cell quartic `Qd n` of that step (`QuarticData`, e.g. `QuarticData.running` in the fine window), through
`remaindersW_runningQ`.
*Superseded by the volume weight `c₂ = ρ_vac/8`*: stated for the old trace target `3ν`; the carrier chain uses
`PoleRunning.cell_digits_R` and `FastPoleCited.pole_coupled` with target `3ν/4`.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperVN.PoleRunning

open QEG.UnifN QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.N.Gravity QEG.PaperVN.QuarticData QEG.PaperVN.RemGen

variable {fa fb fc : ℕ → ℝ} (FW : FactorWin fa fb fc)
include FW

/-- **v67, Supp. Prop. S1.30 (i), (ii), with both the first-order parts and the remainders at the running quartic of each step**: with the higher-order parts of the
steps `n < N` realized at the running quartic coefficient of each step (`q_n ∈ (0, 5.228·10⁻⁹⁶]`), there is a
pole orbit with `μ_{S,N} = 0`, `μ_{τ,N} = 4ᴺ·3ν`; along it `0 ≤ μ_{τ,n} ≤ 4ⁿ·3ν` and `−5γ₄ < μ_{S,n} ≤ 0`; it
is the only orbit with these end conditions; and every orbit staying in the flow domain with the trace end
condition starts within `(1/4)·2⁻ᴺ` of it. Applied with `N = n_*`. -/
theorem pole_running_Q {N : ℕ} (hN : 0 < N) (q : ℕ → ℝ) (hq : ∀ n < N, 0 < q n ∧ q n ≤ 5.228e-96)
    (Qd : ∀ n, QuarticData (q n)) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n < N, ∀ b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSourcesQ (Qd n) (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n < N, ∀ a, -(1 / 4) ≤ a → LineSourcesQ (Qd n) (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n < N, ∀ b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSourcesQ (Qd n) (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n < N, ∀ a, -(1 / 4) ≤ a → LineSourcesQ (Qd n) (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μτ N = 4 ^ N * (3 * QEG.N.Principle.nuQEG) ∧ μS N = 0 ∧
      (∀ n ≤ N, 0 ≤ μτ n ∧ μτ n ≤ 4 ^ n * (3 * QEG.N.Principle.nuQEG) ∧
        -(5 * QEG.N.Principle.gammaQEG) < μS n ∧ μS n ≤ 0) ∧
      (∀ μτ' μS' : ℕ → ℝ,
        CellFlowR QEG.N.Principle.gammaQEG N fa fb fc μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μτ' N = 4 ^ N * (3 * QEG.N.Principle.nuQEG) →
        |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ 1 / 4 * (1 / 2) ^ N ∧ (μS' N = 0 → μτ' 0 = μτ 0 ∧ μS' 0 = μS 0)) := by
  obtain ⟨ν1, -⟩ := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  have hν : (5.4e-53 : ℝ) ≤ QEG.N.Principle.nuQEG := by unfold QEG.N.Principle.nuQEG; linarith
  have hγ0 : 0 < QEG.N.Principle.gammaQEG := by linarith
  -- the steps beyond the range repeat the last step; they never enter a finite-range orbit
  let m : ℕ → ℕ := fun n => min n (N - 1)
  have hm : ∀ n, m n < N := fun n => by simp only [m]; omega
  have hmn : ∀ n < N, m n = n := fun n hn => by simp only [m]; omega
  have hr := remaindersW_runningQ (fun n => q (m n)) (fun n => hq _ (hm n)) (fun n => Qd (m n))
    (fun n => rτ (m n)) (fun n => rS (m n)) (fun n => lτa _ (hm n)) (fun n => lτb _ (hm n))
    (fun n => lSa _ (hm n)) (fun n => lSb _ (hm n))
  obtain ⟨μτ, μS, F, hτN, hSN⟩ := finite_existsR FW hν hγ0 g2 hr N
  have back : ∀ {x y : ℕ → ℝ}, CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y
      (fun n => rτ (m n) (x n) (y n)) (fun n => rS (m n) (x n) (y n)) →
      CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y (fun n => rτ n (x n) (y n)) (fun n => rS n (x n) (y n)) :=
    fun F => F.congr (fun n hn => by simp only [hmn n hn]) (fun n hn => by simp only [hmn n hn])
  have fwd : ∀ {x y : ℕ → ℝ}, CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y
      (fun n => rτ n (x n) (y n)) (fun n => rS n (x n) (y n)) →
      CellFlowR QEG.N.Principle.gammaQEG N fa fb fc x y
        (fun n => rτ (m n) (x n) (y n)) (fun n => rS (m n) (x n) (y n)) :=
    fun F => F.congr (fun n hn => by simp only [hmn n hn]) (fun n hn => by simp only [hmn n hn])
  refine ⟨μτ, μS, back F, hτN, hSN, finite_boundsR FW hν hγ0 g2 F hτN hSN,
    fun μτ' μS' F' hτ' => ⟨?_, fun hS' => ?_⟩⟩
  · exact finite_sensitivityR FW hγ0 g2 hr F (fwd F') (by rw [hτN, hτ']) hSN
  · obtain ⟨a, b⟩ := finite_uniqueR FW hγ0 g2 hr F (fwd F') (by rw [hτN, hτ']) (by rw [hSN, hS'])
    exact ⟨a.symm, b.symm⟩


omit FW in
/-- **The quartic data of a step from its factors** in the fine window `7/9 − 10⁻²⁴ ≤ a, b, c ≤ 1 + 10⁻²⁴`:
the factors divided by `M = 1 + 10⁻²⁴` lie in `[m, 1]`, `m = (7/9 − 10⁻²⁴)/M`, with `1/m ≤ 1.3` and
`B² ≤ 3AC`; the scale is `γM`. -/
noncomputable def stepData (a b c γ : ℝ) (ha : 7 / 9 - 1e-24 ≤ a) (ha1 : a ≤ 1 + 1e-24)
    (hb : 7 / 9 - 1e-24 ≤ b) (hb1 : b ≤ 1 + 1e-24) (hc : 7 / 9 - 1e-24 ≤ c) (hc1 : c ≤ 1 + 1e-24)
    (hγ : 0 < γ) : QuarticData (γ * (1 + 1e-24)) :=
  running (a / (1 + 1e-24)) (b / (1 + 1e-24)) (c / (1 + 1e-24)) 1 (γ * (1 + 1e-24))
    ((7 / 9 - 1e-24) / (1 + 1e-24)) (by norm_num)
    (div_le_div_of_nonneg_right ha (by norm_num)) (div_le_div_of_nonneg_right hb (by norm_num))
    (div_le_div_of_nonneg_right hc (by norm_num))
    (by rw [div_le_one (by norm_num)]; exact ha1) (by rw [div_le_one (by norm_num)]; exact hb1)
    (by rw [div_le_one (by norm_num)]; exact hc1)
    (by
      have b1 : b / (1 + 1e-24) ≤ 1 := by rw [div_le_one (by norm_num)]; exact hb1
      have b0 : 0 ≤ b / (1 + 1e-24) := div_nonneg (by linarith) (by norm_num)
      have a0 : (7 / 9 - 1e-24) / (1 + 1e-24) ≤ a / (1 + 1e-24) := div_le_div_of_nonneg_right ha (by norm_num)
      have c0 : (7 / 9 - 1e-24) / (1 + 1e-24) ≤ c / (1 + 1e-24) := div_le_div_of_nonneg_right hc (by norm_num)
      have m0 : (0.7 : ℝ) ≤ (7 / 9 - 1e-24) / (1 + 1e-24) := by rw [le_div_iff₀ (by norm_num)]; norm_num
      nlinarith [mul_le_mul (m0.trans a0) (m0.trans c0) (by norm_num) (by linarith)])
    (by rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]; norm_num) (by norm_num) (by norm_num)
    (by positivity)

omit FW in
/-- The quartic of `stepData` is the running quartic of the step with factors `(a, b, c)` at scale `γ`. -/
theorem stepData_V (a b c γ : ℝ) (ha : 7 / 9 - 1e-24 ≤ a) (ha1 : a ≤ 1 + 1e-24)
    (hb : 7 / 9 - 1e-24 ≤ b) (hb1 : b ≤ 1 + 1e-24) (hc : 7 / 9 - 1e-24 ≤ c) (hc1 : c ≤ 1 + 1e-24)
    (hγ : 0 < γ) :
    (stepData a b c γ ha ha1 hb hb1 hc hc1 hγ).V = QEG.PaperVN.RunningQuartic.V0r a b c 1 γ := by
  funext y
  exact (QEG.PaperVN.RunningQuartic.V0r_scale a b c 1 γ (1 + 1e-24) (by norm_num) y).symm

omit FW in
/-- **The scale of a step stays below `5.228·10⁻⁹⁶`** at the derived `γ₄`. -/
theorem stepData_scale : 0 < QEG.N.Principle.gammaQEG * (1 + 1e-24) ∧
    QEG.N.Principle.gammaQEG * (1 + 1e-24) ≤ 5.228e-96 := by
  obtain ⟨g1, g2⟩ := QEG.PaperVN.WindowDigits.gamma_fine
  constructor <;> nlinarith

end QEG.PaperVN.PoleRunning
