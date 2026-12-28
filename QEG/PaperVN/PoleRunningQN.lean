module

public import Mathlib
public import QEG.PaperVN.PoleRunningN
public import QEG.PaperVN.RemGenN

/-!
# Paper V v67, Supp. Prop. S1.30 with the remainders realized at the running quartic

`pole_running_Q`: `pole_running` with the higher-order parts of step `n` realized by the fast block at the
cell quartic `Qd n` of that step (`QuarticData`, e.g. `QuarticData.running` in the fine window), through
`remaindersW_runningQ`.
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
  have hν : (2.19e-52 : ℝ) ≤ QEG.N.Principle.nuQEG := by unfold QEG.N.Principle.nuQEG; linarith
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


end QEG.PaperVN.PoleRunning
