module

public import Mathlib
public import QEG.PaperVN.QuarticStep

/-!
# Paper V: the higher-order quartic remainder from the pair-block Feshbach chain

* `tail`, `dTail`, `rho`: the Feshbach chain terms with three or more insertions on the pair block
  (`QEG.N.Gravity.Ladder`), in the three channels and in the chart coordinates;
* `rho_bound`: every coordinate is at most `18 U ε²/(1 - ε)`, `ε = 16U𝔍` (`ladder_remainder`);
* `etaLad`, `etaLad_window`: at the carrier point (`U = 18γ₄`, `𝔍 = 7/512`) the relative bound is
  below `10⁻¹²⁰`;
* `master_flow_carrier_ladder`: the RG closure at the carrier point with the block step
  `Q(Λ') = Q(Λ) + zero-point shift + higher chain terms`; no Feshbach-norm hypothesis remains.
-/

open Finset

@[expose] public section

namespace QEG.PaperVN.LadderRemainder

open QEG.N.Gravity.QuarticBeta QEG.N.Gravity.Ladder QEG.N.Gravity.Shell

/-- One channel of the higher Feshbach terms on the pair block (three or more insertions). -/
noncomputable def tail (utt uts uss jtt jts jss : ℝ) (a b c d : Fin 6) : ℝ :=
  ∑' k : ℕ, (pairV utt uts uss * (-pairGV utt uts uss jtt jts jss) ^ (k + 1) *
    pairGV utt uts uss jtt jts jss) (a, b) (c, d)

/-- The higher-order part of the quartic block beta, in the three channels. -/
noncomputable def dTail (utt uts uss jtt jts jss : ℝ) (a b c d : Fin 6) : ℝ :=
  -(tail utt uts uss jtt jts jss a b c d + tail utt uts uss jtt jts jss a c b d +
    tail utt uts uss jtt jts jss a d b c)

/-- Chart coordinates of the higher-order part: `(δΛ₀₀₀₀/6, δΛ₀₀₁₁, δΛ₁₁₁₁/6)`. -/
noncomputable def rho (utt uts uss jtt jts jss : ℝ) : Fin 3 → ℝ :=
  ![dTail utt uts uss jtt jts jss 0 0 0 0 / 6, dTail utt uts uss jtt jts jss 0 0 1 1,
    dTail utt uts uss jtt jts jss 1 1 1 1 / 6]

/-- **Absolute bound of the higher-order part** (`ladder_remainder`): with quartics in `[0, U]` and
shell factors in `[0, 𝔍]`, every coordinate is at most `18 U ε²/(1 - ε)`, `ε = 16U𝔍`. -/
theorem rho_bound (utt uts uss jtt jts jss U J : ℝ) (h1 : 0 ≤ utt) (h2 : 0 ≤ uts)
    (h3 : 0 ≤ uss) (b1 : utt ≤ U) (b2 : uts ≤ U) (b3 : uss ≤ U) (j1 : 0 ≤ jtt) (j2 : 0 ≤ jts)
    (j3 : 0 ≤ jss) (k1 : jtt ≤ J) (k2 : jts ≤ J) (k3 : jss ≤ J) (hε : 16 * U * J < 1) (i : Fin 3) :
    |rho utt uts uss jtt jts jss i| ≤ 18 * U * (16 * U * J) ^ 2 / (1 - 16 * U * J) := by
  have hT := fun p q => (ladder_remainder utt uts uss jtt jts jss U J h1 h2 h3 b1 b2 b3 j1 j2 j3
    k1 k2 k3 hε p q).2
  set B := 6 * U * (16 * U * J) ^ 2 / (1 - 16 * U * J) with hB
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hT (0, 0) (0, 0))
  have htl : ∀ a b c d, |tail utt uts uss jtt jts jss a b c d| ≤ B := fun a b c d => hT (a, b) (c, d)
  have hD : ∀ a b c d, |dTail utt uts uss jtt jts jss a b c d| ≤ 3 * B := by
    intro a b c d
    unfold dTail
    rw [abs_neg]
    have := abs_add_le (tail utt uts uss jtt jts jss a b c d + tail utt uts uss jtt jts jss a c b d)
      (tail utt uts uss jtt jts jss a d b c)
    have := abs_add_le (tail utt uts uss jtt jts jss a b c d) (tail utt uts uss jtt jts jss a c b d)
    linarith [htl a b c d, htl a c b d, htl a d b c]
  have h18 : 3 * B ≤ 18 * U * (16 * U * J) ^ 2 / (1 - 16 * U * J) := by
    rw [hB]
    have hd : 0 < 1 - 16 * U * J := by linarith
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hd]
    have : 0 ≤ U * (16 * U * J) ^ 2 := mul_nonneg (le_trans h1 b1) (sq_nonneg _)
    nlinarith
  fin_cases i
  · simp only [rho, Fin.zero_eta, Matrix.cons_val_zero]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := hD 0 0 0 0
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  · simp only [rho, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (hD 0 0 1 1).trans h18
  · simp only [rho, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 6)]
    have := hD 1 1 1 1
    rw [div_le_iff₀ (by norm_num)]; nlinarith

/-- The relative bound of the higher-order part at the carrier point. -/
noncomputable def etaLad : ℝ :=
  648 * (16 * (18 * QEG.N.Principle.gammaQEG) * (7 / 512)) ^ 2 /
    (1 - 16 * (18 * QEG.N.Principle.gammaQEG) * (7 / 512))

theorem etaLad_window : 0 ≤ etaLad ∧ etaLad ≤ 1e-120 := by
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  have he : 16 * (18 * QEG.N.Principle.gammaQEG) * (7 / 512) ≤ 2.06e-95 := by nlinarith
  have he0 : 0 ≤ 16 * (18 * QEG.N.Principle.gammaQEG) * (7 / 512) := by nlinarith
  have hd : 0 < 1 - 16 * (18 * QEG.N.Principle.gammaQEG) * (7 / 512) := by linarith
  unfold etaLad
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hd]
  have h2 : (16 * (18 * QEG.N.Principle.gammaQEG) * (7 / 512)) ^ 2 ≤ (2.06e-95) ^ 2 :=
    pow_le_pow_left₀ he0 he 2
  nlinarith

end QEG.PaperVN.LadderRemainder

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep

/-- **The RG closure at the carrier point with the quartic step and its remainder derived**: one
block step changes the effective quartic potential by the second-order zero-point shift of the fast
modes (`zp`) plus the higher Feshbach terms of the pair block in the chart (`rho`, the chain terms
with three or more insertions of `QEG.N.Gravity.Ladder`); their relative bound `etaLad ≤ 10⁻¹²⁰`
follows from `ladder_remainder` with the shell majorant `7/512`, and the initial trace mass from the
pole condition (`trace_cell_mass`). -/
theorem master_flow_carrier_ladder
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hwin : ∀ n, -(1 / 2) ≤ y n ∧ -(1 / 2) ≤ yS n) (hr : ∀ n, |r n| ≤ 1)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (hzp : ∀ n X, 1 / 24 * Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X + zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
      1 / 24 * Qf (Lam
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 0)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 1)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 2)) X)
    (Kp : ℝ) (hKp0 : 0 ≤ Kp) (hKp : Kp ≤ 9.0001) (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
        QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0 ^ 2) := by
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hγ : 0 < γ := QEG.N.Principle.gammaQEG_pos
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  set ρ : Fin 3 → ℕ → ℝ := fun i n => rho (u 0 n) (u 1 n) (u 2 n)
    (QEG.N.Gravity.Shell.shell (μ n) (μ n)) (QEG.N.Gravity.Shell.shell (μ n) (μS n))
    (QEG.N.Gravity.Shell.shell (μS n) (μS n)) i with hρdef
  have hμ0 : 6.5e-52 ≤ μ 0 :=
    hy0 ▸ QEG.PaperVN.TraceCell.trace_cell_mass y yS r κ hκ hκ1 hwin hr hy hlim
  have hqstep := fun n => step_from_zero_point _ _ _ _ _ _ _ _ _ _ _ (hzp n)
  obtain ⟨η0, η1⟩ := etaLad_window
  have hε : 16 * (18 * γ) * (7 / 512) < 1 := by nlinarith
  have hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, |ρ i n| ≤ etaLad * u i n := by
    intro n hw i
    have hlo : ∀ j, γ ≤ u j 0 := fun j => by fin_cases j <;> simp [hu0, hu1, hu2] <;> linarith
    have hhi : ∀ j, u j 0 ≤ 9 * γ := fun j => by fin_cases j <;> simp [hu0, hu1, hu2] <;> linarith
    have hpos : ∀ j, 0 ≤ u j n := fun j => by linarith [(hw j).1, hlo j]
    have hup : ∀ j, u j n ≤ 18 * γ := fun j => by linarith [(hw j).2, hhi j]
    obtain ⟨τ0, τ1⟩ := hm n
    have hb := rho_bound (u 0 n) (u 1 n) (u 2 n) _ _ _ (18 * γ) (7 / 512) (hpos 0) (hpos 1)
      (hpos 2) (hup 0) (hup 1) (hup 2) (shell_nonneg _ _) (shell_nonneg _ _) (shell_nonneg _ _)
      (QEG.N.Gravity.Shell.shell_le_majorant τ0 τ0) (QEG.N.Gravity.Shell.shell_le_majorant τ0 τ1)
      (QEG.N.Gravity.Shell.shell_le_majorant τ1 τ1) hε i
    have hui : γ / 2 ≤ u i n := by linarith [(hw i).1, hlo i]
    have hd : 0 < 1 - 16 * (18 * γ) * (7 / 512) := by linarith
    calc |ρ i n| ≤ 18 * (18 * γ) * (16 * (18 * γ) * (7 / 512)) ^ 2 /
          (1 - 16 * (18 * γ) * (7 / 512)) := hb
      _ = etaLad * (γ / 2) := by unfold etaLad; rw [← hγdef]; field_simp; ring
      _ ≤ etaLad * u i n := mul_le_mul_of_nonneg_left hui η0
  exact master_flow_carrier_point u ρ etaLad η0 η1 hu0 hu1 hu2 κ hκ μ μS s hm hμ0 hρ hqstep Kp
    hKp0 hKp K hK0 hK Pn hP Y hsum hW hflowB hs R J rk hrk hJdef G hR C hC hG

end QEG.PaperVN.Blocking
