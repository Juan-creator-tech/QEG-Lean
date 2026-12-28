module

public import Mathlib
public import QEG.PaperIII.NeutralMath
public import QEG.N.Gravity.CarrierInputs
public import QEG.N.Gravity.LambdaChain
public import QEG.Unification.Chain.PhaseFast

/-!
# Neutral carrier constants of the renormalization flow (Paper V, Supplement S1)

The derived fine-structure return is the closed form `ainvN` of the phase line
(`QEG.Gravity.Alpha.alpha_window`, world-free), and every phase carrier of a single substrate
returns it (`returned_eq`, from `PhaseCarrier.phase_return` and `PhaseCarrier.z_eq`). The quartic
coupling of the cell is `λ = 1/(4π c⁵ S_ret²)` with `S_ret = log(1+√5)(1−7α²)` (Supp. Prop. on the
vacuum action-cell syzygies), `γ₄ = νλ` with `ν = 1/(2πc⁶)`, at the SI value of `c`. Copies of the
fast variance `vfast` and the trace tadpole `tadTrace` of the coupling map. No old-layer import.
-/

@[expose] public section

open Filter Topology Real

namespace QEG.N.Principle

/-- the primitive residue `z₀ = (1/16π)√(5/(12π))` -/
noncomputable def zN : ℝ := 1 / (16 * π) * √(5 / (12 * π))
noncomputable def epsN : ℝ := 4 * π ^ 2 * (1 - Real.exp (-zN))
noncomputable def qN : ℝ := 1 + 86 / 9 * ((3 / (2 - epsN) + 3 / (2 * (2 * √2 - epsN)) + 1 / (3 * (2 * √3 - epsN))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))
/-- the closed return `α⁻¹` of the phase line -/
noncomputable def ainvN : ℝ := 1 / zN - 1 + 2 * zN / (1 + zN * qN)
/-- the derived fine-structure coupling -/
noncomputable def alphaQEG : ℝ := 1 / ainvN

theorem ainvN_window : 137.035998 ≤ ainvN ∧ ainvN ≤ 137.036 ∧ 7.2973e-3 ≤ alphaQEG ∧ alphaQEG ≤ 7.2974e-3 :=
  QEG.Gravity.Alpha.alpha_window zN epsN qN ainvN rfl rfl rfl rfl

/-- **Every phase carrier of a single substrate returns `alphaQEG`.** -/
theorem returned_eq {𝒲 : QEG.PaperI.World} (h𝒲 : 𝒲.SingleSubstrate)
    (P : QEG.Unification.Chain.PhaseCarrier 𝒲) : P.returned = alphaQEG := by
  have h1 := P.phase_return h𝒲
  have hz := P.z_eq h𝒲
  have h2 : 1 / P.returned = ainvN := by
    rw [h1, hz]; unfold ainvN qN epsN zN QEG.Unification.Chain.bubbleR; ring_nf
  unfold alphaQEG; rw [← h2, one_div_one_div]

/-- the quartic coupling of the cell, `λ = 1/(4π c⁵ S_ret²)` -/
noncomputable def lambdaQEG : ℝ :=
  1 / (4 * Real.pi * (299792458 : ℝ) ^ 5 * Real.log (1 + √5) ^ 2 * (1 - 7 * alphaQEG ^ 2) ^ 2)

theorem lambdaQEG_window : 2.3844e-44 ≤ lambdaQEG ∧ lambdaQEG ≤ 2.3847e-44 := by
  obtain ⟨-, -, a1, a2⟩ := ainvN_window
  exact QEG.N.Gravity.LambdaChain.lambda_range alphaQEG (by linarith) (by linarith)

noncomputable def nuQEG : ℝ := QEG.N.Gravity.CarrierInputs.nu 299792458

/-- the quartic cell weight `γ₄ = νλ` -/
noncomputable def gammaQEG : ℝ := nuQEG * lambdaQEG

theorem gammaQEG_window : 5.227e-96 ≤ gammaQEG ∧ gammaQEG ≤ 5.228e-96 :=
  QEG.N.Gravity.CarrierInputs.gamma_range _ _ QEG.N.Gravity.CarrierInputs.nu_range.1
    QEG.N.Gravity.CarrierInputs.nu_range.2 lambdaQEG_window.1 lambdaQEG_window.2

theorem gammaQEG_pos : 0 < gammaQEG := by linarith [gammaQEG_window.1]
theorem lambdaQEG_pos : 0 < lambdaQEG := by linarith [lambdaQEG_window.1]

noncomputable def vfast (μ : ℝ) : ℝ := 1 / 16 * (3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ))

/-- The trace tadpole `3Θ + 18 v_τ` of the one-step coupling map, with `Θ = 3v_τ + 5κ_V v_S`
(Supp. Thm. `thm:qeguvcouplingmap`, `tadpoles`). -/
noncomputable def tadTrace (κ μτ μS : ℝ) : ℝ :=
  3 * (3 * vfast μτ + 5 * κ * vfast μS) + 18 * vfast μτ

theorem inv_sqrt_le {x : ℝ} (hx : 1 / 2 ≤ x) : 1 / √x ≤ √2 := by
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hx0), ← Real.sqrt_mul (by norm_num)]
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_le_sqrt (by linarith)

/-- **The fast variance is bounded on the window** `μ ≥ -1/2`: `0 ≤ 𝔳(μ) ≤ 7√2/16`. -/
theorem vfast_bounds {μ : ℝ} (hμ : -(1 / 2) ≤ μ) : 0 ≤ vfast μ ∧ vfast μ ≤ 7 * √2 / 16 := by
  have h1 := inv_sqrt_le (x := 1 + μ) (by linarith)
  have h2 := inv_sqrt_le (x := 2 + μ) (by linarith)
  have h3 := inv_sqrt_le (x := 3 + μ) (by linarith)
  have p1 : 0 ≤ 1 / √(1 + μ) := by positivity
  have p2 : 0 ≤ 1 / √(2 + μ) := by positivity
  have p3 : 0 ≤ 1 / √(3 + μ) := by positivity
  unfold vfast
  constructor
  · have : 0 ≤ 3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ) := by positivity
    positivity
  · have e : 3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ) =
        3 * (1 / √(1 + μ)) + 3 * (1 / √(2 + μ)) + 1 / √(3 + μ) := by ring
    rw [e]; nlinarith

/-- **The trace tadpole is bounded on the window**: for `0 ≤ κ_V ≤ K` and masses `≥ -1/2`,
`|3Θ + 18 v_τ| ≤ (27 + 15K)·7√2/16`. -/
theorem tadTrace_bound {κ K μτ μS : ℝ} (hκ : 0 ≤ κ) (hK : κ ≤ K) (hτ : -(1 / 2) ≤ μτ)
    (hS : -(1 / 2) ≤ μS) : |tadTrace κ μτ μS| ≤ (27 + 15 * K) * (7 * √2 / 16) := by
  obtain ⟨a0, a1⟩ := vfast_bounds hτ
  obtain ⟨b0, b1⟩ := vfast_bounds hS
  have hnn : 0 ≤ tadTrace κ μτ μS := by unfold tadTrace; positivity
  rw [abs_of_nonneg hnn]
  unfold tadTrace
  have hs : 0 ≤ 7 * √2 / 16 := by positivity
  nlinarith [mul_le_mul hK b1 b0 (by linarith)]


end QEG.N.Principle
