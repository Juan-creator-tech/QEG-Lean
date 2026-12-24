module

public import QEG.Unification.Chain.PhaseFast
public import QEG.Principle.AlphaChains

/-!
# Quantum gravity from one carrier: the fine-structure input of the carrier point is the derived return

**Starting points**: `PhaseCarrier.phase_return`, `PhaseCarrier.z_eq` (`PhaseFast`, from the postulate); the closed
form `PaperIV.alphaInvRet` used by the flow chain (`QEG.Principle.alphaQEG`, `gammaQEG`).

* `alphaInvRet_eq_return`: for every phase carrier of the world, `PaperIV.alphaInvRet = 1/α_ret`; so
  `alphaQEG = A.returned` (`alphaQEG_eq_returned`): the coupling that the carrier point reads is the return derived
  from the postulate, not an input.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Real QEG.PaperI

/-- the history load of the closed form is `4π²(1 − e^{−z})` -/
theorem load_integral (z : ℝ) : (∫ t in (0 : ℝ)..1, 4 * π ^ 2 * z * Real.exp (-z * t)) = 4 * π ^ 2 * (1 - Real.exp (-z)) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [intervalIntegral.integral_const_mul]
    have h2 : (∫ t in (0 : ℝ)..1, Real.exp (-z * t)) = (Real.exp (-z) - 1) / (-z) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) (neg_ne_zero.2 hz), integral_exp]
      simp; field_simp
    rw [h2]; field_simp; ring

/-- the primitive coupling of the closed form is the storage seed of the phase carrier -/
theorem alphaPrim_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) : QEG.Principle.alphaPrim = A.z := by
  rw [A.z_eq h𝒲, QEG.Principle.alphaPrim, QEG.Principle.KZ, QEG.Principle.storageScalar_eq]
  have hπ := Real.pi_pos
  have h1 : √(12 * π / 5) * √(5 / (12 * π)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]; field_simp; simp
  have h2 : √(12 * π / 5) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h1' : √(π * 12 / 5) * √(5 / (π * 12)) = 1 := by rw [mul_comm π 12]; exact h1
  field_simp
  linear_combination (-16) * h1'

/-- **The fine-structure input of the carrier point is the derived return**: `PaperIV.alphaInvRet = 1/α_ret` for
every phase carrier of the world. -/
theorem alphaInvRet_eq_return {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) :
    QEG.PaperIV.alphaInvRet = 1 / A.returned := by
  rw [A.phase_return h𝒲, QEG.PaperIV.alphaInvRet]
  simp only
  rw [alphaPrim_eq h𝒲 A, load_integral, QEG.Principle.cayley_moment_eq, bubbleR]

theorem alphaQEG_eq_returned {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) :
    QEG.Principle.alphaQEG = A.returned := by
  rw [QEG.Principle.alphaQEG, alphaInvRet_eq_return h𝒲 A, one_div_one_div]

end QEG.Unification.Chain
