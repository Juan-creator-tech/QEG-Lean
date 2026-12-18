module

public import Mathlib

/-!
# Paper IV: one energy for all state classes

Proposition `prop:qegIVoneactionmanyphysicalstates`. A configuration is stationary in its class
when the derivative of the single energy vanishes on the admissible variations of the class
(`StationaryIn`). Under a common rescaling `E ↦ cE`, `c ≠ 0`, the stationary configurations of
every class are unchanged (`stationary_rescale`) and so are the ratios of stationary values
(`ratio_rescale`).
-/

@[expose] public section

namespace QEG.PaperIV.OneEnergy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Stationarity of the single energy within a state class: its derivative vanishes on the
admissible variations `V` of the class (boundary, winding, holonomy and spectral data fixed). -/
def StationaryIn (E : X → ℝ) (V : Set X) (x : X) : Prop :=
  DifferentiableAt ℝ E x ∧ ∀ v ∈ V, fderiv ℝ E x v = 0

/-- **One energy for all state classes** (Prop. `prop:qegIVoneactionmanyphysicalstates`): under a
common positive rescaling `E ↦ cE` the stationary configurations of every class are unchanged. -/
theorem stationary_rescale (E : X → ℝ) (V : Set X) (x : X) {c : ℝ} (hc : c ≠ 0) :
    StationaryIn (fun y => c * E y) V x ↔ StationaryIn E V x := by
  constructor
  · rintro ⟨hd, hv⟩
    have hE : DifferentiableAt ℝ E x := by
      have := hd.const_mul c⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hc] using this
    refine ⟨hE, fun v hvV => ?_⟩
    have := hv v hvV
    rw [fderiv_const_mul hE] at this
    simpa [hc] using this
  · rintro ⟨hd, hv⟩
    refine ⟨hd.const_mul c, fun v hvV => ?_⟩
    rw [fderiv_const_mul hd]
    simp [hv v hvV]

/-- The ratios of stationary values are unchanged by a common rescaling. -/
theorem ratio_rescale (a b c : ℝ) (hc : c ≠ 0) : (c * a) / (c * b) = a / b :=
  mul_div_mul_left a b hc

end QEG.PaperIV.OneEnergy
