module

public import QEG.Unification.FieldEquations
public import QEG.Principle.AlphaChains

/-!
# The phase coupling is the fine-structure constant of the carrier ruler

The phase stiffness `Z_ph = ħ/(4πα)` of the gravity–electromagnetism paper carries the coupling
`α` of the charged return ruler of Paper IV (`alphaQEG = 1/alphaInvRet`, derived there and inside
the window `[7.2973e-3, 7.2974e-3]`). With that value the on-shell divergence of the phase stress
is the Lorentz force density with no further hypothesis on `α` (`action_lorentz_force_qeg`).
-/

@[expose] public section

namespace QEG.Unification

open MeasureTheory Matrix QEG.PaperII QEG.Unification.FP

local notation "X" => (Fin 4 → ℝ)

/-- **Lorentz force with the derived coupling.** -/
theorem action_lorentz_force_qeg {g : X → Fin 4 → Fin 4 → ℝ} (hg : LorentzField g)
    {a : Fin 4 → X → ℝ} (ha : ∀ μ, ContDiff ℝ 2 (a μ)) {ħ c : ℝ} (𝔧 : Fin 4 → X → ℝ)
    (hs : ContDiff ℝ 1 (sqrtDet g)) (hWc : ∀ μ ν, ContDiff ℝ 1 (fun y => invMet g y μ ν))
    (h𝔧 : ∀ ν, Continuous (𝔧 ν))
    (hEL : ∀ φ : Fin 4 → X → ℝ, (∀ ν, ContDiff ℝ (⊤ : ℕ∞) (φ ν)) → (∀ ν, HasCompactSupport (φ ν)) →
      deriv (vDeltaS (curvedC (sqrtDet g) (fun i j y => invMet g y i j))
        (fun ν y => 4 * Real.pi * QEG.Principle.alphaQEG * 𝔧 ν y) a φ) 0 = 0) (x : X) (ν : Fin 4) :
    c * (ħ / (4 * Real.pi * QEG.Principle.alphaQEG)) * (∑ μ, dd (Td g a μ ν) μ x -
        ∑ μ, ∑ l, chris (invMet g x) (dgAt g x) l μ ν * Td g a μ l x) =
      c * ħ * ∑ ρ, 𝔧 ρ x * curv a ν ρ x :=
  action_lorentz_force hg ha QEG.Principle.alphaQEG_ne_zero 𝔧 hs hWc h𝔧 hEL x ν

end QEG.Unification
