module

public import Mathlib

/-!
# Paper V, Theorem 8.1: frequency form of the Planck density (neutral, Mathlib only)

`planck_nu`: with `ω = 2πν` and `h = 2πħ`, the angular density `ħω³/(π²c³)` times `dω/dν = 2π` is
`8πhν³/c³` (Eq. v53plancknu); the Bose factor `1/(e^{ħω/k_BT} − 1)` becomes `1/(e^{hν/k_BT} − 1)`.
-/

@[expose] public section

open Real

namespace QEG.PaperV.PhenomenologyN

theorem planck_nu {ħ c k T ν : ℝ} (hc : c ≠ 0) :
    2 * π * (ħ * (2 * π * ν) ^ 3 / (π ^ 2 * c ^ 3)) = 8 * π * (2 * π * ħ) * ν ^ 3 / c ^ 3 ∧
      ħ * (2 * π * ν) / (k * T) = (2 * π * ħ) * ν / (k * T) := by
  have := pi_pos.ne'
  refine ⟨?_, by ring⟩
  field_simp; ring

end QEG.PaperV.PhenomenologyN
