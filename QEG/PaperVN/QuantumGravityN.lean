module

public import Mathlib

/-!
# Paper V, Proposition 12.18: values and the degree step

The identities are `cell_quantum_coupling`, `edge_energy_bound`, `defect_scale`
(`PaperV/DarkSector`). Here:

* `degree_forces_cell`: if every configuration with all timelike lines within the angle `π/4`
  of that of `G_*` has degree zero (its interpolation takes values in a ball of `ℝP³`, which is
  contractible; CITED: homotopy invariance of the degree), a configuration of nonzero degree has a
  cell at angle at least `π/4`;
* `kappa_value`: `κ_g² = 2/c⁴ ∈ (2.475, 2.477)·10⁻³⁴` in the SI chart;
* `defect_value`: `E_*/κ_g² = 20.819 GeV · c⁴/2 ∈ (8.40, 8.42)·10³⁴` GeV.
-/

@[expose] public section

namespace QEG.PaperVN.QuantumGravity

theorem degree_forces_cell {Config Cell : Type*} (deg : Config → ℤ) (angle : Config → Cell → ℝ)
    (hdeg : ∀ X, (∀ c, angle X c < Real.pi / 4) → deg X = 0) (X : Config) (hX : deg X ≠ 0) :
    ∃ c, Real.pi / 4 ≤ angle X c := by
  by_contra h
  simp only [not_exists, not_le] at h
  exact hX (hdeg X h)

theorem kappa_value : 2.475e-34 < (2 : ℝ) / 299792458 ^ 4 ∧ (2 : ℝ) / 299792458 ^ 4 < 2.477e-34 := by
  constructor <;> norm_num

theorem defect_value : 8.40e34 < (20.819 : ℝ) / (2 / 299792458 ^ 4) ∧
    (20.819 : ℝ) / (2 / 299792458 ^ 4) < 8.42e34 := by
  constructor <;> norm_num

end QEG.PaperVN.QuantumGravity
