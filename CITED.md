# Cited classical theorems

Standard results that QEG uses but does not re-prove are written in Lean as precise
propositions (`Prop`), each with its reference. A QEG theorem that needs one takes it as an
explicit hypothesis, so `#print axioms` stays at `propext`, `Classical.choice` and `Quot.sound`
and the dependence is visible in the statement. Lean proves the applicability: that the QEG object
satisfies the hypotheses of the classical theorem, and the consequences of applying it. The chain
to the principle of Paper I is kept: for instance the critical coupling of the charged plane is
derived from Paper I's static reflexive return (`critical_from_static_return`), then turned into
the normalized Abelian–Higgs model by an exact rescaling (`energy_scale`), on which the cited
theorems are applied.

| Proposition (Lean) | Classical statement | Reference | Used in |
|---|---|---|---|
| `QEG.Cited.JaffeTaubesFlux` | Smooth finite-energy configurations of the critical Abelian–Higgs model have integral flux `2πn` and vanishing boundary current | Jaffe–Taubes, *Vortices and Monopoles* (1980), Ch. III | `Vortex.CriticalData.bogomolny_bound`, `critical_vortex`, `flux_constant_path` |
| `QEG.Cited.TaubesVortices` | For every divisor there is a smooth finite-energy solution of the Bogomolny equations, unique up to gauge | Taubes, CMP 72 (1980); Jaffe–Taubes, Thm. III.1.1 | `Vortex.CriticalData.critical_vortex` |
| `QEG.Cited.TaubesEquivalence` | Finite-energy critical points at critical coupling solve the Bogomolny equations | Taubes, CMP 75 (1980) | `Vortex.CriticalData.critical_points_bogomolny` |
| `QEG.Cited.WeinbergIndex` | The gauge-fixed linearized Bogomolny system at an `n`-vortex has `2n` zero modes | E. Weinberg, Phys. Rev. D 19 (1979) 3008 | `Vortex.CriticalData.zero_modes_dim` |

Proved in the same module without citation: the field-level Bogomolny identity, the bound
`T ≥ π|n|` with its equality case, charge conjugation, the second variation
`T(F + tH) = T(F) + t²/2‖LH‖² + O(t³)` at a Bogomolny solution with `‖LH‖² ≥ 0`, the
intertwining of `D*D` and `DD*`, and the constancy of the flux along paths.
