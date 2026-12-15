# Quantum-Elastic Geometry, Papers I and II — Lean 4 formalization

Lean 4 + Mathlib formalization of the derivations in the manuscripts
*Quantum-Elastic Geometry: from a single background-free carrier to Lorentzian geometry and
quantum kinematics* (Paper I) and *Quantum-Elastic Geometry: Maxwell and Einstein dynamics
from the minimal closure of a single carrier* (Paper II), by J. Moreno Borrallo.

The postulate of Paper I is the only postulate of both: Paper II adds no physical
hypothesis.

## The postulate

A physical object is **generated**: a rule that uses nothing but the recorded data produces
it, so that relabelling the presentation of the data relabels the output; the data are finite
records of yes/no distinctions (`QEG/Readings.lean`: `LabelFree`, `Generated`, `Record`).

Every proposition, theorem and corollary of Sections 3–8 of the manuscript is proved from
this principle together with the data of each statement (the state or source considered).
No `axiom` is declared and there is no `sorry`: every theorem depends only on Lean's
foundational axioms `propext`, `Classical.choice` and `Quot.sound` (see `Certificate.lean`).

## Contents

- `QEG/` — the full development; `QEG/Substrate.lean` states the conclusions of Paper I
  with the generation principle and the determination by records as their only hypotheses
  on the substrate. `QEG/StaticReturn.lean` and `QEG/Frames.lean` add the static reflexive
  return, the local Lorentz and spatial frame groups and the conserved symplectic current
  of the long version of Paper I.
- `QEG/PaperII/` — Paper II, Sections 4–9: action line and metrological covariance;
  phase descent, Maxwell closure (`F²` and `E·B`), two radiative modes, Euler–Lagrange
  equations, conserved current and conserved phase stress; `Λ = 0`, the Einstein seed as
  Fierz–Pauli, linear Ricci curvature, one Hilbert source and geodesic free fall; the
  Heisenberg extension and one central action unit; the scalar channel (common cone,
  stability, Klein–Gordon, Schrödinger limit with error bound); the Riesz storage law and the
  exact quartic closure; the rank-one dimensional collapse; the regular locus.
- `CORRESPONDENCE.md` — each statement of the manuscript and the Lean theorems that formalize it.
- `Certificate.lean` — `#print axioms` for every theorem.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` — the headline
  statements of Paper I in the format of the [Palomar](https://palomar-registry.org/)
  registry: the pair grade as the minimal determined grade, the metric from the generation
  principle, the single pole, the persistent return existing exactly for `D = 4`, and the
  Newtonian static tail.
- `ChallengePaperII.lean`, `SolutionPaperII.lean`, `comparator_paperII.json` — fourteen
  headline statements of Paper II, checked in the same way
  (`./scripts/verify-comparator.sh comparator_paperII.json`).

Cited and not formalized: the passage from modes to fields (Lee–Wald, Kay, Fock space), the
uniqueness of the static solution vanishing at infinity (Liouville/Weyl), the global
principal `U(1)` bundle (formalized in local charts), Noether identities in integral form
(their local forms are proved), and the Ward–Deser and Lovelock theorems, which Paper II uses
as independent checks.
The real continuum of increments is the manuscript's modelling; the uniqueness of the real
extension is proved.

## Build and check

```
lake exe cache get
lake build
lake env lean Certificate.lean
./scripts/verify-comparator.sh
./scripts/verify-comparator.sh comparator_paperII.json
```

## Licence and citation

Code under the Apache License 2.0 (`LICENSE`). Please cite the archived release
(`CITATION.cff`).
