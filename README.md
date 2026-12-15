# Quantum-Elastic Geometry, Paper I — Lean 4 formalization

Lean 4 + Mathlib formalization of the derivation in the manuscript
*Quantum-Elastic Geometry: from a single background-free carrier to Lorentzian geometry and
quantum kinematics* (J. Moreno Borrallo).

## The postulate

A physical object is **generated**: a rule that uses nothing but the recorded data produces
it, so that relabelling the presentation of the data relabels the output; the data are finite
records of yes/no distinctions (`QEG/Readings.lean`: `LabelFree`, `Generated`, `Record`).

Every proposition, theorem and corollary of Sections 3–8 of the manuscript is proved from
this principle together with the data of each statement (the state or source considered).
No `axiom` is declared and there is no `sorry`: every theorem depends only on Lean's
foundational axioms `propext`, `Classical.choice` and `Quot.sound` (see `Certificate.lean`).

## Contents

- `QEG/` — the full development (54 modules); `QEG/Substrate.lean` states the conclusions
  of the paper with the generation principle and the determination by records as their
  only hypotheses on the substrate.
- `CORRESPONDENCE.md` — each statement of the manuscript and the Lean theorems that formalize it.
- `Certificate.lean` — `#print axioms` for every theorem.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` — the headline
  statements in the format of the [Palomar](https://palomar-registry.org/) registry: the
  pair grade as the minimal determined grade, the metric from the generation principle, the
  single pole, the persistent return existing exactly for `D = 4`, and the Newtonian static
  tail.

Cited and not formalized: the passage from modes to fields in Section 8 (Lee–Wald, Kay,
Fock space) and the uniqueness of the static solution vanishing at infinity (Liouville/Weyl).
The real continuum of increments is the manuscript's modelling; the uniqueness of the real
extension is proved.

## Build and check

```
lake exe cache get
lake build
lake env lean Certificate.lean
./scripts/verify-comparator.sh
```

## Licence and citation

Code under the Apache License 2.0 (`LICENSE`). Please cite the archived release
(`CITATION.cff`).
