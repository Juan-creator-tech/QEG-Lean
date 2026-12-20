# Audit of remaining hypotheses

This file records the systematic audit of the hypotheses that the formal statements still take.
It is regenerated as hypotheses are discharged.

## Method

A Lean metaprogram enumerates every theorem in the `QEG` namespace together with its
propositional binders (hypotheses). A theorem is *terminal* when no other declaration of the
repository uses it (comments excluded); a hypothesis of a non-terminal theorem is discharged by its
callers, so only the hypotheses of terminal theorems remain assumed. After removing auto-generated
declarations, instance arguments, cited propositions (`QEG.Cited.*`) and one-variable side
conditions (`0 < x`, `x ≠ 0`, …), 545 terminal theorems keep at least one hypothesis
(1197 hypotheses, audit of v1.86.0). They fall in four classes.

| Class | Meaning | Action |
|---|---|---|
| Chain | Theorems of `QEG.Principle.*Chains`: hypotheses are the physicality of the datum at a stage of the one substrate, or the generality of the storage form | none |
| Cited | Hypotheses that are classical theorems, listed in `CITED.md` | none |
| Domain | Hypotheses of a general mathematical statement (regularity, invertibility, symmetry, positivity, a definitional binding of a quantity derived elsewhere) | instantiate when the statement is a paper row |
| Input | A QEG-specific value, identification or estimate taken as a hypothesis instead of being derived | derive |

## Discharged

| Version | Hypothesis | Where | Now |
|---|---|---|---|
| 1.86.0 | `hYw : Y_ν = c w` | `neutral_descendant_hypercharge` | `Y_ν` is the weight of the phase action on the closure datum (`neutral_descendant_hypercharge_derived`) |
| 1.86.0 | `hfix`, path `γ` | `rotation_loop_null` | quaternion equivariance of `G_m` and path-component membership (`rotation_loop_null_Gm`) |
| 1.86.0 | `hcmp : E_cmp L = 𝒯L + C` | `tube_bounds` | `comparison_energy`, `tube_bounds_derived` |
| 1.86.0 | continuity of inversion (cited) | `schur_perturbation` | `schur_remainder_continuous` |
| 1.87.0 | `SphereTransitive` (transitivity of `SO(3)` on unit directions) | `unit_incidence_forced`, `qeg_unit_incidence`, `qeg_unit_quantum`, `later_papers_master`, `MoveStrength.unit_quantum` | proved (`sphere_transitive`, two Householder reflections); the hypothesis is removed from the master theorem |
| 1.87.0 | `hw`, `hYw` | `Principle.qeg_neutral_hypercharge` | weight of the phase action on the physical closure `T.A = 1` |
| 1.87.0 | first-order value `-1/5` | `node_impedance` | derived from the core characters (`FZinv_hasDerivAt`); `node_impedance_P2` uses only the reading rule (P2) |
| 1.87.0 | `Γ P_w = I/4`, `Γ P_{iw} = I/4` | `gluing_complex_line` | instantiated with the constructed gluing (`gluingMap_complex_line`) |
| 1.87.0 | remainder `ε = O(α³)` | `muon_ratio_series` | instantiated with the closed return `1 + α²/(1+3α)` (`muon_ratio_closed`) |
| 1.88.0 | `hlow`, `hup`, `hlim` (infimum bounds and limit) | `Recovery.infimum_gap` | `fixed_norm_gap`: fixed-norm infimum defined, competitor admissible, `recovery_cost`; only the Bogomolny bound (cited) remains |
| 1.88.0 | localized action, packing relation | `LambdaChain.lambda_identity` | derived from the carrier-ruler chart and the returned depth (`lambda_from_chart`) |
| 1.88.0 | the endpoint as a given root | `photon_endpoint`, `shadow_range` | roots supplied by `photon_outer_root` (`photon_endpoint_root`, `shadow_range_roots`) |
| 1.88.0 | `δ(G⁻¹) = -G⁻¹hG⁻¹`, Jacobi's formula (standard, assumed) | `raise_deriv` | proved (`hasDerivAt_inv_add`, `hasDerivAt_det_add`, `volume_variation`) |

## Queue (inputs still to derive)

| Item | Statement | Hypotheses |
|---|---|---|
| Carrier flow | `CouplingChains.qeg_carrier_flow`, `Gravity.Master.master_flow*` | flow recursion (linear order of the coupling map: engineering factor `2^{4-2r}` and tadpoles) and source bounds |
| Move strengths | `MoveStrength.strength_selected` | the four primitive values (characterization; values read elsewhere) |
| Charged sectors on the cube | `CubeGauss.sector_gap` | gauge invariance `G_v ψ₀ = 0` of the positive ground state |
| Fast Gaussian moments | `RelativeForm.*` | chi-square moments `Y_k` in `D = 42` |
