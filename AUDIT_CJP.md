# Audit of «Quantum–Elastic Geometry: quantum gravity from one carrier» (CJP v29) against the Lean chain

Status codes as in `AUDIT_GRAV_EM.md`: **F** faithful and derived (each hypothesis an earlier theorem, a cited standard
result in `CITED.md`, a supposition or definition of the statement, or an exclusion with the text's argument);
**P** partial (the Lean statement exists but some hypothesis is a datum or the link to the postulate is missing);
**H** hypothesis of the text not in Lean; **N** not formalized; **T** definition or standard theory.

Inventory of 24/12/2026, first independent review (batch 1: kinematics; α linked). Row numbers are lines of `QEG_QuantumGravity_v29.tex`.

**Structural finding.** The module `QEG.Gravity` was written as a self-contained layer (its challenge files import
only Mathlib, Section 9 of the paper). Its kinematic theorems take an arbitrary Weyl system, arbitrary `G`, `c`, `ρ`; its
flow chain starts from `QEG.Principle` (the earlier principle of generation, `QEG.Generation`), not from
`World.SingleSubstrate`. The inputs at the carrier point enter as: `α = 1/PaperIV.alphaInvRet` (a closed form, not the
return `A.returned` derived in `Unification.Chain.PhaseFast`); `ν = 1/(2πc⁶)` with `c = 299792458` (an SI number);
`a₀ ≥ 1 − 10⁻⁴⁰` and the initial quartics `(9, 6, 1)γ₄` as hypotheses; the carrier–Einstein symplectic identity as a
cited previous result, now derivable from the G&E chain (`carrier_form`, `joint_family_form`).

| Row | Statement | Lean | Status | Notes |
|---|---|---|---|---|
| 69 | Previous (Paper I): quadratic comparison, Lorentzian `G`, one massless pole, Fierz–Pauli symbol, TT plane | Paper I chain (`AUDIT_PAPER_I.md`) | P | to link from the postulate (Paper I is closed) |
| 73 | Previous: `𝕂 = κ 𝕂̂`, one modulus inherited by blocks and Schur complements | — | P | to locate in Paper I / G&E (`static_modulus`) |
| 77 | Previous: Weyl system of the returns, `ħ ≠ 0`, equal characters give equal `ħ` | `internal_return_of_world` (Paper I), `PaperII.hbar_unique` | P | to link |
| 86 | Previous (Paper II): minimal closure EH + Maxwell, `ζ = c³/(16πG)`, Fierz–Pauli second variation | G&E master (`gravity_electromagnetism`, `newton_coefficient`) | P | G&E closed; to link |
| 108 | Prop. Divergence of the symplectic current | `symplectic_divergence`, `symplectic_conserved` (`Gravity/SymplecticCurrent`) | F | standard; exact identity for `C²` fields |
| 122 | Cor. Conservation of the graviton current, surface independence (Stokes) | `cfp_symm`, `fp_symplectic_conserved` (`Gravity/SymplecticCurrent`); `Cfp`, `fp_density`, `linearized_einstein_iff` (`Unification/LinearizedEinstein`); `waveFlow_preserves` (`QGKinematics`) | F | `Cfp` is the Fierz–Pauli action whose field equations are the linearized Einstein equations; Stokes cited; on the carrier waves the free flow preserves the form |
| 135 | Thm. Carrier–Einstein symplectic identity | `symplectic_identity` (`QGKinematics`), from `carrier_form` and `newton_coeff` | F | on the tensor block the flux is `√\|G\| (k·G⁻¹m) s ζ ⟨T₂x, T₂y⟩`, `ζ = c_l³/(16πG_N)`; it descends modulo `Origins` (zero-charge diffeomorphisms), its only null directions; closure and surface independence: row 122 and CITED (Crnković–Witten, Lee–Wald); finite families of waves (`Waves κ`), the analytic completion cited from Paper I |
| 160 | Prop. One action element for the tensor block | `repRestrict`, `restrict_chi`, `strainSector`, `tensor_one_hbar` (`QGKinematics`), from `carrier_quantum` | F | `ħ ≠ 0` from the postulate; equal characters give equal `ħ` (`hbar_unique`); finite families of waves, the analytic completion cited from Paper I |
| 175 | Thm. Quantum evolution = classical symplectic flow on the labels | `repTransport`, `tensor_evolution`, `waveRot`, `waveFlow`, `waveFlow_preserves`, `tensor_evolution_fp`, `heis_labels`, `modeLabels_deriv`, `modeChart`, `waveRot_modeLabels` (`QGKinematics`) | F | `S_t` the free flow of the waves, which preserves the form; the Heisenberg derivative acts on the labels as the classical generator and the classical flow of the labels solves it (checked on the generators, as the text); the chart `(b₁, −b₂/ω)` identifies the free flow of the waves with the flow of the labels and carries the form to `−ω` times the canonical one |
| 184 | Eq. one mode: Heisenberg equations, expectation values | `heis_q`, `heis_p`, `expectation_classical` (`CoherentModes`) | F | standard |
| 191 | Cor. Quanta, waves and metric are three regimes of one sector | `symplectic_identity`, `tensor_one_hbar`, `tensor_evolution_fp`, `expectation_classical`; nonlinear completion `gravity_electromagnetism` (G&E) | F | common phase space, action element and dynamics (135, 160, 175) |
| 202 | `ℓ_QG² = ħ/(16πζ) = ħG/c³`, unit invariance | `qg_length` (`QGKinematics`), with `newton_fixed` | F | `G_N > 0` derived; chart of the reference length (G&E 221) |
| 218 | Aperture `ℓ_ap`; finite representatives (Papers III, V) | — | H | |
| 220 | Previous (Paper V): finite causal cell complexes, well-posed kinematics, Einstein branch | — | H | |
| 226 | `H₂ = ½(pᵀp + qᵀKq)`, `K` the Hessian, `M` | definitions | T | |
| 242 | Prop. Unitary finite-resolution dynamics | `finite_evolution_group`, `finite_evolution_unitary`, `real_symmetric_hermitian` | F | standard |
| 255 | `H = H₂ + H₄`, `H₄ = c₄𝒬² ≥ 0`, common core | — | P | `c₄ > 0` and `𝒬` to link (Paper II quartic) |
| 260 | `H` self-adjoint, bounded below; unitary group (Kato, Stone) | cited | T | check CITED rows |
| 266 | Lemma. Locality of the Hamiltonian | `ad_iter_mem`, `local_of_sum` | F | standard |
| 287 | Eq. `lrfinite` | `linear_locality`, `linear_locality_support` (`LinearLocality`) | F | `‖σ‖ ≤ 1` is a normalization |
| 294 | Lieb–Robinson bound (cited) | `Foundations.LiebRobinson` | T | check CITED |
| 312 | Retained vacuum: ground state `ψ₀` of `H_f'`, unique and positive; no other choice admissible | `PaperV.CubeBlock.ground_state_even` | P | depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 321 | Gap `Q(H₀ − z)Q ≥ Δ_b Q` (log-concavity, cited Brascamp–Lieb) | `FastGapBL.fast_gap`, `poincare_from_bl`; `PaperV.FastGap.fast_frequency_floor` | P | depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; Brascamp–Lieb cited; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 333 | Prop. Blocking keeps the pole | `blocking_det`, `blocking_pole_iff`, `blocking_kernel` | F | standard |
| 350 | Prop. Generated operators are quasilocal | `resolvent_series`, `generated_term_bound` | F | standard |
| 369 | `η_b < 10⁻¹⁹` at the carrier point | `eta_derived`, `eta_carrier` | P | depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 374 | `ρ_b = b⁻²`, `‖J‖ ≤ ¼` | `engineering_factor`, `engineering_diag` | P | depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit (canonical units of the step); hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 385 | Thm. Determination | `determination`, `determination_sup` (`IterationPaper`) | F | mathematical theorem; hypotheses those of the statement |
| 398 | Effective action `Γ_{k_n}` and remainder (Paper V, Thm. 14.17) | — | H | |
| 420 | Thm. Canonical trajectory, `r⋆₀ = 0` from the exclusion of higher derivatives | `GradeTwoForm`, `irrelevant_initial_zero`, `canonical_from_carrier`, `carrier_irrelevant_zero` (`QGCanonical`), from `grade_two`, `JointCarrier.regular`, `JointCarrier.refine_sq`; `canonical_trajectory` | F | the irrelevant coordinates vanish on the grade-two forms (definition, Eq. `rdef`); the primitive response is one (G&E `grade_two`), so `r⋆₀ = 0` is derived; «relevant and marginal data fixed by `α_ret` and `S_pack`»: row 495 (α linked, `S_pack` with Paper V) |
| 436 | Parity-even blocked action; six-derivative sector one invariant (Goroff–Sagnotti) | `ParityChain`, `ParityDerived` | P | Ward identities and spatial inversion preserved by each Feshbach step: Paper V; Goroff–Sagnotti in CITED |
| 443 | `Δ_f = 1`, `ε_w < 2·10⁻²⁵` | `CarrierPoint`, `RetainedWindow` | P | depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 449 | `β_n = 𝒦_q κ⁺ Y₃/√8`, `𝒦_q = 9`, `β_n ≤ B_n` | `betaQEG`, `beta_le_BN` | P | depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 459 | One-step relations, `C_g = 385` | `carrier_iteration_generated` (`Principle/GravityChainsDerived`), `carrier_iteration_coeff`, `GenCoeff.bound` | P | hypotheses still entering: initial storage `γ₄(3τ²+|S|²)²`, gap `Δ_n ≥ 1 − 10⁻²⁰`, fast frequencies `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, moment `Y₂ ≤ 43/2`, `a₀` (depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit); the variational bound and the reduction of cumulants to chains (`GenCoeff`) are cited standard results |
| 471 | Small-cell condition and window | `carrier_iteration` (derived there from the inputs) | P | inputs: depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 480 | Thm. Uniform iteration | `uniform_iteration` (`IterationPaper`) | F | «Under the one-step relations…»: supposition of the statement; the rows that derive them (459, 471) are separate |
| 495 | Inputs: `α_ret`, `S_pack = log(1+√5)`, `ν = 1/(2πc⁶)`, `λ_{i,0} = (9,6,1)γ₄`; values of `μ₀, γ₄, B₀, β₀` | `alphaQEG`, `gammaQEG`, `nuQEG`, `BzeroQEG`, `betaQEG`, `LambdaChain`, `PackingDepth`; `alphaInvRet_eq_return`, `alphaQEG_eq_returned` (`QGInputs`); `PaperV.vacuum_cell_syzygies` | P | α is now the return derived from the postulate; `c = 299792458` is the SI chart (T); ν depends on Paper III Prop. S3.3 and Paper V, and the length of the carrier-ruler chart must be the reference length of G&E (one SI chart); `a₀`, `(9,6,1)` from Paper V |
| 501 | `δ < 5.3·10⁻⁸⁸`, `χ < 1.4·10⁻¹¹⁶`, window ≥ 143 steps | `drift_window` | P | inputs: depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 509 | Eq. `carrierstability` | `carrier_iteration` | P | inputs: depends on Paper V (finite carrier of fixed connectivity, fast block of 2³ cells), to close with its audit; hypotheses of Paper V: initial storage `γ₄(3τ²+|S|²)²`, `Δ_n ≥ 1 − 10⁻²⁰`, `s_j ≤ 3`, `e_j ≤ 6·10⁻⁵⁰`, `Y₂ ≤ 43/2`, `a₀ ≥ 1 − 10⁻⁴⁰`; cited: Rayleigh–Ritz, linked-cluster reduction (CITED) |
| 530 | No additional propagating modes | one primitive pole (Paper I `tensor_pole_master`, G&E clause 7), `blocking_pole_iff` | P | no pole of the operators with `2m ≥ 4` below the gap uses the gap (row 321, Paper V) |
| 536a | `Λ = 8πG_Nρ_vac/c⁴`; only the trace channel feeds `Λ` | `vacuum_channel`, `rotation_invariant_scalar` (`Gravity/Consequences`); `einstein_iff` (G&E) with `G = newtonG` | F | a stress proportional to the metric is pure trace; the source `−ρ_vac g` in the Einstein equations of the joint action |
| 536b | No other density of the carrier contributes; value of `ρ_vac` | — | P | Paper V |
| 549 | Long-distance potential (Donoghue, cited) | — | T | |
| 556 | `c_T = c`; gravitational and electromagnetic waves on one metric | `tensor_pole_master` (Paper I), G&E master clause 7 (radiative content of both sectors exactly at the null momenta of `flatG`), `blocking_pole_iff`, `tensor_speed` | F | the dispersion beyond `ω = ck` through `ℰ_n`: Paper V (note) |
| 567 | Section 9: 251 statements, challenge files import only Mathlib | — | H | describes the isolated layer `QEG.Gravity`; to be rewritten on the postulate as Section 8 of G&E, with Juan's approval |

Supplement: lemmas S-dressed, S-coeff, the bound `B_N` (Eq. SBn), Section S-iteration, Section S-parity and the list of
cited results: rows to add in the next pass.
