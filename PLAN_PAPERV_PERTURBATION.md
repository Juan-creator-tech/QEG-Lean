# Paper V: perturbation module of the fast block (decided by Juan, 24/12/2026)

Goal: derive in Lean, without citing perturbation estimates, the two bounds of row V-rem of `AUDIT_CJP.md`
(the size `|r_A| < 3.1·10⁻⁹⁰` and the mass derivatives `≤ 2.5·10⁻⁸⁹`) and remove the premise `Continuation.est`,
without changing any statement downstream (`Remainders`, `pole_orbit_exists_unique`, the CJP rows).

1. `PaperV/GroundPerturbation` (done, batch 18): gapped ground state of a symmetric operator, positive perturbation;
   energy window `e₀ ≤ E ≤ e₀ + ⟨V⟩`, closeness `(Δ − ⟨V⟩)‖φ‖ ≤ ‖VΩ₀‖`. Purely algebraic, no continuity.
2. Second-order formula for the retained-coordinate family `H(X)`: from the eigenvalue equation of an analytic
   family (analyticity of an isolated eigenvalue: Kato, the only standard citation), `E₀″ = ⟨Ω,H″Ω⟩ − 2⟨H′Ω, R H′Ω⟩`.
3. The second-order estimate `γ|r| ≤ (16‖H′Ω₀‖² + 8‖H″Ω₀‖‖VΩ₀‖)/Δ₂` from 1–2 (replaces the cited row 78).
4. Mass derivatives on the real domain (route B): Hellmann–Feynman in the mass and the derivative of the formula
   of step 2, with the normal-ordered mass operator relatively bounded by the excitation energy. Check that the
   constant is `≤ 2.5·10⁻⁸⁹`; if not, route A (complex masses) with the same machinery.
5. Realization on the polynomial × Gaussian space of the fast oscillators (extending `PaperI/FockDerived`): the gap of
   the quadratic block (least frequency), the positivity of the quartic, and the Gaussian moments (Isserlis derived
   instead of cited).

Estimate: four to six batches.

## Status (24/12/2026, evening)

- Steps 1–3 done (`GroundPerturbation`, `QGRemainderDressed`): the size of the remainder is derived; Paper V's text is
  correct (its Gaussian norms bound the dressed ones by Hargé).
- Step 4a done: the mixed third-order formula `∂_μE₂ = 2⟨Ωμ,BΩ⟩ + 4⟨Ωμ,(A−E₁)Ω₁⟩ + 2⟨Ω₁,(N−Eμ)Ω₁⟩`
  (`Taylor2`, `mixed_third_order`).
- Step 4b–c pending: with `∂_μ⟨B⟩₀ = 2⟨Ω₀μ,BΩ₀⟩`, `γ∂_μr = 2[⟨Ωμ,BΩ⟩ − ⟨Ω₀μ,BΩ₀⟩] + T₂ + T₃`. `T₂`, `T₃` are of order
  `γ²` by form bounds of the multiplication operators `A` (cubic, dominated by `V` and `H₀`) and `N` (quadratic,
  dominated by `H₀ − e₀`). The first bracket is of order `γ` term by term and of order `γ²` only after the cancellation
  between dressed and Gaussian vacua; it needs `‖(H − E)φ‖ ≤ ‖VΩ₀‖ + (E − e₀)` (algebraic) and an operator relative bound
  of `N` and `B` with respect to `H`, i.e. the integration-by-parts (IMS) identity of the Schrödinger realization.
  So step 5 (realization, with the standard identities cited) comes before finishing step 4.

## Downstream check (24/12/2026)

`pole_orbit_exists_unique` has no consumer in the repo other than `QGRemainderLip`; its conclusion is what the CJP rows
use (`a₀`). Its proof uses the Lipschitz bound of the remainders only through the total constant `5.4 + L ≤ 5.5` of the
clamped sources. `QGPoleExistW`: `RemaindersW` (Lipschitz `1/10`), `Remainders.toW`, and `pole_orbit_exists_unique_W`
with the same conclusion word for word. So route B only needs `|∂_μ r| ≤ 1/10`, and no statement downstream changes.

Route B with this tolerance: with relative bounds of the multiplication operators `N, B, A` (and `H₀`, `V`) with
respect to `H` (integration by parts, cited), the three terms of `γ∂_μ r` are bounded through `‖(H−E)Ωμ‖ = ‖(N−Eμ)Ω‖`,
`‖(H−E)Ω₁‖ = ‖(A−E₁)Ω‖`, `‖(H−E)(Ω−Ω₀)‖ ≤ ‖VΩ₀‖ + (E−e₀)` and Hargé; the first term after writing
`Ωμ − Ω₀μ` through `(H−E)(Ωμ − Ω₀μ) = −(N−Eμ)(Ω−Ω₀) + (Eμ − N̄₀)Ω₀ − (V − E + e₀)Ω₀μ`.

## Step 4b (24/12/2026, night)

`mass_derivative` (abstract, derived): `|∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩|` bounded by an explicit expression in the norms
`‖AΩ‖, ‖BΩ‖, ‖(N−N̄)Ω‖, ‖(N−N̄)Ω₀‖, ‖VΩ₀μ‖, ‖Ω−Ω₀‖, ‖(H−E)(Ω−Ω₀)‖, |Eμ−N̄|, |Eμ|, E−e₀`, the gaps and the relative
bounds of `N, B` (and of `A` on `Ω₁`) with respect to `H − E`; every term is of order `γ²` or `γ` times a small
relative constant, far below the tolerance `γ/10`. Remaining: the relative bounds (Schrödinger realization,
integration by parts cited) and `‖VΩ₀μ‖` (explicit Gaussian computation), then the numerical instantiation and
`RemaindersW` from its sources.

## Step 5a (24/12/2026, night)

`PaperV/FastRealization`: abstract Schrödinger realization (multiplication operators, monotone in norm; harmonic
oscillator bound and integration by parts cited) and the derived relative bounds `H0_rel`, `V_rel`, `mul_rel`.
Open point found: the constants of these bounds contain the zero-point energy of the block, which grows with the
trace mass (the stiff trace modes); the Lipschitz bound must hold for all trace masses `≥ −1/4`. Needed: a version of
the oscillator bound and of the relative bounds measured from the zero point, mode by mode (stiff modes contribute
`1/ω_j`, which decreases), so that the constants are uniform in the trace mass.

## Step 5b (24/12/2026, evening): uniformity in the trace mass solved

The zero-point problem of step 5a is removed by working with **form** bounds measured from the ground energy instead
of operator relative bounds.

* `PaperV/FastForm`: `FormRealization` (multiplications linear in `f`; weighted Cauchy–Schwarz; oscillator bound
  `⟨ψ, Ysq ψ⟩ ≤ c_Y⟨ψ,(H₀ − e₀)ψ⟩ + s_Y‖ψ‖²`, `c_Y = 2/ω_min²`, `s_Y = Σ_j 1/ω_j`, mode by mode, cited). Derived:
  `gapped_shift_nonneg`, `form_nonneg`, and `form_dom`: every multiplication with `|f| ≤ αYsq + βV0` obeys
  `|⟨φ,fχ⟩| ≤ √(a h(φ) + b‖φ‖²)√(a h(χ) + b‖χ‖²)`, `h = ⟨·,(H − E)·⟩`, `a = αc_Y + β`, `b = aδE + αs_Y`.
  With `ω_min² ≥ 3/4` for every mass of the flow domain the constants are uniform.
* `PaperV/FastDomination`: `massT_dom`, `massS_dom` (`|N| ≤ ½Ysq`), `V0_nonneg`, `H1_dom`
  (`|H1| ≤ 9γ/(2√8t) Ysq + 2t/√8 V0` for every `t > 0`; with `t ~ √γ` both constants are of order `√γ`).
* `PaperV/MassDerivativeForm`: `mass_derivative_form`, the bound of `|∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩|` from the form bounds of
  `N`, `V`, `A`; the quadratic forms of `Ωμ`, `Ω₁`, `Ω₀μ`, `Ω − Ω₀` and of `Ωμ − Ω₀μ` are bounded through the Taylor
  equations (`quad_solve`), so no zero-point energy enters. Its Gaussian inputs are `‖BΩ₀μ‖` and `⟨Ω₀μ,VΩ₀μ⟩`
  (moments of degree at most eight, the same per-cell moments as `CellData`); `‖VΩ₀μ‖` (degree twelve) is no longer
  needed.

Remaining for V-rem: the point structure at given masses (realization identities `‖fΩ‖² = ∫f² dQ`, explicit
`Ω₀μ = ρΩ₀`, Hargé for `N²`), the numerical instantiation `≤ γ/10`, the mass family (Kato) with the mean value
theorem, and `RemaindersW` from its sources.

### Independent review of steps 4a–5b (24/12/2026): APPROVED

Notes for the assembly step (none changes what is published):
* `δE`, `KV`, `ε`, `η` must come as linked lemmas (`ground_energy_window`, Gaussian moments, `ground_closeness`),
  not as undischarged hypotheses;
* `c_Y`, `s_Y` derived from the carrier frequencies (a lemma, not free numbers);
* `y` must be the fast part (mean over the cells removed, `Σ_c y_c = 0`, 42 fast coordinates as in Paper V SUPP
  l. 2486 «the six fast spatial components»): then `massT = ½Σ_c y_{c0}²` is exactly `∂H_fast/∂μ_τ`. The point
  structure will state the realization on the fast part.

## Step 5c (24/12/2026, evening): the bound at one point, derived

* `mass_derivative_form` now takes the asymmetric bound of the quartic, `|⟨φ,Vχ⟩| ≤ √(h(φ) + δE‖φ‖²)√⟨χ,Vχ⟩`
  (`FastForm.form_V`), which keeps the factor `γ` of `V` on the free vector (the symmetric form bound would put the
  `O(1)` quantity `⟨Ω₀μ,(H₀ − e₀)Ω₀μ⟩` in its place).
* `QGRemainderMassNum.mass_lip_numeric`: the bound of `mass_derivative_form` is `≤ γ/10` once every input has its size
  (all terms of order `γ²` or `γ^{3/2}`).
* `QGRemainderMass.mass_lip_point`: `|∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩| ≤ γ/10` at one point of the flow domain, every input
  derived: `‖VΩ₀‖ ≤ 220γ` (moments), `δE ≤ 260γ` (`ground_energy_window`), `‖Ω − Ω₀‖ ≤ 440γ` (`ground_closeness` and
  positivity), `‖(H − E)(Ω − Ω₀)‖ ≤ 520γ`, `‖AΩ‖ ≤ 160γ`, `‖BΩ‖ ≤ 81γ`, `‖NΩ‖, ‖NΩ₀‖ ≤ 12` (Hargé and moments),
  `|Eμ − N̄| ≤ 11000γ`, `‖BΩ₀μ‖ ≤ 1500γ`, `⟨Ω₀μ,VΩ₀μ⟩ ≤ 4·10⁵γ` (moments of degree ≤ 8 with `Ω₀μ = ρΩ₀`), and the form
  constants (`form_dom`, `form_V`, `H1_dom` with `t = √γ`, `c_Y = 2/(1+m)`, `s_Y = 42/√(1+m)`). Cited inputs: the
  realization identities and moments (as in `remainder_dressed`), Hargé, Brascamp–Lieb, the oscillator bound,
  positivity of ground states and the explicit mass derivative of the Gaussian vacuum (CITED.md).

Remaining for V-rem: the mass family (Kato: along each mass the Taylor data of `Taylor2` are the derivatives of the
analytic ground energy, and `∂_μ⟨Ω₀,BΩ₀⟩ = 2⟨Ω₀μ,BΩ₀⟩`), the mean value theorem on the convex flow domain, and
`RemaindersW` from its sources (size: `remainder_dressed`; Lipschitz: `mass_lip_point`), then V-rem and V-pole via
`pole_orbit_exists_unique_W`.

## Step 6 (24/12/2026, evening): the remainders from their sources, slope derived

`QGRemainderSources`: `FastPointData γ r D` (the inputs of `remainder_dressed` and `mass_lip_point` at one point,
with `γr = E₂ − ⟨Ω₀,BΩ₀⟩` and `γD = ∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩`; the mass operator is `massT` or `massS`, whose dominance,
convexity of the square and parity are proved), `size` (`|r| ≤ 3.1·10⁻⁹⁰`), `slope` (`|D| ≤ 1/10`); `LineSources`
(Kato: along each mass `r` has derivative `D`; cited), `LineSources.lip` (mean value theorem on the convex domain),
`remaindersW_of_sources` (`RemaindersW` with no estimate as premise) and `pole_orbit_from_sources` (the conclusion of
`pole_orbit_exists_unique_W`, word for word that of `pole_orbit_exists_unique`). Proposed: V-rem F and V-pole
pointing to `pole_orbit_from_sources`, after the independent review. `Continuation.est` is no longer needed.

## Step 6b (24/12/2026): the reviewer's objections 1–2 closed

* Moments: per-cell moments enter as upper bounds `≤ c_k v^k` (the trace and shear components have different
  variances; `v` the largest), in `remainder_dressed`, `mass_lip_point` and `FastPointData`.
* Gaps: `freq_floor_flow` (every fast frequency `≥ √(1+m)` for masses `≥ m ≥ −1/4`), `V0_convex`, `flow_dressed_gap`
  (dressed gap `≥ √(1+m)` from `FastGapBL.fast_gap`: ground-state representation, FKP, Brascamp–Lieb, cited);
  `FastPointData.gap`, `free_gap`, `cY_le`, `sY_le` derived; `Δ′`, `hgap`, `hΔm`, `hΔm'` are no longer fields.
* Hargé: `flowVacuum` (Gaussian vacuum at the masses, a definition), `HargeComparison` (the cited theorem, with its
  hypotheses), `harge_cells`; `FastPointData.hHarge` derived from `harge`, the FKP density `hFKPQ` and `V0_convex`.

Objection 3 (the text's `2.5·10⁻⁸⁹` vs the derived `1/10`): only `g_n′ ≥ 2` uses it; a one-sentence replacement of
the complex-mass argument by the real one is proposed to Juan (PROPUESTA in the Paper V folder).

## Step 7 (24/12/2026, evening): the iteration with its Paper V inputs

* `QGPoleOrbit.shear_unique_W`: uniqueness of the shear orbit with remainder Lipschitz `1/10` (Paper V v64).
* `QGIteration.carrier_iteration_window`: the iteration with the gap asked only on the scale window (all the proof
  uses), which removes the circularity gap ↔ window; `carrier_iteration_gap`: the gap of every step from
  `carrier_gap_window` (`Δ_n = 1`); `carrier_iteration_derived`: also the fast data (`fast_data`) and the vacuum moment
  (`fast_moment_vacuum`) discharged; the cell value through `|a₀ − 1| ≤ 10⁻⁴⁰` (`cell_values`) and the initial storage
  through `hray` (`hray_of_storage`). Rows 369–509: notes updated; status pending review.

### Review of step 7 (24/12/2026): window-conditioning approved; rows 312–509 not yet F

To do, per row: (a) tie the masses of the gap to the flow (`mτ n = μ n`, shear mass `0`) — row 312 and all users of
`Δ_n`; (b) define `h4 n` as the storage of step `n` and derive `hpt` (369, 443); (c) apply Rayleigh–Ritz to the step-`n`
Hamiltonian with the Gaussian vacuum at the step's masses (`flowVacuum`) instead of `hvar` (369, 443, 449); (d) check
that `GenCoeff.value` is defined from the step resolvent, not only bounded (449, 459, 471); (e) the tadpole `ht` as the
Gaussian mean of the step (459, 509); (f) instantiate `J` with `engineering_factor`/`engineering_diag` (374, 501, 509);
(g) prove the integrabilities for the Gaussian and the polynomials; (h) `N ≤ 10⁸⁵` from `drift_window` (501).
Closest: 312 (a) and 374 (f).

### Step 7b (24/12/2026): items (a), (b), (c), (f) of the review

* (a) the fast frequencies of the gap are those of the carrier, `fastFreq (3νa₀) (ν·0)` (CJP Supplement l. 130: the
  fast block `H_f` is fixed, only the storage runs with the step; the running `μ_n` is the retained trace mass);
* (b) `QGFastEmbed`: `fastEmb` (fast modes → cell coordinates, Walsh), `fastEmb_N` (isometry), `stepStorage`,
  `stepStorage_le` (pointwise bound on the window, from `H4V_upper`); `hpt`, `hi4` now asked only on the window;
* (c) Rayleigh–Ritz applied: `hRR` (least value on unit states) and `hΩfH` (energy of the Gaussian vacuum);
* (f) `engJ` (engineering factors `2⁴/2^{2r_k}`, `r_k ≥ 3`) with `engJ_norm` (`‖J‖ ≤ 1/4`).
Remaining: (d) the generated coefficients as the actual Feshbach chains of the step, (e) the tadpole law, (g)
integrabilities, (h) the range `N ≤ 10⁸⁵` (scope of the statement).

### Step 7c (24/12/2026): the carrier shear weight

The fifth review noted that CJP Supplement l. 130 writes `b_sh = 1`, the record weight. The decision of 24/12 (12:52,
commit 9443eae) stands: the carrier block has the carrier pole weight `b = 0` (`carrier_weights`), so `Δ_f = 1`;
the cell value `b₀` of Paper V belongs to the coefficient flow of the cosmological representative and is not an
input of CJP. A detour through `b₀` (commits ed04ec9, f835a26) was reverted. The only text point left is the word
`b_sh = 1` → `b_sh = 0` in l. 130, proposed to the author.

### Step 8 (24/12/2026): Lemmas S-coeff and S-dressed (d), (e) instantiated

`QGStepChains`: factors `Fac`, `facF`, pointwise domination `factor_dom`, `vf`; Gaussian sixth moment
(`moment_three_le`, `fast_moment6_vacuum`); dressed moments by Hargé (`dressed_moment`); step realization `StepReal`
(`factor_form`, `mean_sq_le`, `end_sq`); interior factor `interior_lin`, `form_lin_bound`; chains `chainR` in the text's
form and their factorization `StepReal.factor`, `chain_factor`; `StepSkeleton`, `StepReal.toGen`, `toGen_value`.
`QGIteration`: the generated coefficients are asked only in the window. `QGIterationChains.carrier_iteration_chains`:
the iteration with the coefficients built from the step.
