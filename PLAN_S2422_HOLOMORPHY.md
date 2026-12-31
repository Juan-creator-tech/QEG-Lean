# Plan: holomorphic dependence of the block-step chart remainder (row S 2422, `coupled_orbit` hypotheses `hH`, `hremF`)

Status 31/12/2026. Radii of `remainder_lip`/`coupled_orbit`: `1e20·γ²` (quartic coordinates), `1e20·γ` (masses).

## Done
- `FastComplexUN`: vertex `V(a+ib)`, `Re V ≥ −1.2e6 γ` (|Im u| ≤ γ/4).
- `FastStdN`: standard Gaussian space, unitary `Ustd`, uniqueness of the Hermite basis, `bStd_eq` (one basis for all masses).
- `FastComplexSN`: vertex at complex amplitudes `vertS`, global `Re V ≥ −1e7 γ` (|β| ≤ δα, δ ≤ 1e-5).
- `FastComplexVacN`: `vacS_L2` (‖V|0⟩‖² bound with factor (1+δ)^7 + 11520δ).
- `FastComplexChiN`: `raises_vertS`, `vertexS_on_four` (χ bound with factor (1+δ)^4 κ^4).
- `FastComplexREN`: `REc` (complex frequencies): numerical range, norm, `REc_sub`, `REc_ofReal`.
- `FastComplexFreqN`: `omegaC`, `kappa` (principal branch), `|arg a| ≤ |Im a|/Re a`, `Re ω ≥ √Re a (1 − arg²/8)`,
  `|Im κ| ≤ (|arg|/2) Re κ`, `|κ| ≤ 1`, real values.

## Remaining
1. Representation at a real reference mass μ₀: complex parameters p = (u, μ) with |Im u| ≤ 1e20γ², |μ − μ₀| ≤ R
   (R ≈ 1e21γ); amplitudes κ_j = kappa(a_j(μ))·(σ_j(Re μ)/σ_j(μ₀)) [real ratio ≈ 1], frequencies omegaC(a_j(μ)).
2. Cited `FeshbachFamilyP` (Kato, holomorphic family of type (A)/(B) in several variables, Feshbach–Schur,
   variational principle): per representation μ₀, for p in the region: G(p,z,E) with numerical range (input
   `re_vertS_lower`, derived), first resolvent identity, second identity with χ (multiplication by conj V),
   joint analyticity of (w, s) ↦ T(update x j w, s·X) along the fixed point, variational identification at real p.
3. Sphere data at complex p (a from `vacS_L2`, b from `vertexS_on_four`, R_E/R₀ from `REc`), `remainder_le` ⇒ sphere
   bound of r ⇒ Cauchy ⇒ |F| ≤ B; analyticity of w ↦ cc4(r(w,·)) from joint analyticity.
4. F(p) := value in the representation μ₀ = Re μ. Representation independence at complex p by the identity theorem in
   ONE variable along the coordinate line (two representations agree on the real segment, where both equal the
   canonical real value: T = Vexp − Egs, Egs transported by `bStd_eq`).
5. `Blk` canonical: u − ρ, ρ = chart coordinates of the quartic part of T (canonical by step 4); `hreal` from
   `step_exists`; `hremF` by construction; then `coupled_orbit` hypotheses closed.

## Estado 31/12 19:20
Hecho: constante 1e7γ en StepRealization; caja de coupled_orbit en 0.7..1.1·src; FastParamN (familia a parámetros complejos y cita FeshbachFamilyP, hueco libre 0.86); remainder_sphere; FastParamVacN (vacP_L2, vacP_bounds); FastParamRemN (slice_deriv_analytic, coeff_analytic, coeff4_rad, FP, FP_analytic, EfixP_spec, conj_vertS, psiP_rep, REP_eq).
Hecho también: sphereP (|r| ≤ 3.3e15γ³ a p complejo; resuelto el atasco haciendo opacas REP, psiP, etc. en ese lema).
Hecho también: FP_bound (|F_i(p)| ≤ 192·K/0.9⁴ en U; con K = 3.3e15γ³ da ≤ 9.7e17γ³ < 1e19γ³).
Después: dominio U (discos alrededor de la caja), hipótesis de κ/ω/u en U, Blk/hreal/hremF y cierre de coupled_orbit.

## Estado 31/12 noche
Hecho: FastParamSetN (conjunto abierto UP, masas de referencia por debajo de la caja: frecuencias, amplitudes, cota del vértice y momento del vacío) y FastParamChartN.chart_discs: la hipótesis hH de coupled_orbit derivada (holomorfía en discos 1e20γ²/1e20γ alrededor de la caja y cota 1e19γ³) a partir de la familia citada FeshbachFamilyP.
Hecho (1/1/2027): hreal y hremF (FastParamRealN, FastParamStepN) y cierre CoupledClosedN.coupled_orbit_closed. Queda hrLip.
Hecho (1/1/2027, madrugada): hrLip (FastPoleRemN.coupled_orbit_poles). Falta: RemaindersW de los restos concretos (instanciar FastPointDataQ en el bloque rápido concreto).

## hrLip (empezado 1/1/2027)
Paper (S1.30, «Higher-order parts»): γ₄ r_{A,n} = E₀'' − ⟨0|H''|0⟩ a lo largo de la dirección retenida unitaria (traza o cizalla), con la cuártica del paso n.
Plan:
1. Conjunto UQ con masas de referencia −0.2505 (cubre InDom: μτ ≥ −1/4, |μS| ≤ 1/4); allí 𝔳 ≤ 0.4, frecuencias ≥ 0.86, amplitudes, vértice, momento del vacío ≤ 4e3γ. Hecho el paso previo: feshbach_fixed' / EfixP_spec' para vectores ≤ 1e-80.
2. rPole A p := −(1/γ)·∂²ₛ T(p, s e_A)|₀ (holomorfo en p, coeff_analytic k=2); en puntos reales es E₀'' − ⟨0|H''|0⟩ (E₀ = v0 − T, v0'' = ⟨0|H''|0⟩).
3. Cota |rPole| ≤ 2·1.67·(4e3γ)²/(0.81γ) en UQ ⇒ Lipschitz en las cuárticas (discos 1e20γ²) ⇒ en los factores, constante ≪ 1 (u = x·src).
4. rT x n a b := rPole τ (u(clamp x n), a, b); hrLip por Cauchy coordenada a coordenada; hrW de la cita LineSourcesQ para esta función concreta (como en pole_running_Q).
5. Cerrar coupled_orbit_closed sin rT/hrW/hrLip abstractos.
