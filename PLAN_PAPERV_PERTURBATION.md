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
