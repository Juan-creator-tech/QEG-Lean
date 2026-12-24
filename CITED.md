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
| `QEG.Cited.WeinbergIndex` | The gauge-fixed linearized Bogomolny system at an `n`-vortex has `2n` zero modes | E. Weinberg, Phys. Rev. D 19 (1979) 3008 | `Vortex.CriticalData.zero_modes_dim`, `translation_modes_span` |
| `QEG.Cited.JaffeTaubesSubunit` | Smooth finite-energy Bogomolny solutions with nonzero flux have `|Φ| < 1` everywhere | Jaffe–Taubes, Thm. III.8.1 (maximum principle) | `PaperIV.VortexEnergy.norm_below` |
| `QEG.PaperIV.ChargedFactors.SphereTransitive` | `SO(3)` acts transitively on the unit sphere of `ℝ³` | proved in Lean (`sphere_transitive`); kept as a named proposition | `PaperIV.ChargedFactors.unit_incidence_forced`, `PaperV.MoveStrength.unit_quantum`, `Unification.RayCircle.one_circle_rays` |
| `QEG.Principle.WeylFFT4` | Weyl's first fundamental theorem for `SO⁺(1,3)`, rank four: every invariant linear function is a combination of the complete contractions with the metric and `ε` | H. Weyl, *The Classical Groups* (1939), Ch. II | `Principle.frame_linear_curvature`, `einstein_maxwell_selected` |
| Poincaré lemma | On a contractible region every closed form is exact | e.g. Spivak, *Calculus on Manifolds*, Thm. 4-11 | `Unification.closed_form_curvature` (the primitive `b` is its hypothesis) |
| Cohn–Kumar universal optimality | a sharp spherical code minimizes every completely monotone pair energy | Cohn–Kumar 2007 | `PaperV.Icosahedron` (three distances and `5`-design are proved) |
| Implicit-function theorem (Banach spaces) | a `C¹` map with boundedly invertible partial derivative has a local `C¹` solution branch | Dieudonné, *Foundations of Modern Analysis*, 10.2.1 | `PaperIV.EnergyReduction` (the Schur and bordered eliminations are proved algebraically) |
| Stiefel–Whitney classes of `ℝP²` and Pin criteria | `w(TℝP²) = (1 + a)³`, Whitney product formula, `Pin^±` exist iff `w₂ (+ w₁²) = 0`, torsor under `H¹(·; ℤ₂)` | Milnor–Stasheff; Kirby–Taylor 1990 | `PaperIV.TripletClasses` (the ring computation in `ℤ₂[a]/(a³)` is proved) |
| Jacobi's formula | `d det M = det M · Tr(M⁻¹dM)` | standard | `PaperIV.GaugeAlgebra.axial_phase_zero` (entered as the hypothesis on `d/dt det M_q`) |
| Sokhotski–Plemelj and Lumer–Phillips | boundary value `Im(λ − (ω+i0)²)⁻¹ = πδ(λ − ω²)`; a densely defined dissipative operator with `Ran(λ − A)` full generates a contraction semigroup | Pazy 1983, §1.4 | `PaperIV.ThermalChannel` (the Ohmic quotient and the energy identity are proved) |
| Heat-kernel coefficient and homotopy groups | flat-space `a₄ ⊃ (4π)⁻² tr_R F²/12`; `π₁(ℝP²) = ℤ₂`, `π₂(ℝP²) = ℤ`, `π₃(ℝP³) = ℤ` | Vassilevich 2003; Hatcher | `PaperIV.WallAndSectors`, `PaperIV.DirectorPlane` (the coefficients, the plane actions and the character values are proved) |
| Line bundles, Peter–Weyl | complex line bundles are classified by `c₁`; a real plane bundle has a metric complex structure iff orientable; Peter–Weyl basis of `L²(K^E)` | Hatcher, *Vector Bundles and K-Theory*, Prop. 3.10; Kogut–Susskind 1975 | `PaperIV.LineIdentification`, `PaperIV.LatticeAndVortex` |
| `QEG.PaperI.Cited.EqualVariationDivergence` | two smooth finite-jet densities on a finite-dimensional space with the same first variation (Haar measure) on a bounded convex chart differ by a total divergence (exactness of the variational bicomplex) | Olver, *Applications of Lie Groups to Differential Equations*, 2nd ed., Thm 4.7; Anderson, *The Variational Bicomplex* | `PaperI.representative_difference` (Paper I, l. 2031) |
| Weinless uniqueness | for a strongly continuous symplectic group with positive energy and no invariant vectors, the positive compatible complex structure (the quasi-free ground state) is unique | Weinless, J. Funct. Anal. 4 (1969) 350; Kay, J. Math. Phys. 20 (1979) 1712 | Paper I, Supplement l. 774 (finite families: `J_unique`, `kay_unique`, `return_differences_dense`) |
| Chernoff product formula, core version | contraction updates `F(τ)` with `F(0) = 1` and `F'(0) = A` on a core of the generator of a contraction `C₀`-semigroup give `F(t/n)ⁿ → e^{tA}` strongly | Chernoff, J. Funct. Anal. 2 (1968) 238; Engel–Nagel, Thm. III.5.2 | Paper I, Supplement l. 588 (bounded case: `evolution_from_updates`) |
| Weyl operators and metaplectic representation | the Schrödinger CCR extend to the unitary Weyl system on `L²(ℝⁿ)`; symplectic maps are implemented up to a phase | Folland, *Harmonic Analysis in Phase Space*, Ch. 1, 4 | Paper I, l. 4143 (`symplectic_implemented`, `schrodinger_ccr`, `weyl_system_unique`) |
| Completeness of the Hermite functions | the oscillator eigenfunctions form an orthonormal basis of `L²(ℝ)` | Reed–Simon I, §IX; Folland, Ch. 1.7 | Paper I, l. 4282 (`one_mode_spectrum`, `full_turn_on_spectrum`) |
| Fock space and number basis | the symmetric Fock space with CCR ladder operators; the number states form an orthonormal basis | Bratteli–Robinson II, §5.2.1; Reed–Simon II, §X.7 | Paper I, l. 4346 (`tt_fock_relations`, `schrodinger_tt_fock`) |
| Kay one-particle uniqueness | for a classical linear system with positive energy the one-particle structure is unique up to unitary equivalence; the energy completion is the one-particle space | Kay, J. Math. Phys. 20 (1979); Kay–Wald, Phys. Rep. 207 (1991) §3 | Paper I, l. 4429 (`energy_eq_omega`, `energy_pos`, `field_J`, `kay_unique`) |
| GNS of the quasi-free state | a quasi-free state with covariance `1` has GNS representation the Fock representation, with cyclic vacuum, and a positive dynamics is implemented by second quantization | Bratteli–Robinson II, Thms. 5.2.16, 5.2.28 | Paper I, l. 4504 (`is_vacuum`, `is_fock`, `fock_state`) |
| Second quantization | a unitary of the one-particle space lifts functorially to `Γ(U)` on Fock space, intertwining the Fock representations | Reed–Simon II, §X.7; Bratteli–Robinson II, §5.2.1 | Paper I, l. 4549 (`dilation_covariance_field`) |
| Eigenprojection continuity; `π₃(ℝP³)` | the eigenprojection of a simple eigenvalue depends continuously on the operator; `π₃(ℝP³) ≅ ℤ` | Kato, *Perturbation Theory*, Thm. II.5.1; Hatcher, *Algebraic Topology*, Prop. 4.1 | Paper I, Supplement l. 307 (`deformation_retraction`, `flat_eq_iff`) |
| Covering spaces | a connected, locally path-connected, semilocally simply connected space has a universal cover; a closed one-form pulls back to an exact one, and deck transformations act on its primitive by the period homomorphism | Hatcher, *Algebraic Topology*, §1.3 | Paper I, l. 1875 (the periods are the circulations, zero: `closed_history_circulation`, `single_valued_action`) |
| Spin connection | on an oriented Riemannian or Lorentzian manifold with a spin structure the Levi-Civita connection lifts uniquely to a connection on the spinor bundle, compatible with Clifford multiplication | Lawson–Michelsohn, *Spin Geometry*, Thm. II.4.14 | Paper I, Supplement l. 652 (`spin_implements`, `gamma_independent`, `spin_lift_faithful`) |
| Groenewold–van Hove | no quantization of all polynomial observables on `ℝ²ⁿ` intertwines Poisson brackets with commutators beyond quadratic order | Groenewold, Physica 12 (1946); van Hove (1951); Gotay, J. Nonlinear Sci. (1999) | Paper I, Supplement remark l. 818 (stated, not used in a proof) |
| Potential theory and spectral theory | Thomson's theorem on the ball; Sturm–Liouville oscillation and Weyl–Titchmarsh; Callias–Weinberg index of the vortex; KLMN and Friedrichs realizations | Landkof; Reed–Simon II; Weinberg 1981 | Paper IV rows 3602, 4918, 5904; Paper V rows 1691 |
| Homotopy, symplectic reduction and field theory | loop groups of `Map_*(S³,S³)`; tubular retraction; Marsden–Weinstein reduction; Ward–Takahashi `Z₁ = Z₂`; multipole expansion; small-loop holonomy and Regge expansion; Einstein–Boltzmann hierarchy | Whitehead; Marsden–Ratiu 1999; Peskin–Schroeder; Bardeen 1980, Ma–Bertschinger 1995 | Paper IV rows 4999–5539, 5718, 8479, SUPP 2737, 3297, 3325; Paper V rows 2094, 2109, 3767, 6415, 5411 |
| `QEG.Cited.JaffeTaubesDecay` | Bogomolny solutions approach the vacuum with every rate `1 - ε` | Jaffe–Taubes, Thm. III.8.1 | `Vortex.CriticalData.vortex_decay` |
| `QEG.Cited.LiebRobinson` | `‖[τ_t^Λ(a), b]‖ ≤ 2‖a‖‖b‖|X| e^{-μ(d(X,Y) - (2J/μ)|t|)}` for uniformly quasilocal interactions | Lieb–Robinson, CMP 28 (1972); Nachtergaele–Ogata–Sims, J. Stat. Phys. 124 (2006), Thm. 2.1 | `PaperV.uniform_causal_locality` |
| `QEG.Cited.ThermodynamicLimit` | The finite-region dynamics converge to a strongly continuous group of `*`-automorphisms | Bratteli–Robinson II, Thm. 6.2.11; Nachtergaele–Ogata–Sims 2006, Thm. 3.1 | `PaperV.thermodynamic_real_time_limit` |
| `QEG.Cited.Friedrichs` | A densely defined symmetric operator bounded below has a self-adjoint extension with the same bound | Kato, Thm. VI.2.11; Reed–Simon II, Thm. X.23 | `PaperV.fixed_connectivity_selfadjoint` |
| `QEG.Cited.BoundedPerturbation` | Self-adjoint plus bounded self-adjoint is self-adjoint on the same domain | Kato, Thm. V.4.3 | `PaperV.lorentzian_evolution` |
| `QEG.Cited.Stone` | A self-adjoint operator generates a unique strongly continuous unitary group | Reed–Simon I, Thms. VIII.7–8 | `PaperV.lorentzian_evolution` |
| `QEG.Cited.PerronFrobeniusGround` | A real symmetric operator with nonpositive connecting hoppings has a simple, strictly positive ground state | Reed–Simon IV, Thm. XIII.43; Glimm–Jaffe, *Quantum Physics*, Thm. 3.3.2 | `PaperV.CubeBlock.ground_state_even` |
| Null Lagrangians and the divergence theorem | the part of `A^{μν}_{ab}∂_μσ^a∂_νσ^b` antisymmetric in `(μν)` and `(ab)` is a total divergence; the weak form of a piecewise Dirichlet functional is equivalent to the bulk equations with the interface jump conditions and the total Gauss law | Olver, *Applications of Lie Groups to Differential Equations*, §4.1; Evans, *PDE*, §8.1 | `PaperIV.Partials.null_cone_proportional`, `gauss_variational` (rows 2645, 3497) |
| Stokes and divergence theorems; obstruction and characteristic classes | `∮_∂Σ a = ∫_Σ da` in any dimension; flat `U(1)` bundles correspond to `Hom(π₁, U(1))`; `SO(3)/O(2) ≅ ℝP²`; a `U(2)` lift exists iff `W₃ = βw₂ = 0`, with `c₁(L) ≡ w₂ (mod 2)` | Bott–Tu, *Differential Forms in Algebraic Topology*; Milnor–Stasheff; Lawson–Michelsohn, App. D | Paper IV rows 3243, 4974, 5112, 6592, 8976 |
| Noether's theorem and moment maps | a gauge-invariant action has on-shell conserved current `∂_μ j^μ = 0` (vector Ward identity); a Hamiltonian group action has a conserved moment map | Peskin–Schroeder, §2.2, §7.4; Marsden–Ratiu 1999 | Paper IV rows 5686, 8585 |
| Lichnerowicz formula | `𝒟² = ∇*∇ + R/4` for the Dirac operator of a spin connection | Lawson–Michelsohn, Thm. II.8.8 | Paper IV row 5564 |
| KMS condition of the Rindler wedge and the Clausius relation | the restriction of the Minkowski vacuum to a Rindler wedge is KMS at `ϑ_U` (Bisognano–Wichmann); `δQ = T dS` on local Rindler horizons with area entropy gives Einstein's equations | Bisognano–Wichmann 1976; Jacobson, PRL 75 (1995) 1260 | Paper IV rows 9972, 10046 |
| Einstein tensor of a static spherically symmetric metric | for `f = 1 − 2Gm(r)/(c²r)`: `8πGρ/c² = 2Gm'/(c²r²)`, `p_r = −ρc²`, `p_t = −c²m''/(8πr)`; curvature components `f''/2`, `f'/(2r)`, `(1 − f)/r²` | Morris–Thorne 1988; Dymnikova 1992 | Paper IV row 10303 (`regular_stresses`, `regular_curvature_bounded`) |
| Fredholm property and index stability | an elliptic operator whose symbol is invertible at infinity is Fredholm (Callias); the index of a gapped family is locally constant; essential spectrum by Weyl/Kato | Callias, CMP 62 (1978); Kato, *Perturbation Theory*, IV.5 | Paper IV SUPP rows 2356, 2439; row 4454 |
| Spectral theorem, distributional traces, Levi-Civita metricity | spectral measure of a self-adjoint operator; traces of `H¹` functions on a hypersurface; a metric connection lifted to tensors is metric | Reed–Simon I, §VII; Evans, §5.5; Kobayashi–Nomizu I | Paper IV SUPP rows 2487, 2598, 3634 |
| Reynolds transport and interpolation of finite-energy configurations | `d/dt ∫_{Σ_t} γ_t dA_t = ∫_Σ (γ̇ + γ div_Σ V) dA`; a smooth finite-energy interpolation between a vortex tube and degree-`n` data on a sphere exists (existence of the end caps only; their energy is derived in `comparison_energy`) | Gurtin, *An Introduction to Continuum Mechanics*, §16; Jaffe–Taubes, Ch. V | Paper IV rows 2510, 6654 (continuity of inversion for SUPP 2842 is now derived: `schur_remainder_continuous`) |
| Gleason–Mackey; tight designs; icosahedral stabilizers | a state on the projection lattice of a Hilbert space of dimension ≥ 3 is a density operator; a tight spherical `5`-design of `12` points is the icosahedron, unique up to `O(3)`; the stabilizer of an icosahedral vertex is `C₅` | Gleason 1957; Delsarte–Goethals–Seidel 1977; Coxeter, *Regular Polytopes* | Paper V rows 2245, 6954, 7028 |
| Unbounded operators: compact resolvent, direct sums, Dyson series, cyclic representations | a self-adjoint operator bounded below with compact form domain embedding has compact resolvent; the direct sum of self-adjoint operators is self-adjoint; the Dyson series converges for bounded perturbations; a stationary state gives a cyclic representation with a self-adjoint generator (Stone) | Reed–Simon I–II, §VIII, §X.12, §X.69; Bratteli–Robinson I, §2.3 | Paper V rows 3609, 3667, 5591 |
| Sturm–Picone comparison, Landau levels, dimensional regularization | positivity of a Bessel-type kernel by Sturm–Picone; the spectrum `ħω_c(n + ½)` of the planar magnetic oscillator; the transverse integral of the Casimir sum by analytic continuation | Watson, *Bessel Functions*; Landau–Lifshitz III, §112; Bordag–Mohideen–Mostepanenko 2001 | Paper V rows 4996, 2567, 2363 |
| Spherical average of plane waves and Plancherel | `sin(kr)/(kr) = (1/4π)∫_{S²} e^{ik n·x} dΩ` (Funk–Hecke), Fubini and Plancherel for `L¹ ∩ L²` profiles | Stein–Weiss, *Fourier Analysis on Euclidean Spaces*, IV.3 | Paper V SUPP row 4469 (`green_im_limit`, `back_to_back`) |
| Complete Bernstein functions | `λ ↦ ∫ λ/(λ+s) dμ(s)` is a complete Bernstein function: strictly increasing and strictly concave on `(0,∞)` when `μ` charges `(0,∞)`; differentiation under the integral sign | Schilling–Song–Vondraček, *Bernstein Functions*, Ch. 6–7 | Paper V MAIN row 5073 (`passive_mono`, `passive_lt_one`) |
| Degree of a non-surjective map | A continuous map of a closed oriented manifold into a sphere that misses a point has degree zero | Milnor, *Topology from the Differentiable Viewpoint*, §5 | Paper V MAIN row 3775 (`nonzero_degree_cell`) |
| Chemical equilibrium of fast reactions | A reaction whose rate exceeds the expansion rate keeps its species in chemical equilibrium (detailed balance of the Boltzmann equation) | Kolb–Turner, *The Early Universe*, §5.2 | Paper V MAIN row 3240(ii) |
| High-temperature expansion of bosonic thermal functions | Mellin expansion of the bosonic one-loop thermal sums in `y = m/T`, with the `ζ(3)` coefficient of the quartic term | Dolan–Jackiw, Phys. Rev. D 9 (1974) 3320; Kapusta–Gale, *Finite-Temperature Field Theory*, Ch. 3 | Paper V SUPP row 4507 |
| Wick (Isserlis) theorem | The connected moments of a centred Gaussian state are sums of products of its covariance | Isserlis, Biometrika 12 (1918) 134 | Paper V SUPP row 5410 (`covariance_transport`) |
| Commutant of the spatial rotations on the fibre | Fibre isometries commuting with the rotations fixing `u` act by `O(2)` on the invariant plane and by `±1` on the other isotypic components (Schur's lemma) | Fulton–Harris, *Representation Theory*, §1.2 | Paper V MAIN row 2888(v) |
| Essential self-adjointness of anharmonic oscillators | `−Δ + V` with `V` a polynomial bounded below (quartic in the fibre, quadratic edge terms) is essentially self-adjoint on the Schwartz space | Reed–Simon, *Methods of Modern Mathematical Physics* II, Thm. X.28 and X.38 (Faris–Lavine) | Paper V MAIN row 2161(i) |
| Effective action as a derivative expansion | A quasilocal, diffeomorphism-invariant effective action below a gap is a sum of local invariants ordered by derivative count, modulo boundary terms and field redefinitions | Weinberg, Physica A 96 (1979) 327; Donoghue, Phys. Rev. D 50 (1994) 3874 | Paper V MAIN row 6358(iii) |
| Abel (Laplace) kernels of a unitary group | `(H − z)⁻¹ = −i∫₀^∞ e^{izt} e^{−iHt} dt` for `Im z > 0`, with real-time boundary values (Stone's formula) | Reed–Simon I, Thm. VIII.7 and VIII.8 | Paper V SUPP row 3890(v) |
| Faddeev–Popov determinant as quotient density | In a local gauge slice the coarea (Faddeev–Popov) factor times the slice Jacobian is the coordinate expression of the Riemannian quotient density | Faddeev–Popov, Phys. Lett. B 25 (1967) 29; Federer, *Geometric Measure Theory*, 3.2.12 | Paper V SUPP row 4206(iv) |
| Exponential decay of critical vortices | A smooth finite-energy Bogomolny vortex approaches the vacuum exponentially: `|w − v²| + |D_aY| = O(e^{−δ|x|})` outside a disk | Jaffe–Taubes, *Vortices and Monopoles* (1980), Ch. III | Paper IV MAIN row 4717 (`recovery_cost`: hypotheses `L²ε_L → 0`, `Lη_L → 0`) |
| Bogomolny lower bound on a bounded domain | With fixed boundary traces, the abelian Higgs energy at critical coupling is at least the Bogomolny energy, by the boundary Bogomolny identity | Jaffe–Taubes (1980), Ch. III; Bogomolny, Sov. J. Nucl. Phys. 24 (1976) 449 | Paper IV MAIN row 4717 (`infimum_gap`) |
| Moments of the chi-square distribution | For an isotropic Gaussian vector of `ℝ^D` with unit variance per component, `E|y|^{2k} = D(D+2)⋯(D+2k-2)` | Johnson, Kotz and Balakrishnan, *Continuous Univariate Distributions*, Vol. 1, Ch. 18 | Paper V SUPP 2066 (`relative_form_bound`: the fast moments `Y_k` in `D = 42`) |
| Second-order perturbation of a gapped nondegenerate ground state | `E₀'' = ⟨Ω\|H''\|Ω⟩ − 2⟨Ω\|H'Q(H−E₀)⁻¹QH'\|Ω⟩`; with gap `≥ Δ/2` and `‖Ω − Ω₀‖ ≤ 4‖VΩ₀‖/Δ` this gives `\|E₀'' − ⟨Ω₀\|H''\|Ω₀⟩\| ≤ (16‖H'Ω₀‖² + 8‖H''Ω₀‖‖VΩ₀‖)/Δ` | Kato, *Perturbation Theory for Linear Operators*, II-§2 and VII-§1; Reed–Simon IV, XII.1 | Paper V SUPP `prop:qeguvpoleconditions` (`master_flow_carrier_final`: hypotheses `hpert`, `hpertS`; the vacuum vectors are bounded in `remainder_bound`) |
| `QEG.Cited.EllipseArea` | `{a x² + 2bxy + c y² ≤ 1}` with `a > 0`, `ac − b² > 0` has area `π/√(ac − b²)` | standard (e.g. Apostol, *Calculus* II, §11.30) | `PaperIV.Partials.action_as_area` |

Proved for the Abelian–Higgs model without citation: the field-level Bogomolny identity, the bound
`T ≥ π|n|` with its equality case, charge conjugation, the second variation
`T(F + tH) = T(F) + t²/2‖LH‖² + O(t³)` at a Bogomolny solution with `‖LH‖² ≥ 0`, the
intertwining of `D*D` and `DD*`, and the constancy of the flux along paths.
Also proved: the covariant translation modes are zero modes (identities with commuting mixed
partials) and, for a unit vortex, span them; finite-range interactions with bounded terms are
uniformly quasilocal; a kinetic-plus-potential operator is symmetric and bounded below; a finite
sum of moves with `J_{m⁻¹} = J_m†` is self-adjoint; `U(-T) = U(T)†`; the Neumann resolvent series of
an eliminated block with its norm bounds. The electric hoppings of the
compact cube block generate `ℤ⁵` and a simple positive ground state is even under every commuting
basis involution (applicability of Perron–Frobenius). The first-block bound `η_{2,N} ≤ B_N` is
derived from the quartic decomposition and the retained confinement; the fast Gaussian moments
`Y_k` (chi-square moments) enter as hypotheses. ODE uniqueness for the charged rotor uses
Mathlib's Picard–Lindelöf (`ODE_solution_unique_of_mem_Icc`), not a citation.

## Cited in the gravity–electromagnetism and quantum-gravity papers (v2.03.0)

These enter as hypotheses of the theorems that use them, named in their docstrings.

| Hypothesis | Classical or previous result | Reference | Used in |
|---|---|---|---|
| `hFP : ker (blk₁ B) = KerFP 1` | The metric block of the second variation of the Einstein–Hilbert density about the flat carrier is the Fierz–Pauli operator (its second variation is `einstein_quadratic_eq_fp`) | Fierz–Pauli 1939; previous manuscript I | `radiative_joint_hessian`, `radiative_joint_maxwell` |
| `hret` | The bare return reads the same datum, so the carrier Hessian is `κ g` | Previous manuscript I, Prop. 6.3 (`QEG.Pole.one_normalization`) | `common_modulus_from_return` |
| `hS` of `uniform_iteration` (the one-step relations) | The one-step relations of the block map, from Lemma S-coeff and the identification of the couplings as coefficients | This paper, Eq. `onestep` | `uniform_iteration`, `carrier_iteration` |
| `hu`, `hv`, `hgap` of `generated_coeff_bound` | Vacuum norms `‖κF_aψ₀‖ ≤ β_n` and fast gap `Δ_f` (Feynman–Kac, Prékopa, Brascamp–Lieb, Hargé) | Lemma S-dressed (b), (d) | `generated_coeff_bound` |
| `hFKP` of `carrier_gap_window` | A convex fast quartic makes the ratio `ψ₀/Ω_f` of the dressed and Gaussian fast vacua log-concave, `∇²v ≥ 0` (Feynman–Kac formula; Prékopa, Acta Sci. Math. 34 (1973) 335–343); the quadratic part of the fast Hamiltonian is the Gaussian reference (stationary Ornstein–Uhlenbeck process, positive frequencies by `freq_floor`), so the hypothesis is the convexity of the quartic alone, as in the text | Lemma S-dressed (a) | `carrier_gap_window`; the convexity itself is derived (`H4_convex_window`) |
| `hW` of `fast_moment`, `fast_moment_vacuum` | Fourth moment of a centred Gaussian vector with independent components, `E|y|⁴ = (Σσ_j²)² + 2Σσ_j⁴` (Isserlis, Biometrika 12 (1918) 134–139; Wick) | Supplement, Eq. `SY` | `fast_moment` |
| `hT`, `hh` of `generated_coeff_bound` | Reduction of the cumulants of orders three to six to products of chains (linked-cluster expansion: connected Feshbach terms are sums of chains of propagators and vertices) | Glimm–Jaffe, *Quantum Physics*, 2nd ed., Ch. 18; Brydges, in *Critical Phenomena, Random Systems, Gauge Theories* (Les Houches 1984); Lemma S-coeff | `generated_coeff_bound` |
| `ha₀` of `carrier_iteration` | Trace cell value `a₀ ≥ 1 - 10⁻⁴⁰` of the fixed-connectivity analysis | Previous manuscript V | `carrier_iteration` |
| — | Carrier–Einstein symplectic identity: the covariant (nonlinear) representative of the form | Crnković–Witten, Lee–Wald, Iyer–Wald | Theorem *Carrier–Einstein symplectic identity*; the restriction to the tensor block, the descent and the coefficient `ζ` are derived (`symplectic_identity`, `QGKinematics`) |
| — | Exponentiation of the generator check of `heis_linear` (Stone's theorem, Hadamard expansion) | Reed–Simon I, VIII.4 | Theorem *Quantum evolution* |
| — | Independence of `Ω_Σ` from the Cauchy surface (Stokes) | — | Corollary *Conservation of the graviton symplectic current* |

## Paper I (current version): standard results cited

Each is a `def Cited.… : Prop` in `QEG/PaperI`, taken as an explicit hypothesis by the theorems
that use it.

| Proposition (Lean) | Classical statement | Reference |
|---|---|---|
| `PaperI.Cited.RealCharacters` | Continuous characters of `ℝ` into the circle are `t ↦ e^{iat}` | Pontryagin duality, e.g. Folland, *Abstract Harmonic Analysis*, §4.1 |
| `PaperI.Cited.Witt` | Witt's theorem: two families with the same linear relations and Gram matrix for a nondegenerate symmetric form are related by an isometry | Lam, *Quadratic Forms over Fields*, Thm. I.4.2 |
| `PaperI.Cited.InertiaOpen` | Near a nondegenerate symmetric matrix every symmetric matrix is congruent to it | **Proved** in Lean (`inertia_open`); it remains as an argument of older theorems |
| `PaperI.Cited.WeylLiouville` | Weakly harmonic, locally integrable, `O(1/r)` at infinity ⇒ zero | Weyl's lemma; Liouville |
| `PaperI.Cited.HoelderLine` | A group of homeomorphisms of the line acting freely and transitively is conjugate to translations | Hölder 1901; Farb–Franks 2003 |
| `PaperI.Cited.FiniteDimOneParameter` | A strongly continuous one-parameter group of linear maps of a finite-dimensional space is `exp(sB)` | Engel–Nagel, *One-Parameter Semigroups*, Thm. I.2.9, I.3.7; Hille–Phillips |
| `PaperI.Cited.StoneVonNeumann` | Uniqueness of irreducible regular representations of the Weyl relations (finite dimension) | von Neumann 1931 |
| `PaperI.Cited.SOConnected` | `SO(n)` is connected | standard |
| `PaperI.Cited.BoundedOrbitsDiagonal` | If every solution of `ü = −Wu` is bounded, `W` is diagonalizable with positive eigenvalues | standard ODE theory |
| `PaperI.Cited.RecurrentLinearBounded` | If every solution of `ü = −Wu` is recurrent, every solution is bounded | standard |
| `PaperI.Cited.Rosenlicht` | If the `GL(n)`-orbits of forms of degree `r` have dimension at most `d`, there are `dim Sym^r − d` algebraically independent invariant rational functions with real coefficients | Rosenlicht 1956; Popov–Vinberg 1994 |
| `PaperI.Cited.RosenlichtCoupling` | A continuous invariant nowhere locally constant on an open dense set, for `r ≥ 4`, `n ≥ 2` | **Derived** in Lean from `Cited.Rosenlicht` (`coupling_of_rosenlicht`); it remains as an argument of older theorems |
| `PaperI.Cited.OneParameterGroup` | Continuous one-parameter matrix groups are `exp(tA)` | standard Lie theory |
| `PaperI.Cited.TensorLagrange` | Data polynomial along the coordinate lines of a box are the restriction of one multivariate polynomial | **Proved** in Lean (`tensorLagrange`) |
| `LeafSpace.Cited.ConstantRankKernel` | The kernel of a smooth field of constant rank has a smooth local frame (constant-rank theorem) | Lee, *Introduction to Smooth Manifolds*, Thm. 10.34 |
| `PaperI.Cited.Frobenius` | An involutive smooth constant-rank kernel distribution is integrable | Frobenius; Lee, *Smooth Manifolds*, Thm. 19.12 |
| `PaperI.Cited.PeetreSlovak` | Regular local operators have locally finite order | Peetre 1960; Slovák 1988 |
| `PaperI.Cited.LocalInverseProblem` | Helmholtz conditions ⇒ local Lagrangian (bounded domain, Haar (Lebesgue) measure) | Vainberg; Olver, *Applications of Lie Groups*, Thm. 5.92 |
| `PaperI.Cited.FFTCurvature`, `PaperI.Cited.FFTOrthogonalSymbols` | First fundamental theorem of invariant theory for `O(G)` | Weyl, *The Classical Groups* |
| `PaperI.Cited.ConstantCoefficientDimension` | A linear constant-coefficient ODE of order `N` has an `N`-dimensional smooth solution space | standard ODE theory |
| `PaperI.Cited.SymbolUnique` | Two continuous symbols whose forms converge and agree on test fields coincide (no growth bound) | Uniqueness of the Fourier transform on L¹ (Rudin, *Real and Complex Analysis*, 9.12; Katznelson VI.1.7), with a modulated bump |
| `PaperI.Cited.SchurFrobenius` | Commutant of an irreducible real set is a real division algebra, `ℝ`, `ℂ` or `ℍ` | Schur; Frobenius; Bröcker–tom Dieck |
| `PaperI.QuadChar.Cited.InvariantInnerProduct` | The automorphism group of a continuous positive homogeneous function is compact, hence preserves an inner product | Haar averaging; Knapp, *Lie Groups Beyond an Introduction*, Prop. 4.6 |
| ~~`PaperI.Constructions.Cited.SpinCover`~~ | **Proved (22/12)**: `spinCover_holds` (commutator `spin_implements` + independence of the gamma vectors `gamma_independent`); no longer cited. The global existence of the spin structure is the hypothesis «oriented spin carrier» of the corollary | Lawson–Michelsohn, *Spin Geometry*, II.4 (for context) |

Proved instead of cited in this round: Kay–Weinless uniqueness of the positive-frequency complex
structure on a finite family of modes (`PaperI.FieldFock.J_unique`), the commutant of `SO(n)` on
`ℝⁿ` for `n ≥ 3` (`PaperI.Hodge.scalar_of_commutes_SO`), Schur's lemma for symmetric commutant
elements (`PaperI.SpecReal.symmetric_commutant_scalar`), Jordan–von Neumann
(`PaperI.Pair.pair_neutral_quadratic`).

- `FieldFock.Cited.QuasiFreeCriterion` (Bratteli–Robinson, *Operator Algebras and Quantum
  Statistical Mechanics 2*, §5.2.3; Manuceau–Verbeure 1968): in an orthonormal frame with a
  compatible complex structure, a symmetric covariance commuting with `J` defines a quasi-free
  state of the Weyl relations exactly when `T − 1 ≥ 0`. Consumed by
  `FieldFock.invariant_state_occupation` (Paper I, Prop. «The represented field state is the Fock
  vacuum»).

- `FieldFock.Cited.QuasiFreePurity` (Manuceau–Verbeure, *Comm. Math. Phys.* 9 (1968) 293; Petz,
  *An Invitation to the Algebra of Canonical Commutation Relations*, 1990, §3): a quasi-free state
  whose covariance commutes with the compatible complex structure is pure exactly when `T = 1`.
  Consumed by `FieldFock.FieldState.is_vacuum`.

- `Heisenberg.Cited.SchroedingerRepresentation` (Weyl 1928; Folland, *Harmonic Analysis in Phase
  Space*, Ch. 1): existence of an irreducible strongly continuous Schrödinger representation of the
  Heisenberg group of a finite-dimensional symplectic space with character `exp(iA/ħ)`. Consumed by
  `Heisenberg.weyl_system_unique` (Paper I, Thm. «Carrier Heisenberg extension», (ii)–(iii)).

- `Connection.Cited.FlatCoordinates` (Riemann; Lee, *Introduction to Riemannian Manifolds*, 2nd ed.,
  Thm. 7.10, any nondegenerate signature): a `C²` nondegenerate symmetric matrix field with
  vanishing Riemann tensor admits, around every point, a smooth chart in which it is constant.
  Consumed by `Connection.flat_chart` (Paper I, Cor. «The unmarked stationary carrier is flat»).
| `Cited.CurvatureNatural` | `PaperI/FlatFromModel` | naturality of the Riemann tensor and the scalar curvature under diffeomorphisms (Lee, *Introduction to Riemannian Manifolds*, Prop. 7.6; any signature) |
| `Cited.GlobalFlatCoordinates` | `PaperI/FlatFromModel` | a flat semi-Riemannian metric on `ℝⁿ` whose isometries act transitively on points and frames is constant in a global chart (geodesic completeness of frame-homogeneous spaces; Killing–Hopf, Wolf, *Spaces of Constant Curvature*, Thm. 2.4.9; O'Neill, *Semi-Riemannian Geometry*, Ch. 8) |
| `PaperI.Chernoff.Cited.Chernoff` | Chernoff product formula, bounded form: `S(0) = 1`, `S'(0) = A`, stable ⇒ `S(s/N)ᴺ → exp(sA)` | Chernoff, J. Funct. Anal. 2 (1968) 238–242 |
| `PaperI.Chernoff.Cited.LaplaceResolvent` | Resolvent as Laplace transform of the evolution, bounded form | Engel–Nagel, *One-Parameter Semigroups*, II.1.10 |
| `PaperI.Hann.Cited.CompactFlow` | `PaperI/RelabellingFlow` | a smooth compactly supported vector field on `ℝⁿ` has a jointly smooth global flow, a one-parameter group, equal to the identity off the support of the field (Lee, *Introduction to Smooth Manifolds*, 2nd ed., Thms. 9.12 and 9.16; the last clause by uniqueness, since the field vanishes there) |
| text citation (`reduced_radical`) | `PaperI/ReducedRadical` | TT gauge for linearized gravity on the flat carrier: every solution of the linearized Fierz–Pauli equation on Minkowski space with spatially compact Cauchy data is gauge-equivalent, by `h ↦ h + L_ξ Ḡ`, to a transverse–traceless solution; assembles over momenta the mode statement proved in Lean (Wald, *General Relativity*, 1984, §4.4b; Flanagan–Hughes, *New J. Phys.* 7 (2005) 204, §2) |
| text citation (`response_past_compact`) | `PaperI/DressedCausal` | Green operators: on a globally hyperbolic spacetime a normally hyperbolic `Pu = f`, `f` a test source, has a unique past-compact and a unique future-compact solution; with `response_past_compact` it identifies the response with the retarded solution (Bär–Ginoux–Pfäffle, *Wave Equations on Lorentzian Manifolds and Quantization*, 2007, Cor. 3.4.3, Thm. 3.4.7) |
| text citation (Peierls) | `PaperI/DressedCausal` | for a linear field theory with retarded and advanced Green operators, the Peierls bracket `G_R − G_A` is the Poisson bracket of the covariant symplectic form on the solution space (Peierls, *Proc. R. Soc. A* 214 (1952) 143; DeWitt, *The Global Approach to Quantum Field Theory*, 2003; Forger–Romero, *Commun. Math. Phys.* 256 (2005) 375) |
| text citation (Suppl. l. 492) | `PaperI/IsotypicCount` | commutant of an isotypic block: if `End_G(V) = 𝔻` (`𝔻 = ℝ, ℂ, ℍ`, Frobenius–Schur) then `End_G(V ⊗ ℝ^r) ≅ M_r(𝔻)`; a self-adjoint equivariant Hessian is `I_V ⊗ H` with `H` self-adjoint in `M_r(𝔻)` (Bröcker–tom Dieck, *Representations of Compact Lie Groups*, II.6; Lang, *Algebra*, XVII §1) |
| text citation (`static_green_tail`) | `PaperI/StaticCurrentReal` | the inverse Fourier transform of `|k|⁻²` in three dimensions is `(4π|x|)⁻¹`, so the response of Fourier symbol `J̃/(2z|k|²)` to a compactly supported source is the Newtonian convolution `(8πz)⁻¹ ∫ J(y)/|x−y| dy` (Hörmander, *The Analysis of Linear Partial Differential Operators I*, 1990, Thm. 7.1.20) |
| `PaperI.Cited.RelabellingFlow` | `PaperI/FreeFallLocal` | a compactly supported smooth vector field has a global flow of diffeomorphisms with `φ_0 = id`, equal to the identity off a compact set (`Hann.Cited.CompactFlow`), and the derivative at `t = 0` of the pullback of a metric `g` by the flow of a compactly supported vector field `ξ` is the Lie derivative, with components `(L_ξ g)_{μν} = ξ^λ ∂_λ g_{μν} + g_{λν} ∂_μ ξ^λ + g_{μλ} ∂_ν ξ^λ` (`lieMetric`) (Lee, *Introduction to Smooth Manifolds*, 2nd ed., Prop. 12.32; Kobayashi–Nomizu, *Foundations of Differential Geometry I*, §I.3) |
| text citation (`QuarterTurn`) | `Unification/Chain/PhaseHistory` | normal form of a positive quadratic Hamiltonian on a symplectic plane: in Darboux coordinates it is `½ ω (q² + p²)` with `ω > 0`, so the flow is `q′ = ω p`, `p′ = −ω q` (Williamson, *Amer. J. Math.* 58 (1936) 141; Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., App. 6) |
| text citation (`recordQ`) | `Unification/Chain/PhaseFast` | under `O(3)`, `Sym²(ℝ³) = 𝟏 ⊕ 𝟓` (trace and traceless parts), and by Schur's lemma an invariant quadratic form is `a (tr E)² + b |S|²` (Fulton–Harris, *Representation Theory*, §§1.2, 19.5; Bröcker–tom Dieck, *Representations of Compact Lie Groups*, II.1) |
| text citation (`BoundaryTransfer`) | `Unification/Chain/PhaseFast` | Schur–Feshbach elimination: for a block operator with `D > 0`, the stationary eliminated variable is `q = −D⁻¹B*x` and the eliminated contribution to the quadratic form is `−½⟨x, B D⁻¹ B* x⟩`, so the conormal response on the retained block is the Schur complement `Σ = B D⁻¹ B* ≥ 0` (Feshbach, *Ann. Phys.* 5 (1958) 357; Zhang, *The Schur Complement and Its Applications*, 2005, Ch. 1) |
| text citation (`unit_phase_shear`) | `Unification/Chain/StaticReadings` | first-order polar decomposition: for `F = I + ∇u` with `∇u` small, `F = RU` with `U = I + sym ∇u` and `R = I + skew ∇u` to first order, so the rotation of material frames realized by a deformation is the skew part of its gradient, the infinitesimal rotation tensor (Gurtin, *An Introduction to Continuum Mechanics*, 1981, §§6, 10; Truesdell–Noll, *The Non-Linear Field Theories of Mechanics*, §23) |
| text citation (`cubeMean`, `carrierOmega_mean`) | `Unification/Chain/WaveOrthogonality` | the symplectic current of a quadratic action is conserved on solutions, so its flux through a Cauchy hypersurface does not depend on the hypersurface (Crnković–Witten, in *Three Hundred Years of Gravitation*, 1987, 676; Lee–Wald, *J. Math. Phys.* 31 (1990) 725); for a finite sum of plane waves the current is almost periodic and its flux per unit volume is its Bohr mean over growing cubes of the slab, which exists and equals the mean over the hypersurface (Besicovitch, *Almost Periodic Functions*, 1932, Ch. I; Bohr, *Almost Periodic Functions*, 1947) |
| text citation (`quartic2`, `quartic0`) | `Unification/Chain/CurvatureSquared` | the second variation of `αR² + βR_{μν}R^{μν} + γR_{μνρσ}R^{μνρσ}` about flat space adds to the Hessian a symbol quartic in the momentum, with coefficient proportional to `β + 4γ` on the spin-2 modes and to `3α + β + γ` on the spin-0 modes (masses `m₂² ∝ 1/(β+4γ)`, `m₀² ∝ 1/(3α+β+γ)`), the Riemann square entering through the Gauss–Bonnet identity (Stelle, *Phys. Rev. D* 16 (1977) 953, Sect. 2; *Gen. Rel. Grav.* 9 (1978) 353) |
| `hvar` of `carrier_iteration_generated` | Rayleigh–Ritz variational principle: the ground energy of a self-adjoint operator bounded below is at most the expectation in any normalized trial state of its form domain | Reed–Simon, *Methods of Modern Mathematical Physics* IV, Thm. XIII.1 | `carrier_iteration_generated` (`ground_energy_derived`) |
| — | On the Ricci-flat shell the parity-even six-derivative invariants of pure gravity reduce to `R_{ab}{}^{cd}R_{cd}{}^{ef}R_{ef}{}^{ab}`, the two-loop counterterm | Goroff–Sagnotti, *Nucl. Phys. B* 266 (1986) 709; van de Ven, *Nucl. Phys. B* 378 (1992) 309 | CJP Section 7 (six-derivative sector) |
