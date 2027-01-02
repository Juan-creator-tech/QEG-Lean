# Definitions of Papers I–V against Lean

Started 2/1/2027. Each `definition` environment of the current texts is compared with the Lean
objects that the F rows use for it. Texts: Paper I `I_v20261223_lemas`, Paper II
`II_v20261226_estabilidad`, Paper III `III_v20261227_vacio_volumen`, Paper IV `IV_v20261228r_v101`
(it has no `definition` environment), Paper V v78 (`V_v20270102_todos_retoques`). 52 definitions:
I 5, II 5, III 15, IV 0, V 27.

Verdicts:
* **=**: the Lean object is the text's definition (same data and conditions, or an equivalent
  formulation).
* **≤**: Lean takes less than the text defines (a weaker condition, or only the part that the
  proofs use); every Lean theorem then holds for the text's object as well.
* **⊂**: Lean formalizes the definition only on the cases that the F rows use; the general
  definition is not formalized.
* **≠**: the text and Lean define different things; text or Lean must change.
* **meta**: the definition fixes terminology or a rule of method and has no Lean object of its own.

## Result (2/1/2027)

All 52 definitions compared: 25 **=**, 4 **≤**, 10 **⊂**, 6 **meta**, 6 **setting**, 1 **≠** (after the formalization of the general pole content and of the Noether readout on 2/1/2027).

* **≠ (one):** Paper II Def. 5.12 (grading). The text's lexicographic order does not give an integer
  grade; Lean uses the total order `p + q`. Text change approved by the author on 2/1/2027, to be
  applied in the next version of Paper II (`RETOQUES_PENDIENTES_PaperII.md`).
* **⊂ (ten):** the general definition is wider than what Lean formalizes, and the F rows use only
  the formalized case: Paper III first-return
  operator for a general `U(z)`, the Feshbach map on unbounded operators, the
  full relational Hamiltonian on `L²`; Paper V relative-form norm of unbounded local terms, Einstein
  universality as a list of conditions, Feshbach map beyond the fast block, the full relational and
  fixed-topology operators, Laplace–Beltrami quantization (through Friedrichs), the move operators
  `J_m`. None of them is used by a Lean proof in its general form.
* **meta / setting (twelve):** terminology, rules of method and the framework of the finite-resolution
  construction; no Lean object is needed.
* No definition of the text is contradicted by the Lean object that the F rows use, apart from
  Paper II Def. 5.12.

## Paper I

| Line | Definition | Lean | Verdict | Notes |
|---|---|---|---|---|
| 701 | Primitive equivalence and markedness | stage automorphisms `Carrier.Aut`, unmarked stage `n = 0`; marks as labels of `candidateWorld`, `Graded.PrimitiveUnmarked` | meta | Terminology; the Lean notion of "unmarked" is invariance under the stage automorphisms, as in the text. |
| 764 | Φ-generated closure, candidate moduli and canonical grading | `CarriesCoupling`, `Rigid`, `Graded`, `Graded.closed` (`PaperI/Closure`) | = / ≤ | `CarriesCoupling` and `Rigid` (finite union of orbits) are the text's. `Graded` encodes the grading, the generated class by the number `gen` of its terms, and the factor property by its consequence used in the proofs (strictly more coordinates at a higher grade); the term closure 𝔊_Φ itself is not constructed. |
| 993 | Regular analytic carrier response | `CarrierModel.F_cont`, `F_null`, `F_ne`, `Reg`, `resp_cont` (`PaperI/Model`) | ≤ | Lean assumes continuity of `F` and of the response on the regular locus, less than the text's smooth dependence and `C¹` one-form; analyticity of the symbol enters where used (polynomial symbols in `PoleContent`). |
| 2014 | Regional mediation | `RegionalMediation` (`PaperI/Reciprocity`) | = | Agreement on an open `U` fixes the response at every point of `U`; equivalent to the text's `V ⋐ U` formulation. |
| 2106 | Pole content | `IsoComponent`, `poleContent`, `total_order`, `smith_order`, `form_change`, `kron_component`, `scalar_case`, `block_case` (`PaperI/PoleContentGeneral`); `Sym`, `histDim`, `genGrading`, `blockGrading` (`PaperI/PoleContent`) | = | General definition formalized on 2/1/2027 for polynomial symbols: `ν(E) = Σᵢ (dim Vᵢ)⁻¹ Σ_j ord det(𝕂|_{Eᵢ})`; the inner sum is the degree of the determinant; at each zero a local Smith form gives `ord det = Σκ_a` (derived); a change of invariant form leaves `ν`; on `I_{Vᵢ} ⊗ Hᵢ` the summand is `deg det Hᵢ`; the scalar and repeated-block cases are the gradings `genGrading` and `blockGrading` used by the F rows. Analytic (non-polynomial) symbols enter only through their polynomial truncations in the F rows. |

## Paper II

| Line | Definition | Lean | Verdict | Notes |
|---|---|---|---|---|
| 615 | 4.3 Admissible reparametrization | `admissible_generators` (`PaperII/AdmissibleRegular`) | = | The displayed generators are derived from the preservation conditions (Prop 4.4). |
| 730 | 5.2 State-independent faithful return line | `regular_locus_open_dense`, `rank_lsc`, `regular_locus_of_family` (`PaperII/AdmissibleRegular`); G&E row 96 | = | Row 730 is F. |
| 1048 | 5.12 Canonical exhaustive phase-response grading | `Factor`, `Mon`, `Mon.grade`, `derivClosure` (`Unification/DerivativeGrading`) | ≠ | The text orders the types `(p, q, r)` lexicographically and takes as grade the place of the richest type. Read literally this is not an integer grading: all types `(1, q)` precede `(2, 0)`. Lean grades a monomial by its total order in the connection (`∇ᵏf` counts `k + 1`, `∇ᵏRiem` counts `k + 2`), so `f f`, `∇f` and `Riem` have grade two, and Theorem 5.1 is proved with that grading. Proposed text: the grade of a local term of type `(p, q)` is its total order `p + q` in the connection (each factor `f = da` carries one derivative), nonlocal terms lie above all local ones, and the grade of a germ is the largest grade of its nonzero terms. Pending the author's decision. |
| 2262 | 8.2 Regular common-cone scalar eigenchannel | `ScalarChannel` (`PaperII/ScalarBridge`) | = | (i) `symm`, `nondeg`; (ii) `gVpos`; (iii) `state`; scalar mark `natural`; time-kinetic coefficient derived (`calib`). |
| S 955 | S2.3 Connection-bilinear notation | `Qbil`, `chr`, `contract`, `Pair` (`PaperII/ConnectionExpansion`) | = | `C`, `D`, `H`, `Q` as in the text. |

## Paper III

| Line | Definition | Lean | Verdict | Notes |
|---|---|---|---|---|
| 695 | Admissible constitutive evaluation | — | meta | Rule of method: the list of operations by which a constitutive value may be read (pullback, spectral evaluation, unit-source evaluation, exact Schur elimination, higher action germs). The Lean derivations of the F rows use only these operations. |
| 3168 | Normalized return space and completed first-return operator | `cayley`, `rankOne` (`Unification/Chain/PhaseFast`); `PhaseCarrier.first`, `returned_sum`, `first_cayley`, `cayley_readout` | ⊂ | Lean takes the one-traversal return `U = C_P = (1 − zP)(1 + zP)⁻¹ = I − 2z/(1+z)·P`, the case fixed by the text (Prop. «primitive Cayley»), and computes the scalar `r(z)` of the completed return and the renewal sum. The operator `F_P(z)` for a general analytic `U(z)` with its Neumann series is not constructed; it is not used. |
| 4420 | Faithful finite presentation | `ExactRefinement` (equivalence by exact blocking) | meta | Fixes which finite presentations count (those that keep the three incidences, the isotropic form, the trace–shear split, the phase line and the gluing law) and identifies exact subdivisions. |
| 4511 | Scale-free three-direction Haar incidence fibre | `endpointT`, `endpoint_characters` (`PaperIII/RelationBlocking`); `walsh_tensor`, `tensorOp` (`PaperIII/WalshTensor`); `walsh`, `walsh_orthogonal` (`PaperIII/CubeWalsh`) | = | Two-dimensional endpoint fibre `1 ⊕ sgn` per direction and its threefold tensor product on the cells. |
| 6059 | Constitutive series and strict quadratic truncation | explicit polynomials `1 + C₁α + C₂α²` (`PaperIII/ConstitutiveClosure`, `CubeCochain`) | = | Notation `X_[2]`; Lean works with the truncated polynomials themselves. |
| 6239 | Cube cochain response operators | `d0`, `d1`, `walshEig`, `faceEig` (`PaperIII/CubeSpectra`); `AE`, `Pdip`, `Udip`, `Pcoex`, `Pdip_projector`, `AE_shells`, `shell_traces` (`PaperIII/SecondDepth`) | = | `A_E = ½d₁ᵀd₁` (Lean on all of `C¹`, the text on its coexact part `Ran d₁ᵀ`, where `Pcoex` restricts it); `Π_dip` built from the face normals, with `A_E = 2Π_dip + 3Π_q` and traces 3 and 2 (`AE_shells`, `shell_traces`), so it is the lower-shell spectral projector and the coexact space has dimension five; `A_μ = 3` is the Walsh eigenvalue. |
| 8020 | Metric readouts of the gravitational coupling | `einstein_hilbert_coefficient`, `feshbach_quadratic`, `residue_unique` (`PaperIII/ClosureAssembly`); `noether_conservation`, `noether_coefficient`, `noether_readout` (`PaperIII/NoetherReadout`) | = | TT, Einstein–Hilbert and Newton readouts (row 8035, Thm 10.2, F); the Noether readout formalized on 2/1/2027: on shell `ζ𝔊 = ½T`, the diffeomorphism identity `div 𝔊 = 0` gives `div T = 0`, the coefficient `k` of `𝔊 = kT` is unique, `k = 1/(2ζ)`, and `c³k/(8π) = G`. |
| 11097 | Typed linear response chain | — | meta | Bookkeeping of source, readout, determination, regime and coordinate; a rule of method. |
| S 147 | Spectral-parameter Feshbach map | finite-dimensional Schur complements (`ExactRefinement`, `feshbach_nested` in `PaperIII/JointSchur`, `ScalarLine`) | ⊂ | The text defines the map for a self-adjoint operator with domain on a Hilbert space; the Lean uses in Paper III are on finite-dimensional blocks, where it is the Schur complement. The unbounded case enters only through Paper V (`FeshbachFamily`, `FeshbachFamilyP`, with Kato CITED). |
| S 641 | Bulk action-cell chart | `ActionCell.Lcell`, `ell_eq`, `cell_stiffness` (`Unification/Chain/QGCell`); `port_cell_length` (`PaperIII/ReturnClockCell`) | = | `L_cell = c²ℓ_ap` and `ħ_bulk = L_cell²/c⁴ = ℓ_ap²`. |
| S 1014 | Relational single-carrier Hamiltonian | `EdgePort`, `EdgePort.A_eq` (`PaperIII/EdgeWeight`); `fast_block_restriction` (`PaperIII/JointSchur`) | ⊂ | The edge coordinates and the unmarked edge weight `𝖠 = I₁₀` are formalized; the Hamiltonian enters Lean through its quadratic (harmonic) blocks, which are what the F rows use. The full Schrödinger operator on `L²(∏𝔖_c)` is not constructed in Paper III (Paper V constructs its fixed-topology version). |
| S 2342 | Primitive history determination | `P.load` and the history closure (`PaperIII/JointSchur`, Thm S5.28); measure uniqueness rows | ≤ | Lean uses the determination through its value `P.load` and its positivity/normalization; the analytic argument (norm-analytic Schur element, sup-norm bound) is the text's justification of boundedness, not needed as a Lean object. |
| S 2941 | Exact presentation refinement of the single carrier | `ExactRefinement`, `refinement_invariance` (`PaperIII/ExactRefinement`) | = | Lean takes the equivalent form stated in the definition: eliminating the internal block by the Feshbach map returns the unrefined blocks. |
| S 3026 | Resolved finite carrier presentation | `parent_transport`, `subdivision_invariants` (`PaperIII/ExactRefinement`) | ≤ | Lean formalizes the composition law of comparison maps under subdivision (the property the F rows use); the cellular decomposition and the Hessian-resolved classes are data of the text. |
| S 3271 | Aligned phase–storage endpoint transfer | `endpoint_seed` and the formation/exterior values (`PaperIII/EndpointSeed`) | = | `N_C^[σ] = σ/N_Δ`, `N_C^[form] = (3/5)4π`, `N_C^[ext] = 2π`, `z_ext/z_form = √(6/5)`. |

## Paper V (v78)

Several definitions of Paper V fix the framework of the finite-resolution construction (cell
complex, descent data, boundary data, block projector, clock sector, microscopic energy). They have
no Lean structure of their own: the F rows formalize their theorems on the concrete objects of the
construction (the cube graph and its Haar blocks, the fast Fock block, finite-range interactions).
They are marked **setting**.

| Line | Definition | Lean | Verdict | Notes |
|---|---|---|---|---|
| 1616 | 3.2 Resolved incidence projection and coherent action cochain | `Jres` (`PaperV/Resolution`); `J_* = ℓ_ap²` (Paper III row 1370) | = | `ρ(γ) = Σ ν_a a` with integer intersection numbers and `J_res = Σ ν_a J_*`. |
| 1890 | 3.8 Finite causal QEG cell complex | — | setting | Four-dimensional oriented regular complex with causal order, aperture `ℓ_UV` and link data; `ℓ_UV = ℓ_ap` used in `PaperV/CellChainN`. |
| 1965 | 3.11 Microscopic descent representation | — | setting | Cell metrics, face transports and gluing data. |
| 2085 | 3.14 Boundary data and causal slabs | — | setting | |
| 6205 | 14.10 Uniformly local QEG interaction | `QLS`, `FiniteRange`, `uniform_causal_locality` (`PaperV/Quasilocality`) | ⊂ | Lean takes finite-range interactions with bounded local terms in a C*-algebra (diameter, cardinality, norm and multiplicity bounds), which give the text's bound on `J_μ`. The relative-form norm for unbounded local terms (the text's second case) is not formalized; the unbounded fast block is treated in the Fock modules through its own resolvent bounds. |
| 6290 | 14.14 Admissible QEG block projector | — | setting | Range conditions and block gap; the gap enters the Lean statements as a number (`Δ_b`) in `PaperVN/UniversalityN` and the fast-block resolvents. |
| 6315 | 14.15 Einstein-universality derivation | `contraction_factor` and companions (`PaperVN/UniversalityN`) | ⊂ | The controlled quantities are checked item by item in the F rows of Section 14 (row 6645 and its dependencies); the definition itself is the list of conditions. |
| 7262 | 15.13 Normalized localized action representation | `localized_phase_invariance` (`PaperV/Metrology`); Paper IV row S 5430 | ≤ | `ħ_loc = ħ_bulk/ln(1+√5)` and the returned depth `ħ_ch = ħ_loc/(1−7α²)` come from Paper IV (F); Lean checks the chart invariance of the phase ratios. |
| S 1051 | S1.1 Exact QEG Feshbach block map | `FeshbachFamily`, `FeshbachFamilyP` (`PaperVN/FastResolventN`, `FastParamN`, Kato CITED); finite Schur complements | ⊂ | Formalized on the fast Fock block (the case the F rows use) and on finite blocks. |
| S 1095 | S1.3 Clock-regular reduced boundary sector | positive reduced Hessian (Paper III rows 1370, S 1123) | setting | |
| S 1138 | S1.5 Local microscopic QEG energy | ingredients cited in the audit row (Einstein–Hilbert modulus, Regge convergence, `c₄Q²`, convex family) | setting | |
| S 1329 | S1.9 Relational fixed-topology single-carrier Hamiltonian | `EdgePort.A_eq` (`PaperIII/EdgeWeight`); `trace_weight_vac` (`PaperVN/UnitWeightsN`); `PrincipalHamiltonianN` | ⊂ | Edge weight `𝖠 = I₁₀`, on-site weight `c₂ = ρ_vac/8` (v78 text), quartic `c₄Q²`, `m_S² = 0`. The operator on `L²` is constructed in Lean only through its blocks. |
| S 1549 | S1.14 Fixed-topology spatial–temporal operator | `cubeL` (`Unification/Chain/QGFastBlock`); `E_* = ħc/ℓ_UV`, `ν = ρ_vacℓ_UV³/E_*` (`PaperV/CellChainN`) | ⊂ | Scales, cube graph and quadratic blocks as in the text. |
| S 1791 | S1.18 Walsh–Haar spectral split | `walshVec`, `walshEig` (`PaperIII/CubeSpectra`); `cubeL` | = | `L_Γ₂ w_σ = 2|σ| w_σ`. |
| S 2047 | S1.23 Spectral-window relative mixing | `rel_from_vertex`, `relative_form_running`, `kpShear_eq`, `ExtractionNorm` (`PaperVN/SchurExtraction`) | = | |
| S 2247 | S1.27 Canonical two-block rescaling | `Vcan = 2·Vstep(√2 ·)` (`PaperVN/CouplingStepN`) | = | `ξ' = ξ̄/√2`, `H' = 2H_eff`. |
| S 2780 | S1.34 Gaussian covariance block map | `PaperVN/TwoStepN`, `PaperVN/BlockPoleN` | = | `𝔆_b(K) = B_bK⁻¹B_b*`, `𝔎_b = 𝔆_b⁻¹`. |
| S 2931 | S1.38 Typed SI realization | — | meta | Requirement that every displayed equation be a commuting diagram of the typed maps. |
| S 2995 | S1.40 Running trace–shear coordinates and shell bubbles | `shell` with normalization `1/32` (`N/Gravity/ShellFactors`); `shellJ` (`PaperVN/RGClosure`); source quartic `(9γ, 6γ, γ)` | = | Matches the v78 text (`1/32`); the v77 text (`1/256`) did not. |
| S 3116 | S1.42 Small-cell parameter | `epsBound` (`PaperVN/EinsteinBasinN`); `attraction_margin` (`PaperVN/UVValidationN`) | = | `max{5B, 𝔎R₀U₀𝔍₁/27, 4𝔎B²/((1−B)μ_τ,0)}` with `R₀ = 9`, `U₀ = 9γ₄`, `𝔍₁ = 7/64`. |
| S 3532 | S1.47 Typed cosmological curvature coordinate | `b_lambda_value`; `shear_cosmological_ratio` (`PaperV/SupplementI`) | = | `λ_Λ = ΛL_ref²`, `μ_S,0 = νb`. |
| S 3636 | S1.50 Source-supported axial-shear core | `CoreData` (`PaperVN/ShearProfileN`); `core_weight_selected` (`PaperVN/CoreWeightsN`) | = | `K_sh = (3/2)bρ_vac`, `Λ_sh = (9/4)λκ_V²ρ_vac`, the energy functional and its profile data. |
| S 3783 | S1.55 Coordinate-invariant quantization | — (self-adjointness by Friedrichs, CITED) | ⊂ | The Laplace–Beltrami ordering is a definition of the operator; Lean uses the Friedrichs extension of a semibounded symmetric form (`QEG.Cited.Friedrichs`, `symmetric_semibounded_of_kinetic`). |
| S 3839 | S1.57 Local connectivity moves | `Conn` (`PaperV/TransitionCount`); `PaperV/MoveStrength` | ⊂ | Lean formalizes the counting of connected move sequences and the move strengths; the bounded move operators `J_m` on `⊕ℋ_Σ` are data of the text. |
| S 3915 | S1.59 Abel-regularized Lorentzian kernel | `abel` (`PaperVN/KernelCompositionN`) | = | `exp(−(ε + iT)H)` by continuous functional calculus (units `ħ_QEG = 1`). |
| S 5138 | S3.5 Three-direction compatible QEG Haar block | `PaperVN/HaarBlockN` | = | Orthogonal Haar map `q_± = (q₁ ± q₂)/√2` in each direction. |
| S 5693 | S6.1 Resolved observable dependency relation | — | meta | Defines when two displayed observables are the same generated datum. |
