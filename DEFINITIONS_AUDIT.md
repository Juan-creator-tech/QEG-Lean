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

## Paper I

| Line | Definition | Lean | Verdict | Notes |
|---|---|---|---|---|
| 701 | Primitive equivalence and markedness | stage automorphisms `Carrier.Aut`, unmarked stage `n = 0`; marks as labels of `candidateWorld`, `Graded.PrimitiveUnmarked` | meta | Terminology; the Lean notion of "unmarked" is invariance under the stage automorphisms, as in the text. |
| 764 | Φ-generated closure, candidate moduli and canonical grading | `CarriesCoupling`, `Rigid`, `Graded`, `Graded.closed` (`PaperI/Closure`) | = / ≤ | `CarriesCoupling` and `Rigid` (finite union of orbits) are the text's. `Graded` encodes the grading, the generated class by the number `gen` of its terms, and the factor property by its consequence used in the proofs (strictly more coordinates at a higher grade); the term closure 𝔊_Φ itself is not constructed. |
| 993 | Regular analytic carrier response | `CarrierModel.F_cont`, `F_null`, `F_ne`, `Reg`, `resp_cont` (`PaperI/Model`) | ≤ | Lean assumes continuity of `F` and of the response on the regular locus, less than the text's smooth dependence and `C¹` one-form; analyticity of the symbol enters where used (polynomial symbols in `PoleContent`). |
| 2014 | Regional mediation | `RegionalMediation` (`PaperI/Reciprocity`) | = | Agreement on an open `U` fixes the response at every point of `U`; equivalent to the text's `V ⋐ U` formulation. |
| 2106 | Pole content | `Sym`, `histDim`, `BlockCand`, `genGrading`, `blockGrading` (`PaperI/PoleContent`); `pole_content_single` (`PaperI/Persistence`) | ⊂ | Formalized for a scalar polynomial symbol and for `p` copies of one symbol (one isotypic component), the cases of the F rows. The general count `ν(E) = Σᵢ (dim Vᵢ)⁻¹ Σⱼ ord det` with isotypic decomposition and Smith forms is not formalized. |

## Paper II

| Line | Definition | Lean | Verdict | Notes |
|---|---|---|---|---|
| 615 | 4.3 Admissible reparametrization | `admissible_generators` (`PaperII/AdmissibleRegular`) | = | The displayed generators are derived from the preservation conditions (Prop 4.4). |
| 730 | 5.2 State-independent faithful return line | `regular_locus_open_dense`, `rank_lsc`, `regular_locus_of_family` (`PaperII/AdmissibleRegular`); G&E row 96 | = | Row 730 is F. |
| 1048 | 5.12 Canonical exhaustive phase-response grading | `Factor`, `Mon`, `Mon.grade`, `derivClosure` (`Unification/DerivativeGrading`) | ≠ | The text orders the types `(p, q, r)` lexicographically and takes as grade the place of the richest type. Read literally this is not an integer grading: all types `(1, q)` precede `(2, 0)`. Lean grades a monomial by its total order in the connection (`∇ᵏf` counts `k + 1`, `∇ᵏRiem` counts `k + 2`), so `f f`, `∇f` and `Riem` have grade two, and Theorem 5.1 is proved with that grading. Proposed text: the grade of a local term of type `(p, q)` is its total order `p + q` in the connection (each factor `f = da` carries one derivative), nonlocal terms lie above all local ones, and the grade of a germ is the largest grade of its nonzero terms. Pending the author's decision. |
| 2262 | 8.2 Regular common-cone scalar eigenchannel | `ScalarChannel` (`PaperII/ScalarBridge`) | = | (i) `symm`, `nondeg`; (ii) `gVpos`; (iii) `state`; scalar mark `natural`; time-kinetic coefficient derived (`calib`). |
| S 955 | S2.3 Connection-bilinear notation | `Qbil`, `chr`, `contract`, `Pair` (`PaperII/ConnectionExpansion`) | = | `C`, `D`, `H`, `Q` as in the text. |

## Paper III

In progress.

## Paper V

In progress.
