module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

/-!
# Paper II, Supplement: Proposition S2.9 (low-momentum matching of gapped complements)

The blocks of the metric Hessian are families of bounded operators in the low-momentum invariant
`t = k²`: `K_PP : P → P`, `K_PQ : Q → P`, `K_QP : P → Q`, `K_QQ : Q → Q`, analytic at `t = 0`,
with `K_QQ(0)` invertible (the block is gapped). Then, as in the proof:

* `schur_analytic`: the Schur–Feshbach operator `K_PP − K_PQ K_QQ⁻¹ K_QP` is analytic at `0`
  (the inverse of an analytic family invertible at `0` is analytic there);
* `schur_matching`: hence it has a Taylor expansion `K⁽⁰⁾ + t K⁽²⁾ + O(t²)`, i.e. `O(k⁴)` after
  the zero- and two-derivative coefficients are matched;
* `schur_no_pole`: it is continuous at `t = 0`, so no pole at `k² = 0` is added;
* `schur_tt_zero`, `schur_zero_of_blocks`: its zero-derivative TT part, a volume term whose
  coefficient vanishes on the unmarked state (row 1502), is zero, so the TT zero stays on the cone.

The blocks depend on `k` only through `k² = t` by the naturality of the carrier-derived
projection (Result «projprov»); this is the structure of the statement.

The vanishing `K⁽⁰⁾|_TT = 0` on the unmarked stationary state is row 1502 (Corollary 6.4) and the
matching of `K⁽²⁾` into `ζ` is Theorem 6.3 (row 1455). The scale `Λ_*` only sets the radius of
the expansion (units). The naturality of the local expansion is the standard
natural-operations classification (`CITED.md`).
-/

namespace QEG.PaperII.SchurMatching

open Filter Topology

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] [CompleteSpace Q]

/-- composition of analytic operator families is analytic -/
theorem analyticAt_comp_family {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : ℝ → F →L[ℝ] G} {g : ℝ → E →L[ℝ] F} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    AnalyticAt ℝ (fun t => (f t).comp (g t)) 0 := by
  have hb : AnalyticAt ℝ (fun x : (F →L[ℝ] G) × (E →L[ℝ] F) =>
      ContinuousLinearMap.compL ℝ E F G x.1 x.2) (f 0, g 0) :=
    (ContinuousLinearMap.compL ℝ E F G).analyticAt_bilinear (f 0, g 0)
  exact hb.comp (f := fun t => (f t, g t)) (hf.prod hg)

/-- the Schur–Feshbach operator -/
noncomputable def schur (KPP : ℝ → P →L[ℝ] P) (KPQ : ℝ → Q →L[ℝ] P) (KQP : ℝ → P →L[ℝ] Q)
    (KQQ : ℝ → Q →L[ℝ] Q) (t : ℝ) : P →L[ℝ] P :=
  KPP t - (KPQ t).comp ((Ring.inverse (KQQ t)).comp (KQP t))

/-- **Analyticity** (Proposition S2.9, first step). -/
theorem schur_analytic {KPP : ℝ → P →L[ℝ] P} {KPQ : ℝ → Q →L[ℝ] P} {KQP : ℝ → P →L[ℝ] Q}
    {KQQ : ℝ → Q →L[ℝ] Q} (hPP : AnalyticAt ℝ KPP 0) (hPQ : AnalyticAt ℝ KPQ 0)
    (hQP : AnalyticAt ℝ KQP 0) (hQQ : AnalyticAt ℝ KQQ 0) (hgap : IsUnit (KQQ 0)) :
    AnalyticAt ℝ (schur KPP KPQ KQP KQQ) 0 := by
  obtain ⟨u, hu⟩ := hgap
  have hinv : AnalyticAt ℝ (fun t => Ring.inverse (KQQ t)) 0 := by
    have := analyticAt_inverse (𝕜 := ℝ) u
    rw [hu] at this
    exact this.comp hQQ
  exact hPP.sub (analyticAt_comp_family hPQ (analyticAt_comp_family hinv hQP))

/-- **Matching** (Proposition S2.9, second step): after the zero- and two-derivative coefficients
`K⁽⁰⁾, K⁽²⁾` the remainder is `O(t²) = O(k⁴)`. -/
theorem schur_matching {KPP : ℝ → P →L[ℝ] P} {KPQ : ℝ → Q →L[ℝ] P} {KQP : ℝ → P →L[ℝ] Q}
    {KQQ : ℝ → Q →L[ℝ] Q} (hPP : AnalyticAt ℝ KPP 0) (hPQ : AnalyticAt ℝ KPQ 0)
    (hQP : AnalyticAt ℝ KQP 0) (hQQ : AnalyticAt ℝ KQQ 0) (hgap : IsUnit (KQQ 0)) :
    ∃ K0 K2 : P →L[ℝ] P,
      (fun t => schur KPP KPQ KQP KQQ t - K0 - t • K2) =O[𝓝 0] fun t => ‖t‖ ^ 2 := by
  obtain ⟨p, hp⟩ := schur_analytic hPP hPQ hQP hQQ hgap
  refine ⟨p 0 (fun _ => 1), p 1 (fun _ => 1), ?_⟩
  have h := hp.isBigO_sub_partialSum_pow 2
  refine h.congr_left (fun t => ?_)
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_range_zero]
  have h1 : (p 1 fun _ => t) = t • p 1 (fun _ => 1) := by
    have := (p 1).map_smul_univ (fun _ => t) (fun _ => (1 : ℝ))
    simp at this ⊢
  have h0 : (p 0 fun _ => t) = p 0 (fun _ => 1) := by
    congr 1; funext i; exact i.elim0
  rw [h0, h1]; abel

/-- **No new massless pole**: the Schur complement is continuous at `k² = 0`. -/
theorem schur_no_pole {KPP : ℝ → P →L[ℝ] P} {KPQ : ℝ → Q →L[ℝ] P} {KQP : ℝ → P →L[ℝ] Q}
    {KQQ : ℝ → Q →L[ℝ] Q} (hPP : AnalyticAt ℝ KPP 0) (hPQ : AnalyticAt ℝ KPQ 0)
    (hQP : AnalyticAt ℝ KQP 0) (hQQ : AnalyticAt ℝ KQQ 0) (hgap : IsUnit (KQQ 0)) :
    ContinuousAt (schur KPP KPQ KQP KQQ) 0 :=
  (schur_analytic hPP hPQ hQP hQQ hgap).continuousAt

/-- **The TT zero stays on the cone** (Proposition S2.9, zero-derivative step), block form: if the
zero-momentum blocks `K_PP(0)` and `K_QP(0)` vanish on `v`, so does `K_eff(0)`. -/
theorem schur_zero_of_blocks (KPP : ℝ → P →L[ℝ] P) (KPQ : ℝ → Q →L[ℝ] P) (KQP : ℝ → P →L[ℝ] Q)
    (KQQ : ℝ → Q →L[ℝ] Q) (v : P) (hPP : KPP 0 v = 0) (hQP : KQP 0 v = 0) :
    schur KPP KPQ KQP KQQ 0 v = 0 := by
  simp [schur, hPP, hQP]

/-- **The TT zero stays on the cone**, volume form: the zero-derivative TT part of `K_eff` is a
volume term `c • v` on the TT subspace `S` (a natural zero-derivative term), and its coefficient
is the cosmological one, which vanishes on the unmarked stationary state (row 1502, Paper I
`no_cosmological_term_flat`); then `K_eff(0)` annihilates `S`, and on `S` the Schur complement is
`O(k²)`, so the existing TT zero at `k² = 0` is kept. -/
theorem schur_tt_zero {KPP : ℝ → P →L[ℝ] P} {KPQ : ℝ → Q →L[ℝ] P} {KQP : ℝ → P →L[ℝ] Q}
    {KQQ : ℝ → Q →L[ℝ] Q} (hPP : AnalyticAt ℝ KPP 0) (hPQ : AnalyticAt ℝ KPQ 0)
    (hQP : AnalyticAt ℝ KQP 0) (hQQ : AnalyticAt ℝ KQQ 0) (hgap : IsUnit (KQQ 0))
    (S : Submodule ℝ P) (c : ℝ) (hvol : ∀ v ∈ S, schur KPP KPQ KQP KQQ 0 v = c • v) (hc : c = 0) :
    (∀ v ∈ S, schur KPP KPQ KQP KQQ 0 v = 0) ∧
      (fun t => schur KPP KPQ KQP KQQ t - schur KPP KPQ KQP KQQ 0) =O[𝓝 0] fun t => ‖t‖ := by
  refine ⟨fun v hv => by rw [hvol v hv, hc, zero_smul], ?_⟩
  obtain ⟨p, hp⟩ := schur_analytic hPP hPQ hQP hQQ hgap
  have h := hp.isBigO_sub_partialSum_pow 1
  simp only [pow_one] at h
  refine h.congr_left (fun t => ?_)
  simp only [zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ,
    Finset.sum_range_zero]
  rw [hp.coeff_zero]

/-- non-vacuity: `P = Q = ℝ`, `K_PP = t`, `K_PQ = K_QP = 1`, `K_QQ = 1 + t` (gap at `t = 0`). -/
theorem schur_nonvacuous :
    IsUnit ((fun t : ℝ => (1 + t) • ContinuousLinearMap.id ℝ ℝ) 0) ∧
    AnalyticAt ℝ (schur (fun t : ℝ => t • ContinuousLinearMap.id ℝ ℝ)
      (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => ContinuousLinearMap.id ℝ ℝ)
      (fun t => (1 + t) • ContinuousLinearMap.id ℝ ℝ)) 0 := by
  have hu : IsUnit ((fun t : ℝ => (1 + t) • ContinuousLinearMap.id ℝ ℝ) 0) := by
    simp only [add_zero, one_smul]; exact isUnit_one
  refine ⟨hu, schur_analytic ?_ analyticAt_const analyticAt_const ?_ hu⟩
  · exact analyticAt_id.smul analyticAt_const
  · exact (analyticAt_const.add analyticAt_id).smul analyticAt_const

end QEG.PaperII.SchurMatching
