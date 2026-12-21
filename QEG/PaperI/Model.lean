module

public import QEG.PaperI.Bridge
public import QEG.PaperI.Comparison

/-!
# Paper I: the model of the principle and its master theorems

`CarrierModel` is the formal reading of the single principle, entered once. It extends `Carrier`
(one bearer, its relabellings, its recorded distinctions; clauses (a), (b), (c), (e), (f) are
theorems of `Principle.lean`) by the data on which the paper's constructions act, each field being
a clause of the Proposition «Consequences of the single substrate» read on that datum:

* `V`: the chart of increments, on which the symmetries act (`IncrementAction`: the unmarked
  reversal is `v ↦ −v`, the common dilation is `v ↦ c v`);
* `χ`: the action of the symmetries on the value line of recorded scalars; the line carries no
  unit (clause (f)), so an automorphism changes values at most by a common positive factor;
* `F`: the primitive comparison, a recorded scalar of the stage (clause (a): its values are data
  of the record, so the automorphisms of the stage act on it only through the value line), of the
  regularity class `R_reg` (the analytic form of (a) and (c)), null on the null increment, not
  identically null, and realized at the first reversible grade (clause (d)).

Every theorem of this file has a `CarrierModel` (and standard cited facts) as its only hypotheses.
-/

@[expose] public section

namespace QEG.PaperI

open QEG QEG.Readings

/-- **The model of the single principle.** -/
structure CarrierModel extends Carrier where
  /-- The stage at which the constructions are carried out. -/
  n : ℕ
  /-- The chart of increments. -/
  V : Type
  [ng : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [nt : Nontrivial V]
  [act : MulAction toCarrier.Sym V]
  [inc : toCarrier.IncrementAction V]
  /-- The action of the symmetries on the unit-free value line. -/
  χ : toCarrier.Sym → ℝ
  χ_pos : ∀ s, 0 < χ s
  /-- The primitive comparison. -/
  F : V → ℝ
  /-- (a), (f): a recorded scalar on a unit-free value line. -/
  F_recorded : ∀ s ∈ (toCarrier.symStage n).Aut, ∀ v, F (s • v) = χ s * F v
  /-- `R_reg`: the comparison depends continuously on the increment. -/
  F_cont : Continuous F
  /-- No change, no comparison. -/
  F_null : F 0 = 0
  /-- A comparison is recorded. -/
  F_ne : F ≠ 0
  /-- (d): the primitive comparison is realized at the first reversible scalar grade. -/
  F_grade : ∃ k, GradeLE k F ∧
    ∀ k' (F' : V → ℝ), Reversible F' → GradeLE k' F' → F' ≠ 0 → k ≤ k'

attribute [instance] CarrierModel.ng CarrierModel.ns CarrierModel.fd CarrierModel.nt
  CarrierModel.act CarrierModel.inc

namespace CarrierModel

variable (M : CarrierModel)

/-- The comparison is a recorded scalar on a unit-free value line. -/
theorem F_unitFree : M.toCarrier.UnitFree M.n M.F :=
  fun s hs => ⟨M.χ s, M.χ_pos s, M.F_recorded s hs⟩

/-- **Reversal parity, derived.** -/
theorem F_reversible : Reversible M.F :=
  ⟨M.F_cont, M.F_null, M.toCarrier.unitFree_even M.F_unitFree⟩

/-- **The primitive comparison in the sense of (d).** -/
theorem F_primitive : PrimitiveComparison M.F :=
  ⟨M.F_reversible, M.F_ne, M.F_grade⟩

/-- **Master theorem 1: «Quadratic comparison».** The primitive comparison of the carrier is the
diagonal of a symmetric bilinear form, has refinement character `t²` (and positive degree from
the unit-free value line), and satisfies the parallelogram identity. -/
theorem quadratic_comparison :
    (∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, M.F v = B v v) ∧
      (∀ t v, M.F (t • v) = t ^ 2 * M.F v) ∧
      (∀ u v, M.F (u + v) + M.F (u - v) - 2 * M.F u - 2 * M.F v = 0) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 < t → ∀ v, M.F (t • v) = t ^ m * M.F v := by
  obtain ⟨hB, ht, hp⟩ := quadratic_comparison_from_d M.F_primitive
  refine ⟨hB, ht, hp, ?_⟩
  obtain ⟨w, hw⟩ := Function.ne_iff.mp M.F_ne
  exact (M.toCarrier.carrier_refinement_character M.F_unitFree M.F_cont M.F_null ⟨w, hw⟩).2

end CarrierModel

end QEG.PaperI
