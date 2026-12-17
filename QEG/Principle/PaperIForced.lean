module

public import QEG.Principle.SingleSubstrate
public import QEG.Substrate
public import QEG.ReadingsGrades
public import QEG.PaperII.Cosmological
public import QEG.PaperII.ScalingGluing

/-!
# The identifications of the generation papers as forced choices

Each physical identification of the first two papers is restated as the unique candidate that
the clauses of the single-substrate principle leave. Where the candidates carry a group action
the statement is `Forced` at the stage of the record; where the clause enters through a closure
predicate already derived from the principle (determination by records, primitivity, a
persistent return) the statement is `Selected` by that predicate.

* `pair_grade_selected`: the primitive comparison has grade `2`.
* `metric_forced`: a generated, record-determined pair response with `F 0 = 0` has exactly one
  symmetric bilinear form with diagonal `F`, the metric.
* `one_pole_selected`: a primitive realization with a zero has exactly one.
* `vacuum_selected`: at every stage preserving the recorded data, the primitive covariance is the
  vacuum.
* `return_selected`: a persistent return exists only in transverse dimension `2`, so `D = 4`.
* `cosmological_forced`: on the unmarked carrier the cosmological coefficient is `0`.
* `action_unit_selected`: a connected carrier has one central action character.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings QEG.Forms QEG.Substrate QEG.Master

/-- **The pair grade.** Among the grades at least `2`, the pair grade is the only one whose
classes are determined by countable records. -/
theorem pair_grade_selected : Selected (fun d => 2 ≤ d ∧ Determined d) 2 :=
  ⟨⟨le_rfl, minimal_determined_grade.1⟩, fun d ⟨h2, hd⟩ => by
    by_contra hne
    exact minimal_determined_grade.2 d (by omega) hd⟩

section Metric

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {R : Type*} [MulAction (W ≃ₗ[ℚ] W) R]

/-- **The metric.** A pair response generated from a reversal-invariant record, with determined
composite grade and `F 0 = 0`, has exactly one symmetric bilinear form with diagonal `F`. -/
theorem metric_forced (r : R) (hrev : (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) • r = r)
    (F : W → ℝ) (hgen : Generated (W ≃ₗ[ℚ] W) r F) (hdet : Determined (compGrade F))
    (h0 : F 0 = 0) :
    ∃ B₀ : W →ₗ[ℚ] W →ₗ[ℚ] ℝ,
      Selected (fun B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ => (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v) B₀ := by
  obtain ⟨B₀, hsym, hdiag, -⟩ := metric_of_generation r hrev F hgen hdet h0
  refine ⟨B₀, ⟨hsym, hdiag⟩, fun B ⟨hB, hBd⟩ => ?_⟩
  ext u v
  have key : ∀ C : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, C u v = C v u) →
      C u v = (C (u + v) (u + v) - C (u - v) (u - v)) / 4 := by
    intro C hC
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hC v u]
    ring
  rw [key B hB, key B₀ hsym, ← hBd, ← hBd, hdiag, hdiag]

end Metric

/-- **One pole.** Among the lengths of primitive realizations with at least one zero, `1` is the
only one. -/
theorem one_pole_selected :
    Selected (fun n => 1 ≤ n ∧ ∃ z : Zeros, poleClosureDerived.Primitive z ∧ z.zs.length = n) 1 :=
  ⟨⟨le_rfl, ⟨[1]⟩, one_pole_derived_witness, rfl⟩, fun n ⟨hn, z, hz, hl⟩ => by
    rw [← hl]; exact one_pole_derived z hz (hl ▸ hn)⟩

section Vacuum

open Matrix QEG.Vacuum QEG.VacuumPrimitive

/-- **The vacuum.** At every stage whose automorphisms preserve the recorded flow and
polarization, the only covariance that is a candidate and primitive is `0`. -/
theorem vacuum_selected {k : ℝ} (hk : k ≠ 0) {S : Stage M4ˣ} (hS : PreservesData k S) :
    Selected (fun m : M4 => ∃ N : Cov, N.m = m ∧ Candidate k m ∧
      (vacuumClosureDerived k hk S hS).Primitive N) 0 := by
  have hg0 : VacuumPrimitive.grade k (0 : M4) = 0 := by simp [VacuumPrimitive.grade, occ]
  refine ⟨⟨⟨0⟩, rfl, ⟨⟨by simp, by simp, by simp⟩, by simp [occ], by simp [occ]⟩, hg0, ?_⟩,
    fun m ⟨N, hN, hc, hp⟩ => ?_⟩
  · change DeterminedByRecords _ (vacCand k (VacuumPrimitive.grade k (0 : M4)))
    rw [hg0]
    exact (vacuum_determined_iff hk hS 0).mpr rfl
  · rw [← hN]; exact vacuum_primitive_derived hk hS N (hN ▸ hc) hp

end Vacuum

/-- **The dimension.** Among transverse dimensions, `2` is the only one carrying a persistent
return, so the carrier has `D = 4`. -/
theorem return_selected : Selected PersistentReturn 2 :=
  ⟨return_two, fun n h => (return_iff n).mp h⟩

/-- **No cosmological term.** On a record fixed by the positive dilations (no dimensional ruler),
the cosmological coefficient `0` is the only one physical at the stage of the record. -/
theorem cosmological_forced {R : Type*} [MulAction ℝˣ R] {r : R}
    (hr : ∀ k ∈ Units.posSubgroup ℝ, k • r = r) :
    Forced (stageOf ℝˣ r) (fun _ : QEG.PaperII.Cosmo => True) (⟨0⟩ : QEG.PaperII.Cosmo) := by
  refine ⟨fun g _ => ?_, trivial, fun c hc _ => ?_⟩
  · ext; change ((g : ℝ))⁻¹ * 0 = 0; simp
  · have h := QEG.PaperII.cosmological_zero_of_unitfree hr c.lam
      ((physical_iff_generated r (⟨c.lam⟩ : QEG.PaperII.Cosmo)).mp hc)
    ext; exact h

/-- **One action unit.** On a connected carrier, any nonzero action unit whose central character
agrees near the identity with that of `ħ` is `ħ`. -/
theorem action_unit_selected {ħ : ℝ} (h : ħ ≠ 0) :
    Selected (fun ħ' : ℝ => ħ' ≠ 0 ∧ ∀ᶠ s : ℝ in nhds (0 : ℝ),
      Complex.exp ((Complex.I / ħ) * (s : ℂ)) = Complex.exp ((Complex.I / ħ') * (s : ℂ))) ħ :=
  ⟨⟨h, Filter.Eventually.of_forall fun _ => rfl⟩,
    fun _ ⟨h', he⟩ => (QEG.PaperII.Scaling.single_action_character h h' he).symm⟩

end QEG.Principle
