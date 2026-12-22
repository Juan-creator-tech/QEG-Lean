module

public import QEG.PaperI.Model

/-!
# Paper I, Supplement, Theorem «A witness of the hypothesis class»: the model of the principle is
realizable

An explicit `CarrierModel`: the line as chart of increments with the comparison `F(v) = v²`, and the
plane as configurations, relabelled by `x ↦ ±x`, with the nonzero response `G ↦ G · h`. The postulate
holds for it (`plane_single`), so the theorems on a `CarrierModel` are not vacuous.
-/

@[expose] public section

namespace QEG.PaperI.Witness

open QEG

/-- The witness carrier. -/
abbrev carrier : Carrier where
  G := ℤˣ
  Pres := ℝ × ℝ
  actP := inferInstance
  Dist := Unit
  actD := { smul := fun _ d => d, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  chg := fun _ => ()

theorem grade_two : GradeLE 2 (fun v : ℝ => v ^ 2) := by
  intro us hus z
  match us, hus with
  | [a, b, c], _ => simp only [iterDiff]; ring

/-- The relabelling `x ↦ ±x` of the configurations. -/
noncomputable def relab : ℤˣ →* (ℝ × ℝ →L[ℝ] ℝ × ℝ) where
  toFun e := ((e : ℤ) : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  map_one' := by simp; rfl
  map_mul' e f := by
    refine ContinuousLinearMap.ext fun x => ?_
    change (((e * f : ℤˣ) : ℤ) : ℝ) • x = ((e : ℤ) : ℝ) • ((f : ℤ) : ℝ) • x
    rw [smul_smul]; push_cast; rfl

theorem relab_apply (e : ℤˣ) (x : ℝ × ℝ) : relab e x = e • x := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp [relab]

/-- **The witness model.** -/
noncomputable def model : CarrierModel where
  toCarrier := carrier
  Bearer := Unit
  V := ℝ
  F v := v ^ 2
  F_cont := by fun_prop
  F_null := by simp
  F_ne := by
    intro h; have := congrFun h 1; norm_num at this
  F_grade := ⟨2, grade_two, fun k' F' hF' hk' hne => by
    by_contra hlt
    push Not at hlt
    have h1 : GradeLE 1 F' := by
      interval_cases k'
      · exact hk'.succ
      · exact hk'
    exact hne (reversible_grade_one_zero hF' h1)⟩
  cg := (inferInstance : NormedAddCommGroup (ℝ × ℝ))
  cs := (inferInstance : NormedSpace ℝ (ℝ × ℝ))
  relab := relab
  relab_smul g x := (relab_apply g x).symm
  resp := planeResp
  Reg := {0}ᶜ
  Reg_open := isOpen_compl_singleton
  Reg_cone := fun t ht G hG => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hG ⊢
    exact smul_ne_zero ht.ne' hG
  zero_not_reg := by simp
  resp_cont := planeResp_continuous.continuousOn
  single := plane_single _ _

/-- The master theorems apply to the witness: its comparison is the quadratic form `v²`. -/
theorem witness_quadratic : ∃ B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
    ∀ v, model.F v = B v v :=
  model.quadratic_comparison.1

end QEG.PaperI.Witness
