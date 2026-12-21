module

public import QEG.PaperI.Model

/-!
# Paper I, Supplement, Theorem «A witness of the hypothesis class»: the model of the principle is
realizable

An explicit `CarrierModel`: trivial relabellings, a one-dimensional chart of increments on which
reversal acts by `−1` and the dilation by `c`, the comparison `F(v) = v²/2` (value-line character
`c²`), configurations `ℝ` with the zero response. Every field of the model holds, so the master
theorems are not vacuous.
-/

@[expose] public section

namespace QEG.PaperI.Witness

open QEG

/-- The witness carrier. -/
abbrev carrier : Carrier where
  G := Unit
  Pres := ℝ
  actP := { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  Dist := Unit
  actD := inferInstance
  chg := fun _ => ()

/-- The factor `±c` of a symmetry on increments. -/
noncomputable def fac : carrier.Sym →* ℝ where
  toFun s := ((s.2.1 : ℤ) : ℝ) * ((s.2.2 : ℚ) : ℝ)
  map_one' := by simp
  map_mul' s t := by
    simp only [Prod.snd_mul, Prod.fst_mul, Units.val_mul, Int.cast_mul, Rat.cast_mul]
    ring

/-- The symmetries act on increments by `±c`. -/
noncomputable instance actV : MulAction carrier.Sym ℝ := MulAction.compHom ℝ fac

theorem smul_def (s : carrier.Sym) (v : ℝ) :
    s • v = (((s.2.1 : ℤ) : ℝ) * ((s.2.2 : ℚ) : ℝ)) * v := rfl

instance incV : carrier.IncrementAction ℝ where
  rev v := by
    rw [smul_def]; simp [Carrier.reversal]
  dil c v := by
    rw [smul_def]; simp [Carrier.dilation, smul_eq_mul]

theorem grade_two : GradeLE 2 (fun v : ℝ => v ^ 2 / 2) := by
  intro us hus z
  match us, hus with
  | [a, b, c], _ => simp only [iterDiff]; ring

theorem unit_sq_pos (s : carrier.Sym) : 0 < (((s.2.2 : ℚ) : ℝ)) ^ 2 := by
  have : ((s.2.2 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast s.2.2.ne_zero
  positivity

/-- **The witness model.** -/
noncomputable def model : CarrierModel where
  toCarrier := carrier
  n := 0
  V := ℝ
  act := actV
  inc := incV
  χ s := (((s.2.2 : ℚ) : ℝ)) ^ 2
  χ_pos := unit_sq_pos
  F v := v ^ 2 / 2
  F_recorded s _ v := by
    rw [smul_def]
    have : (((s.2.1 : ℤ) : ℝ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or s.2.1 with h | h <;> simp [h]
    calc ((((s.2.1 : ℤ) : ℝ) * ((s.2.2 : ℚ) : ℝ)) * v) ^ 2 / 2
        = (((s.2.1 : ℤ) : ℝ)) ^ 2 * ((((s.2.2 : ℚ) : ℝ)) ^ 2 * (v ^ 2 / 2)) := by ring
      _ = _ := by rw [this, one_mul]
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
  cg := (inferInstance : NormedAddCommGroup ℝ)
  cs := (inferInstance : NormedSpace ℝ ℝ)
  relab := 1
  relab_smul g x := rfl
  resp := fun _ => 0
  Reg := {0}ᶜ
  Reg_open := isOpen_compl_singleton
  Reg_cone := fun t ht G hG => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hG ⊢
    exact smul_ne_zero ht.ne' hG
  zero_not_reg := by simp
  resp_cont := continuous_const.continuousOn
  resp_recorded := fun _ _ _ => rfl
  circ_recorded := ⟨fun _ => 0, fun a _ b _ c _ => by simp [triCirc, segInt]⟩

/-- The master theorems apply to the witness: its comparison is the quadratic form `v²/2`. -/
theorem witness_quadratic : ∃ B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧
    ∀ v, model.F v = B v v :=
  model.quadratic_comparison.1

end QEG.PaperI.Witness
