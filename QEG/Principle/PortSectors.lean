module

public import QEG.Principle.SingleSubstrate
public import QEG.PaperII.Quartic
public import QEG.Coupling

/-!
# Sectors of the storage port and of configurations up to relabelling

* `portSubstrate D`: the isometries of the storage port; before any change nothing is recorded
  (the zero vector), afterwards the determination `D`, read as its Riesz vector.
* `relabSubstrate M`: the translations of configurations; before any change nothing is
  recorded, afterwards the class of configurations modulo the subgroup `M` of relabellings
  (`relab_mem_stage`: every element of `M` belongs to every later stage).
-/

@[expose] public section

namespace QEG.Principle

/-! ## The port of a determination -/


section Port

open QEG.PaperII.Quartic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Vectors of the port, moved by its isometries. -/
@[ext] structure PortVec (H : Type*) where
  /-- The vector. -/
  v : H

instance : MulAction (H ≃ₗᵢ[ℝ] H) (PortVec H) where
  smul R x := ⟨R x.v⟩
  one_smul x := rfl
  mul_smul R S x := rfl

theorem portVec_smul (R : H ≃ₗᵢ[ℝ] H) (x : PortVec H) : (R • x).v = R x.v := rfl

/-- The port substrate: before any change nothing is recorded (the zero vector), afterwards the
determination `D`, read as its Riesz vector. -/
noncomputable def portSubstrate (D : StrongDual ℝ H) : SingleSubstrate (H ≃ₗᵢ[ℝ] H) (PortVec H) where
  record n := if n = 0 then ⟨0⟩ else ⟨rieszVec D⟩
  uniform g := by ext; simp [portVec_smul]
  accumulate n g _ := by
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]; ext; simp [portVec_smul]
    · simpa [h0] using ‹g • _ = _›
  reversal := 1
  reversal_fixes _ := one_smul _ _
  dilation := 1
  dilation_fixes _ _ := one_smul _ _

end Port

/-! ## Configurations modulo relabelling -/


section Relabelling

variable {V : Type*} [AddCommGroup V]

/-- A predicate on configurations, moved by translations. -/
@[ext] structure ConfigPred (V : Type*) where
  /-- Membership. -/
  mem : V → Prop

instance : MulAction (Multiplicative V) (ConfigPred V) where
  smul g P := ⟨fun h => P.mem (h - Multiplicative.toAdd g)⟩
  one_smul P := by
    ext h
    show P.mem (h - Multiplicative.toAdd 1) ↔ P.mem h
    simp
  mul_smul g g' P := by
    ext h
    show P.mem (h - Multiplicative.toAdd (g * g')) ↔
      P.mem (h - Multiplicative.toAdd g - Multiplicative.toAdd g')
    rw [toAdd_mul, sub_sub]

theorem configPred_smul (g : Multiplicative V) (P : ConfigPred V) (h : V) :
    (g • P).mem h = P.mem (h - Multiplicative.toAdd g) := rfl

/-- The relabelling substrate: before any change nothing is recorded, afterwards the class of
configurations modulo the subgroup `M` of relabellings. -/
def relabSubstrate (M : AddSubgroup V) : SingleSubstrate (Multiplicative V) (ConfigPred V) where
  record n := if n = 0 then ⟨fun _ => True⟩ else ⟨fun h => h ∈ M⟩
  uniform g := by ext h; simp [configPred_smul]
  accumulate n g _ := by
    by_cases h0 : n = 0
    · simp only [h0, ↓reduceIte]; ext h; simp [configPred_smul]
    · simpa [h0] using ‹g • _ = _›
  reversal := 1
  reversal_fixes _ := one_smul _ _
  dilation := 1
  dilation_fixes _ _ := one_smul _ _

/-- A translation by an element of `M` belongs to every stage after the first change. -/
theorem relab_mem_stage (M : AddSubgroup V) {n : ℕ} (hn : 1 ≤ n) {v : V} (hv : v ∈ M) :
    Multiplicative.ofAdd v ∈ ((relabSubstrate M).stage n).Aut := by
  have hn0 : n ≠ 0 := by omega
  rw [SingleSubstrate.mem_stage]
  simp only [relabSubstrate, hn0, ↓reduceIte]
  ext h
  simp only [configPred_smul, toAdd_ofAdd]
  constructor
  · intro hh; simpa using M.add_mem hh hv
  · intro hh; exact M.sub_mem hh hv

end Relabelling


end QEG.Principle
