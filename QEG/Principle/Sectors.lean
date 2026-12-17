module

public import QEG.Principle.SingleSubstrate

/-!
# Sectors of a single substrate

One substrate is presented through several aspects at once: the charts at a point, the increments
it records, a prepared ray, a phase cell, a primitive cube, and so on. A relabelling of the
substrate induces a relabelling of each aspect. This module makes that precise.

A *sector* of a single substrate `U` is a single substrate `V` together with a homomorphism `π`
from the relabellings of `U` to those of `V` that carries every stage of `U` onto the stage of
`V` with the same index, the reversal of `U` to the reversal of `V`, and the dilations of `U` to
those of `V`. The stage of `U` read in the sector is `stageMap π (U.stage n)`, and by the sector
property it is `V.stage n`; so whatever is forced at the stages of `V` is forced at the stages of
`U` read in the sector.

Two constructions produce single substrates with prescribed sectors: the product of two single
substrates (`SingleSubstrate.prod`, sectors `sectorFst`, `sectorSnd`) and the product of a family
(`SingleSubstrate.pi`, sectors `sectorEval`). Sectors compose (`Sector.comp`).
-/

@[expose] public section

namespace QEG.Principle

/-! ## Stages read through a homomorphism -/

section StageMap

variable {G H K : Type*} [Group G] [Group H] [Group K]

/-- The stage `S` read through `π`. -/
def stageMap (π : G →* H) (S : Stage G) : Stage H := ⟨S.Aut.map π⟩

theorem stage_ext {S T : Stage H} (h : S.Aut = T.Aut) : S = T := by
  cases S; cases T; cases h; rfl

theorem stageMap_comp (π : G →* H) (ρ : H →* K) (S : Stage G) :
    stageMap ρ (stageMap π S) = stageMap (ρ.comp π) S :=
  stage_ext (Subgroup.map_map _ _ _)

end StageMap

/-! ## Sectors -/

variable {G H K : Type*} [Group G] [Group H] [Group K]
  {R S T : Type*} [MulAction G R] [MulAction H S] [MulAction K T]

/-- `V` is a sector of `U`: the relabellings of `U` induce those of `V`, carrying stages, the
reversal and the dilations of `U` onto those of `V`. -/
structure Sector (U : SingleSubstrate G R) (V : SingleSubstrate H S) where
  /-- The relabelling of the sector induced by a relabelling of the substrate. -/
  proj : G →* H
  stage_eq : ∀ n, stageMap proj (U.stage n) = V.stage n
  reversal_eq : proj U.reversal = V.reversal
  dilation_eq : proj.comp U.dilation = V.dilation

namespace Sector

variable {U : SingleSubstrate G R} {V : SingleSubstrate H S} {W : SingleSubstrate K T}

/-- Sectors compose. -/
def comp (s : Sector U V) (t : Sector V W) : Sector U W where
  proj := t.proj.comp s.proj
  stage_eq n := by rw [← stageMap_comp, s.stage_eq, t.stage_eq]
  reversal_eq := by simp [s.reversal_eq, t.reversal_eq]
  dilation_eq := by rw [MonoidHom.comp_assoc, s.dilation_eq, t.dilation_eq]

theorem dilation_apply (s : Sector U V) (c : ℚˣ) : s.proj (U.dilation c) = V.dilation c :=
  DFunLike.congr_fun s.dilation_eq c

/-- The reversal of the substrate, read in a sector, belongs to every stage of the sector. -/
theorem reversal_mem (s : Sector U V) (n : ℕ) : V.reversal ∈ (V.stage n).Aut := by
  rw [← s.stage_eq n, ← s.reversal_eq]
  exact Subgroup.mem_map_of_mem _ ((U.mem_stage n _).mpr (U.reversal_fixes n))

end Sector

/-! ## The product of two single substrates -/

/-- Complete records of two aspects. -/
@[ext] structure PairRec (R S : Type*) where
  fst : R
  snd : S

instance : MulAction (G × H) (PairRec R S) where
  smul g r := ⟨g.1 • r.fst, g.2 • r.snd⟩
  one_smul r := PairRec.ext (one_smul G r.fst) (one_smul H r.snd)
  mul_smul g h r := PairRec.ext (mul_smul g.1 h.1 r.fst) (mul_smul g.2 h.2 r.snd)

theorem pairRec_smul (g : G × H) (r : PairRec R S) : g • r = ⟨g.1 • r.fst, g.2 • r.snd⟩ := rfl

theorem pairRec_smul_eq (g : G × H) (r : PairRec R S) :
    g • r = r ↔ g.1 • r.fst = r.fst ∧ g.2 • r.snd = r.snd := by
  rw [pairRec_smul]
  constructor
  · intro h; exact ⟨congrArg PairRec.fst h, congrArg PairRec.snd h⟩
  · rintro ⟨h1, h2⟩; exact PairRec.ext h1 h2

/-- The single substrate with two aspects. -/
def SingleSubstrate.prod (U : SingleSubstrate G R) (V : SingleSubstrate H S) :
    SingleSubstrate (G × H) (PairRec R S) where
  record n := ⟨U.record n, V.record n⟩
  uniform g := (pairRec_smul_eq _ _).mpr ⟨U.uniform g.1, V.uniform g.2⟩
  accumulate n g h := by
    rw [pairRec_smul_eq] at h ⊢
    exact ⟨U.accumulate n g.1 h.1, V.accumulate n g.2 h.2⟩
  reversal := (U.reversal, V.reversal)
  reversal_fixes n := (pairRec_smul_eq _ _).mpr ⟨U.reversal_fixes n, V.reversal_fixes n⟩
  dilation := U.dilation.prod V.dilation
  dilation_fixes n c := (pairRec_smul_eq _ _).mpr ⟨U.dilation_fixes n c, V.dilation_fixes n c⟩

theorem SingleSubstrate.mem_prod_stage (U : SingleSubstrate G R) (V : SingleSubstrate H S)
    (n : ℕ) (g : G × H) :
    g ∈ ((U.prod V).stage n).Aut ↔ g.1 ∈ (U.stage n).Aut ∧ g.2 ∈ (V.stage n).Aut := by
  rw [SingleSubstrate.mem_stage, U.mem_stage, V.mem_stage]
  exact pairRec_smul_eq _ _

/-- The first aspect is a sector. -/
def sectorFst (U : SingleSubstrate G R) (V : SingleSubstrate H S) : Sector (U.prod V) U where
  proj := MonoidHom.fst G H
  stage_eq n := by
    refine stage_ext (Subgroup.ext fun g => ⟨?_, fun hg => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact ((U.mem_prod_stage V n x).mp hx).1
    · exact ⟨(g, 1), (U.mem_prod_stage V n _).mpr ⟨hg, Subgroup.one_mem _⟩, rfl⟩
  reversal_eq := rfl
  dilation_eq := rfl

/-- The second aspect is a sector. -/
def sectorSnd (U : SingleSubstrate G R) (V : SingleSubstrate H S) : Sector (U.prod V) V where
  proj := MonoidHom.snd G H
  stage_eq n := by
    refine stage_ext (Subgroup.ext fun g => ⟨?_, fun hg => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact ((U.mem_prod_stage V n x).mp hx).2
    · exact ⟨(1, g), (U.mem_prod_stage V n _).mpr ⟨Subgroup.one_mem _, hg⟩, rfl⟩
  reversal_eq := rfl
  dilation_eq := rfl

/-! ## The product of a family of single substrates -/

section Pi

variable {I : Type*} {Gf : I → Type*} [∀ i, Group (Gf i)] {Rf : I → Type*}
  [∀ i, MulAction (Gf i) (Rf i)]

/-- The single substrate with one aspect for each index. -/
def SingleSubstrate.pi (U : ∀ i, SingleSubstrate (Gf i) (Rf i)) :
    SingleSubstrate (∀ i, Gf i) (∀ i, Rf i) where
  record n i := (U i).record n
  uniform g := funext fun i => (U i).uniform (g i)
  accumulate n g h := funext fun i => (U i).accumulate n (g i) (congrFun h i)
  reversal i := (U i).reversal
  reversal_fixes n := funext fun i => (U i).reversal_fixes n
  dilation := MonoidHom.pi fun i => (U i).dilation
  dilation_fixes n c := funext fun i => (U i).dilation_fixes n c

theorem SingleSubstrate.mem_pi_stage (U : ∀ i, SingleSubstrate (Gf i) (Rf i)) (n : ℕ)
    (g : ∀ i, Gf i) :
    g ∈ ((SingleSubstrate.pi U).stage n).Aut ↔ ∀ i, g i ∈ ((U i).stage n).Aut := by
  rw [SingleSubstrate.mem_stage]
  simp only [SingleSubstrate.mem_stage]
  exact funext_iff

/-- Each aspect of a family is a sector. -/
def sectorEval [DecidableEq I] (U : ∀ i, SingleSubstrate (Gf i) (Rf i)) (i : I) :
    Sector (SingleSubstrate.pi U) (U i) where
  proj := Pi.evalMonoidHom Gf i
  stage_eq n := by
    refine stage_ext (Subgroup.ext fun g => ⟨?_, fun hg => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact (SingleSubstrate.mem_pi_stage U n x).mp hx i
    · refine ⟨Pi.mulSingle i g, (SingleSubstrate.mem_pi_stage U n _).mpr fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa using hg
        · simp [hj]
      · simp
  reversal_eq := rfl
  dilation_eq := rfl

end Pi

end QEG.Principle
