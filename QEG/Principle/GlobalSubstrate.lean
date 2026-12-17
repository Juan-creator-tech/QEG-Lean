module

public import QEG.Principle.Sectors
public import QEG.Principle.LeviCivitaForced
public import QEG.Reciprocity
public import QEG.Principle.FrameSectors
public import QEG.Principle.ScaleSector
public import QEG.Principle.PortSectors

/-!
# One substrate: the identifications of Papers I–III at the stages of a single substrate

`qegSubstrate` is one single substrate whose sectors are the aspects used across Papers I–III:
the charts at a point, the recorded increments, the uniform presentations of increments in every
number, the zeros of a primitive response, the phase plane with its flow and polarization, the
transverse block in every dimension, the regions of one carrier, a prepared sector, the phase
cell, the primitive cube, the closed histories, the labels of any number of slots, spacetime
frames, spatial directions, regions of space, the common scale, the storage port, spacetime
configurations up to relabelling and positions of space with no origin. Each sector
is read through the homomorphism of relabellings it induces, and its stages are the stages of the
one substrate read in that sector (`Sector.stage_eq`).

`single_substrate_master` states, at every stage after the first change of this one substrate,
all the identifications of Papers I–III: the Levi-Civita connection, the metric, the pair grade,
one pole, the vacuum, `D = 4`, no cosmological term, one action unit, the Born rule, the Haar
conditional expectation, the endpoint determination and the second-depth defect. The stage
hypotheses of the metric chain (the reversal belongs to the stage) are discharged by the
reversal of the substrate.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings QEG.Master

/-! ## The metric at a stage containing the reversal -/

section Metric

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- **The metric at a stage.** At a stage containing the reversal, a physical pair response
vanishing at zero and in the pair grade is the diagonal of exactly one symmetric form. -/
theorem metric_selected_stage (S : Stage (W ≃ₗ[ℚ] W))
    (hrev : (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) ∈ S.Aut) (F : W → ℝ) (hF : Physical S F)
    (h0 : F 0 = 0) (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ B₀ : W →ₗ[ℚ] W →ₗ[ℚ] ℝ,
      Selected (fun B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ => (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v) B₀ := by
  obtain ⟨B₀, hsym, hdiag, -, hpol⟩ := chainA S hrev F hF h0 h3
  refine ⟨B₀, ⟨hsym, hdiag⟩, fun B ⟨hB, hBd⟩ => ?_⟩
  ext u v
  have hkey : ∀ C : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, C u v = C v u) →
      C u v = (C (u + v) (u + v) - C (u - v) (u - v)) / 4 := by
    intro C hC
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hC v u]
    ring
  rw [hkey B hB, ← hBd, ← hBd, ← hpol u v]

end Metric

/-! ## Closed histories -/

/-- The single substrate of closed histories: nothing is recorded about which history is which,
and the reversal of histories `rev` is the unmarked reversal. -/
def historySubstrate {Γ : Type} (rev : Equiv.Perm Γ) : SingleSubstrate (Equiv.Perm Γ) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := rev
  reversal_fixes _ := rfl
  dilation := 1
  dilation_fixes _ _ := rfl

/-- The relabelling modes of spacetime configurations at `D = 4`. -/
noncomputable def relabModes : AddSubgroup (QEG.Coupling.Config 4) :=
  AddSubgroup.closure (Set.range fun ξ : QEG.Coupling.TestParam 4 => QEG.Coupling.relabMode ξ.val)

/-- Positions of space with no origin: every translation is a relabelling. -/
def originSubstrate := relabSubstrate (⊤ : AddSubgroup (Fin 3 → ℝ))

/-! ## The substrate -/

section Global

variable (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W] [Module ℚ W]
  (k : ℝ) (ρ : Type) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ψ : E)
  {Γ : Type} (rev : Equiv.Perm Γ) (Hp : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

/-- **The single substrate of Papers I–III.** -/
noncomputable abbrev qegSubstrate :=
  (chartSubstrate (ι := ι)).prod ((incrementSubstrate W).prod
    ((SingleSubstrate.pi uniformSubstrate).prod (poleSubstrate.prod ((vacuumSubstrate k).prod
      ((SingleSubstrate.pi transverseSubstrate).prod ((regionSubstrate ρ).prod
        ((preparedSubstrate ψ).prod (phaseSubstrate.prod
          (cubeSubstrate.prod ((historySubstrate rev).prod
            ((SingleSubstrate.pi fun m => regionSubstrate (Fin m)).prod (frameSubstrate.prod
              (directionSubstrate.prod (regionSpaceSubstrate.prod (scaleSubstrate.prod ((SingleSubstrate.pi (portSubstrate (H := Hp))).prod ((relabSubstrate relabModes).prod originSubstrate)))))))))))))))))

/-! ### Its sectors -/

/-- The charts at a point. -/
noncomputable def sChart : Sector (qegSubstrate ι W k ρ ψ rev Hp) (chartSubstrate (ι := ι)) :=
  sectorFst _ _

/-- The recorded increments. -/
noncomputable def sInc : Sector (qegSubstrate ι W k ρ ψ rev Hp) (incrementSubstrate W) :=
  (sectorSnd _ _).comp (sectorFst _ _)

/-- The uniform presentation of `n` increments. -/
noncomputable def sUnif (n : ℕ) : Sector (qegSubstrate ι W k ρ ψ rev Hp) (uniformSubstrate n) :=
  (((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorFst _ _)).comp (sectorEval _ n)

/-- The zeros of a primitive response. -/
noncomputable def sPole : Sector (qegSubstrate ι W k ρ ψ rev Hp) poleSubstrate :=
  ((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _))).comp (sectorFst _ _)

/-- The phase plane with its flow and polarization. -/
noncomputable def sVac : Sector (qegSubstrate ι W k ρ ψ rev Hp) (vacuumSubstrate k) :=
  ((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorFst _ _)

/-- The transverse block in dimension `n`. -/
noncomputable def sRet (n : ℕ) : Sector (qegSubstrate ι W k ρ ψ rev Hp) (transverseSubstrate n) :=
  (((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp ((sectorFst _ _).comp (sectorEval _ n))

/-- The regions of one carrier. -/
noncomputable def sReg : Sector (qegSubstrate ι W k ρ ψ rev Hp) (regionSubstrate ρ) :=
  ((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorFst _ _)

/-- The prepared sector. -/
noncomputable def sBorn : Sector (qegSubstrate ι W k ρ ψ rev Hp) (preparedSubstrate ψ) :=
  (((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorFst _ _)

/-- The phase cell. -/
noncomputable def sPhase : Sector (qegSubstrate ι W k ρ ψ rev Hp) phaseSubstrate :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorFst _ _)

/-- The primitive cube. -/
noncomputable def sCube : Sector (qegSubstrate ι W k ρ ψ rev Hp) cubeSubstrate :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    ((sectorSnd _ _).comp (sectorFst _ _))

/-- Closed histories. -/
noncomputable def sHist : Sector (qegSubstrate ι W k ρ ψ rev Hp) (historySubstrate rev) :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorFst _ _))

/-- The labels of `m` slots. -/
noncomputable def sLabels (m : ℕ) : Sector (qegSubstrate ι W k ρ ψ rev Hp) (regionSubstrate (Fin m)) :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorFst _ _)).comp
      (sectorEval _ m))

/-- Spacetime frames. -/
noncomputable def sFrame : Sector (qegSubstrate ι W k ρ ψ rev Hp) frameSubstrate :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
      (sectorFst _ _))

/-- Spatial directions. -/
noncomputable def sDir : Sector (qegSubstrate ι W k ρ ψ rev Hp) directionSubstrate :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    ((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
      (sectorSnd _ _)).comp (sectorFst _ _))

/-- The tail of the substrate after the spatial directions. -/
noncomputable def sTail : Sector (qegSubstrate ι W k ρ ψ rev Hp)
    (regionSpaceSubstrate.prod (scaleSubstrate.prod ((SingleSubstrate.pi (portSubstrate (H := Hp))).prod
      ((relabSubstrate relabModes).prod originSubstrate)))) :=
  ((((((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (((((sectorSnd _ _).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
      ((sectorSnd _ _).comp (sectorSnd _ _)))

/-- Regions of space. -/
noncomputable def sSpace : Sector (qegSubstrate ι W k ρ ψ rev Hp) regionSpaceSubstrate :=
  (sTail ι W k ρ ψ rev Hp).comp (sectorFst _ _)

/-- The common scale. -/
noncomputable def sScale : Sector (qegSubstrate ι W k ρ ψ rev Hp) scaleSubstrate :=
  ((sTail ι W k ρ ψ rev Hp).comp (sectorSnd _ _)).comp (sectorFst _ _)

/-- The storage port, one factor for each determination. -/
noncomputable def sPort : Sector (qegSubstrate ι W k ρ ψ rev Hp)
    (SingleSubstrate.pi (portSubstrate (H := Hp))) :=
  (((sTail ι W k ρ ψ rev Hp).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp (sectorFst _ _)

/-- Spacetime configurations up to relabelling. -/
noncomputable def sRelab : Sector (qegSubstrate ι W k ρ ψ rev Hp) (relabSubstrate relabModes) :=
  ((((sTail ι W k ρ ψ rev Hp).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorFst _ _)

/-- Positions of space with no origin. -/
noncomputable def sOrigin : Sector (qegSubstrate ι W k ρ ψ rev Hp) originSubstrate :=
  ((((sTail ι W k ρ ψ rev Hp).comp (sectorSnd _ _)).comp (sectorSnd _ _)).comp
    (sectorSnd _ _)).comp (sectorSnd _ _)

end Global

/-! ## The identifications at the stages of the one substrate -/

section Identifications

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W] [Module ℚ W]
  {k : ℝ} {ρ : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ψ : E}
  {Γ : Type} {rev : Equiv.Perm Γ} {Hp : Type} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp]

local notation "Q" => qegSubstrate ι W k ρ ψ rev Hp

theorem qeg_levi_civita (n : ℕ) :
    Forced (stageMap (sChart ι W k ρ ψ rev Hp).proj ((Q).stage n)) (fun _ : ConnRule ι => True)
      lcRule := by
  rw [(sChart ι W k ρ ψ rev Hp).stage_eq]; exact levi_civita_forced_substrate n

theorem qeg_reversal_increments (n : ℕ) :
    (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) ∈ (stageMap (sInc ι W k ρ ψ rev Hp).proj ((Q).stage n)).Aut := by
  rw [(sInc ι W k ρ ψ rev Hp).stage_eq]; exact (sInc ι W k ρ ψ rev Hp).reversal_mem n

theorem qeg_metric (n : ℕ) (F : W → ℝ)
    (hF : Physical (stageMap (sInc ι W k ρ ψ rev Hp).proj ((Q).stage n)) F) (h0 : F 0 = 0)
    (h3 : ∀ z u v w, thirdDiffQ F z u v w = 0) :
    ∃ B₀ : W →ₗ[ℚ] W →ₗ[ℚ] ℝ,
      Selected (fun B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ => (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v) B₀ :=
  metric_selected_stage _ (qeg_reversal_increments n) F hF h0 h3

theorem qeg_pair_grade (n : ℕ) :
    Selected (fun d => 2 ≤ d ∧ ∀ m, DeterminedByRecords
      (stageMap (sUnif ι W k ρ ψ rev Hp m).proj ((Q).stage n)) (Set.univ : Set (Form m d))) 2 := by
  simp only [Sector.stage_eq]
  exact pair_grade_selected_substrate n

theorem qeg_one_pole (n : ℕ) :
    Selected (fun m => 1 ≤ m ∧
      DeterminedByRecords (stageMap (sPole ι W k ρ ψ rev Hp).proj ((Q).stage n)) (poleCand m)) 1 := by
  rw [(sPole ι W k ρ ψ rev Hp).stage_eq]; exact one_pole_selected_substrate n

theorem qeg_vacuum_preserves {n : ℕ} (hn : 1 ≤ n) :
    PreservesData k (stageMap (sVac ι W k ρ ψ rev Hp).proj ((Q).stage n)) := by
  rw [(sVac ι W k ρ ψ rev Hp).stage_eq]; exact vacuumSubstrate_preserves k hn

theorem qeg_vacuum (hk : k ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Selected (fun m : M4 => ∃ N : Cov, N.m = m ∧ QEG.VacuumPrimitive.Candidate k m ∧
      (vacuumClosureDerived k hk _ (qeg_vacuum_preserves (ι := ι) (W := W) (ρ := ρ) (ψ := ψ)
        (rev := rev) (Hp := Hp) hn)).Primitive N) 0 :=
  vacuum_selected hk _

theorem qeg_dimension (n : ℕ) :
    Selected (fun m => ∃ A : ReturnOp m,
      Physical (stageMap (sRet ι W k ρ ψ rev Hp m).proj ((Q).stage n)) A ∧ ReturnConditions A) 2 := by
  simp only [Sector.stage_eq]
  exact return_selected_substrate n


-- The group of the substrate is a product of sixteen factors; instance search needs room.
set_option synthInstance.maxHeartbeats 200000 in
/-- The character by which the relabellings of the substrate act on the cosmological
coefficient: the inverse of the scale read in the zeros. -/
noncomputable def cosmoChar (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W]
    [Module ℚ W] (k : ℝ) (ρ : Type) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : E) {Γ : Type} (rev : Equiv.Perm Γ) (Hp : Type) [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp] [CompleteSpace Hp] :=
  (invMonoidHom : ℝˣ →* ℝˣ).comp (sPole ι W k ρ ψ rev Hp).proj

theorem cosmoChar_dilation (c : ℚˣ) :
    (cosmoChar ι W k ρ ψ rev Hp ((Q).dilation c) : ℝ) = ((c : ℚ) : ℝ)⁻¹ := by
  simp [cosmoChar, Sector.dilation_apply, poleSubstrate]

theorem qeg_cosmological (n : ℕ) :
    @Forced _ _ QEG.PaperII.Cosmo (cosmoAction (cosmoChar ι W k ρ ψ rev Hp)) ((Q).stage n)
      (fun _ => True) ⟨0⟩ :=
  cosmological_forced_substrate _ _ cosmoChar_dilation n

theorem qeg_action_unit (i₀ : ρ) (ħ : ℝ) (n : ℕ) :
    Forced (stageMap (sReg ι W k ρ ψ rev Hp).proj ((Q).stage n))
      (fun a : UnitAssignment ρ => a.unit i₀ = ħ) ⟨fun _ => ħ⟩ := by
  rw [(sReg ι W k ρ ψ rev Hp).stage_eq]; exact action_unit_forced_substrate i₀ ħ n

theorem qeg_born [FiniteDimensional ℂ E] (hψ : ‖ψ‖ = 1) (hdim : 3 ≤ Module.finrank ℂ E)
    {n : ℕ} (hn : 1 ≤ n) :
    Forced (stageMap (sBorn ι W k ρ ψ rev Hp).proj ((Q).stage n)) (BornCompat ψ hψ)
      (bornWeight ψ) := by
  rw [(sBorn ι W k ρ ψ rev Hp).stage_eq]; exact born_forced_substrate ψ hψ hdim hn

theorem qeg_gluing (n : ℕ) :
    Forced (stageMap (sPhase ι W k ρ ψ rev Hp).proj ((Q).stage n)) GluingCompat
      ⟨⇑QEG.PaperIII.Phase.gluingMap⟩ := by
  rw [(sPhase ι W k ρ ψ rev Hp).stage_eq]; exact gluing_forced_substrate n

theorem qeg_endpoint {n : ℕ} (hn : 1 ≤ n) :
    Forced (stageMap (sCube ι W k ρ ψ rev Hp).proj ((Q).stage n)) EndpointCompat
      ⟨Real.sqrt (4 * Real.pi) • 1⟩ := by
  rw [(sCube ι W k ρ ψ rev Hp).stage_eq]; exact endpoint_forced_substrate hn

theorem qeg_metric_closed (n : ℕ) (F : W → ℝ) (hprim : (QEG.Forms.formClosure W).Primitive F)
    (hF : Physical (stageMap (sInc ι W k ρ ψ rev Hp).proj ((Q).stage n)) F) (h0 : F 0 = 0) :
    ∃ B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, F v = B v v) ∧
      (∀ u v, (F (u + v) - F (u - v)) / 4 = B u v) :=
  QEG.Forms.chainA_closed _ (qeg_reversal_increments n) F hprim hF h0

theorem qeg_circulation (n : ℕ) (A : Γ → ℝ) (hodd : ∀ γ, A (rev γ) = -A γ)
    (hphys : InvariantFun (stageMap (sHist ι W k ρ ψ rev Hp).proj ((Q).stage n)) A) (γ : Γ) :
    A γ = 0 := by
  have hrev : rev ∈ (stageMap (sHist ι W k ρ ψ rev Hp).proj ((Q).stage n)).Aut := by
    rw [(sHist ι W k ρ ψ rev Hp).stage_eq]; exact (sHist ι W k ρ ψ rev Hp).reversal_mem n
  exact circulation_zero _ rev hrev A hodd hphys γ

/-- **The single-substrate master theorem.** At every stage after the first change of the one
substrate `qegSubstrate`, read in its sectors, the identifications of Papers I–III are the
candidates the principle leaves. -/
theorem single_substrate_master [FiniteDimensional ℂ E] (hψ : ‖ψ‖ = 1)
    (hdim : 3 ≤ Module.finrank ℂ E) (hk : k ≠ 0) (i₀ : ρ) (ħ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    -- Paper I: the Levi-Civita connection
    Forced (stageMap (sChart ι W k ρ ψ rev Hp).proj ((Q).stage n)) (fun _ : ConnRule ι => True)
      lcRule ∧
    -- Paper I: the metric
    (∀ F : W → ℝ, Physical (stageMap (sInc ι W k ρ ψ rev Hp).proj ((Q).stage n)) F → F 0 = 0 →
      (∀ z u v w, thirdDiffQ F z u v w = 0) →
      ∃ B₀ : W →ₗ[ℚ] W →ₗ[ℚ] ℝ,
        Selected (fun B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ => (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v)
          B₀) ∧
    -- Paper I: the pair grade
    Selected (fun d => 2 ≤ d ∧ ∀ m, DeterminedByRecords
      (stageMap (sUnif ι W k ρ ψ rev Hp m).proj ((Q).stage n)) (Set.univ : Set (Form m d))) 2 ∧
    -- Paper I: one pole
    Selected (fun m => 1 ≤ m ∧
      DeterminedByRecords (stageMap (sPole ι W k ρ ψ rev Hp).proj ((Q).stage n)) (poleCand m)) 1 ∧
    -- Paper I: the vacuum
    Selected (fun m : M4 => ∃ N : Cov, N.m = m ∧ QEG.VacuumPrimitive.Candidate k m ∧
      (vacuumClosureDerived k hk _ (qeg_vacuum_preserves (ι := ι) (W := W) (ρ := ρ) (ψ := ψ)
        (rev := rev) (Hp := Hp) hn)).Primitive N) 0 ∧
    -- Paper I: `D = 4`
    Selected (fun m => ∃ A : ReturnOp m,
      Physical (stageMap (sRet ι W k ρ ψ rev Hp m).proj ((Q).stage n)) A ∧ ReturnConditions A) 2 ∧
    -- Paper I: zero circulation of an odd accumulated response
    (∀ A : Γ → ℝ, (∀ γ, A (rev γ) = -A γ) →
      InvariantFun (stageMap (sHist ι W k ρ ψ rev Hp).proj ((Q).stage n)) A → ∀ γ, A γ = 0) ∧
    -- Paper II: no cosmological term
    @Forced _ _ QEG.PaperII.Cosmo (cosmoAction (cosmoChar ι W k ρ ψ rev Hp)) ((Q).stage n)
      (fun _ => True) ⟨0⟩ ∧
    -- Paper II: one action unit
    Forced (stageMap (sReg ι W k ρ ψ rev Hp).proj ((Q).stage n))
      (fun a : UnitAssignment ρ => a.unit i₀ = ħ) ⟨fun _ => ħ⟩ ∧
    -- Paper III: the Born rule
    Forced (stageMap (sBorn ι W k ρ ψ rev Hp).proj ((Q).stage n)) (BornCompat ψ hψ) (bornWeight ψ) ∧
    -- Paper III: the Haar conditional expectation
    Forced (stageMap (sPhase ι W k ρ ψ rev Hp).proj ((Q).stage n)) GluingCompat
      ⟨⇑QEG.PaperIII.Phase.gluingMap⟩ ∧
    -- Paper III: the endpoint determination
    Forced (stageMap (sCube ι W k ρ ψ rev Hp).proj ((Q).stage n)) EndpointCompat
      ⟨Real.sqrt (4 * Real.pi) • 1⟩ ∧
    -- Paper III: the second-depth defect, on every nonzero sector
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V],
      Selected (fun γ : ℝ => ∃ D : V → V,
        (∀ y : V, ‖(1 / 4 : ℝ) • y‖ ^ 2 + ‖D y‖ ^ 2 = ‖y‖ ^ 2) ∧
          ∀ y : V, ‖D y‖ ^ 2 = γ * ‖y‖ ^ 2) (15 / 16)) :=
  ⟨qeg_levi_civita n, qeg_metric n, qeg_pair_grade n, qeg_one_pole n, qeg_vacuum hk hn,
    qeg_dimension n, fun A hodd hphys => qeg_circulation n A hodd hphys, qeg_cosmological n,
    qeg_action_unit i₀ ħ n, qeg_born hψ hdim hn,
    qeg_gluing n, qeg_endpoint hn, fun _ _ _ _ => quarter_defect_selected⟩

/-- The hypotheses of the master theorem are met: a unit ray in three complex dimensions. -/
theorem master_hypotheses_met :
    ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℂ) : EuclideanSpace ℂ (Fin 3))‖ = 1 ∧
      3 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) := by
  simp

end Identifications

end QEG.Principle
