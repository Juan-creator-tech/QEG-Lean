module

public import QEG.Principle.BornForced
public import QEG.Principle.GluingForced
public import QEG.Principle.EndpointForced
public import QEG.Principle.PaperIForced

/-!
# The forced identifications at the stages of single substrates

Each forced identification is stated at a stage of a `SingleSubstrate`, so that the properties
of the record it uses come from the clauses of the principle and not from hypotheses.

* The prepared sector (`preparedSubstrate`): nothing is recorded before the preparation, the
  prepared ray afterwards. The Born weight is forced at every stage after the preparation.
* The phase cell (`phaseSubstrate`): the record is the complex structure; the reversal is `-1`.
  The gluing map is forced at every stage.
* The primitive cube (`cubeSubstrate`): nothing is recorded before the first change, the face
  directions afterwards; the reversal is the point reflection and the dilations are the scalar
  frames. The endpoint determination `J_∂` is forced at every stage after the first change.
* Any single substrate whose relabellings act on the cosmological coefficient through a
  character of weight `-1` under the dilations of clause (f): the coefficient `0` is forced at
  every stage (`cosmological_forced_substrate`).
* Any single substrate on recorded increments whose unmarked reversal is `-1`: the metric is the
  unique symmetric form with diagonal the physical pair response (`metric_forced_substrate`).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings

/-! ## The prepared sector -/

section Prepared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The single substrate of a prepared sector. Before the preparation nothing is recorded (the
zero vector); afterwards the prepared ray. A prepared ray carries neither an orientation of
history nor a length, so the reversal and the dilations act on it as the identity. -/
noncomputable def preparedSubstrate (ψ : E) : SingleSubstrate (E ≃ₗᵢ[ℂ] E) E where
  record n := if n = 0 then 0 else ψ
  uniform g := by simp only [↓reduceIte]; exact map_zero g
  accumulate n g h := by
    rcases n with _ | n
    · simp only [↓reduceIte]; exact map_zero g
    · simpa using h
  reversal := 1
  reversal_fixes _ := one_smul _ _
  dilation := 1
  dilation_fixes _ _ := one_smul _ _

omit [FiniteDimensional ℂ E] in
theorem preparedSubstrate_record {ψ : E} {n : ℕ} (hn : 1 ≤ n) :
    (preparedSubstrate ψ).record n = ψ := by
  have : n ≠ 0 := by omega
  simp [preparedSubstrate, this]

/-- **Born at the stages of the prepared sector.** -/
theorem born_forced_substrate (ψ : E) (hψ : ‖ψ‖ = 1) (hdim : 3 ≤ Module.finrank ℂ E) {n : ℕ}
    (hn : 1 ≤ n) :
    Forced ((preparedSubstrate ψ).stage n) (BornCompat ψ hψ) (bornWeight ψ) := by
  unfold SingleSubstrate.stage
  rw [preparedSubstrate_record hn]
  exact born_forced ψ hψ hdim

/-- Born at any stage of any single substrate whose complete record is the prepared ray. -/
theorem born_forced_of_record (U : SingleSubstrate (E ≃ₗᵢ[ℂ] E) E) {n : ℕ} {ψ : E}
    (hrec : U.record n = ψ) (hψ : ‖ψ‖ = 1) (hdim : 3 ≤ Module.finrank ℂ E) :
    Forced (U.stage n) (BornCompat ψ hψ) (bornWeight ψ) := by
  unfold SingleSubstrate.stage
  rw [hrec]
  exact born_forced ψ hψ hdim

end Prepared

/-! ## The phase cell -/

section Phase

open QEG.PaperIII.Phase Matrix

/-- The reversal of the phase cell, `-1`. -/
def negU2 : U2 := ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩

/-- The single substrate of the phase cell: the record is the complex structure at every stage. -/
noncomputable def phaseSubstrate : SingleSubstrate U2 (W →ₗ[ℝ] W) where
  record _ := QEG.PaperIII.Phase.J
  uniform g := conjU_J g.val g.property
  accumulate _ _ h := h
  reversal := negU2
  reversal_fixes _ := conjU_J negU2.val negU2.property
  dilation := 1
  dilation_fixes _ _ := one_smul _ _

/-- **The gluing map at every stage of the phase cell.** -/
theorem gluing_forced_substrate (n : ℕ) :
    Forced (phaseSubstrate.stage n) GluingCompat ⟨⇑QEG.PaperIII.Phase.gluingMap⟩ :=
  gluing_forced

end Phase

/-! ## The primitive cube -/

section Cube

open Matrix QEG.PaperIII.Cube

/-- The empty record. -/
def noRecord : CubeRecord := ⟨∅⟩

theorem fixes_noRecord (g : M3ˣ) : g • noRecord = noRecord := by
  refine CubeRecord.ext ?_
  rw [cube_smul_normals]
  simp [noRecord]

/-- The scalar frame of a nonzero rational dilation. -/
noncomputable def scalarFrame : ℚˣ →* M3ˣ :=
  Units.map ((algebraMap ℚ M3 : ℚ →+* M3) : ℚ →* M3)

theorem scalarFrame_val (c : ℚˣ) : ((scalarFrame c : M3ˣ) : M3) = ((c : ℚ) : ℝ) • 1 := by
  simp only [scalarFrame, Units.coe_map, MonoidHom.coe_ofClass, Algebra.algebraMap_eq_smul_one]
  exact (Rat.cast_smul_eq_qsmul ℝ (c : ℚ) (1 : M3)).symm

theorem scalar_mulVec_normals (a : ℝ) (ha : a ≠ 0) (v : Fin 3 → ℝ) (hv : v ∈ cubeNormals) :
    (a • (1 : M3)) *ᵥ v ∈ cubeNormals := by
  obtain ⟨i, hi, h0⟩ := hv
  refine ⟨i, ?_, fun j hj => ?_⟩
  · simp [smul_mulVec, hi, ha]
  · simp [smul_mulVec, h0 j hj]

theorem dilation_fixes_cube (c : ℚˣ) : scalarFrame c • cube = cube := by
  have hc : ((c : ℚ) : ℝ) ≠ 0 := by exact_mod_cast c.ne_zero
  apply fixes_cube
  · intro v hv; rw [scalarFrame_val]; exact scalar_mulVec_normals _ hc v hv
  · intro v hv
    rw [← map_inv, scalarFrame_val]
    exact scalar_mulVec_normals _ (by exact_mod_cast (c⁻¹).ne_zero) v hv

theorem reversal_fixes_cube : (-1 : M3ˣ) • cube = cube := by
  have h : ∀ v ∈ cubeNormals, ((-1 : M3ˣ) : M3) *ᵥ v ∈ cubeNormals := by
    intro v hv
    have := scalar_mulVec_normals (-1) (by norm_num) v hv
    simpa using this
  exact fixes_cube _ h (by rw [inv_neg, inv_one]; exact h)

/-- The single substrate of the primitive cube. Before the first change nothing is recorded;
afterwards the face directions. The reversal is the point reflection, the dilations are the
scalar frames. -/
noncomputable def cubeSubstrate : SingleSubstrate M3ˣ CubeRecord where
  record n := if n = 0 then noRecord else cube
  uniform g := by simp only [↓reduceIte]; exact fixes_noRecord g
  accumulate n g h := by
    rcases n with _ | n
    · simp only [↓reduceIte]; exact fixes_noRecord g
    · simpa using h
  reversal := -1
  reversal_fixes n := by
    rcases n with _ | n
    · simp only [↓reduceIte]; exact fixes_noRecord _
    · simpa using reversal_fixes_cube
  dilation := scalarFrame
  dilation_fixes n c := by
    rcases n with _ | n
    · simp only [↓reduceIte]; exact fixes_noRecord _
    · simpa using dilation_fixes_cube c

/-- **The endpoint determination at every stage of the cube after the first change.** -/
theorem endpoint_forced_substrate {n : ℕ} (hn : 1 ≤ n) :
    Forced (cubeSubstrate.stage n) EndpointCompat ⟨Real.sqrt (4 * Real.pi) • 1⟩ := by
  have : cubeSubstrate.record n = cube := by
    have hn0 : n ≠ 0 := by omega
    simp [cubeSubstrate, hn0]
  unfold SingleSubstrate.stage
  rw [this]
  exact endpoint_forced_cube

end Cube

/-! ## The cosmological coefficient -/

section Cosmological

variable {G : Type*} [Group G] {R : Type*} [MulAction G R]

/-- Relabellings act on the cosmological coefficient through a character. -/
@[reducible] def cosmoAction (χ : G →* ℝˣ) : MulAction G QEG.PaperII.Cosmo where
  smul g s := ⟨(χ g : ℝ) * s.lam⟩
  one_smul s := by ext; change ((χ 1 : ℝˣ) : ℝ) * s.lam = s.lam; simp
  mul_smul g h s := by
    ext; change ((χ (g * h) : ℝˣ) : ℝ) * s.lam = (χ g : ℝ) * ((χ h : ℝ) * s.lam)
    rw [map_mul, Units.val_mul, mul_assoc]

/-- **No cosmological term at any stage.** On a single substrate whose relabellings act on the
cosmological coefficient through a character of weight `-1` under the dilations of clause (f),
`0` is the only physical coefficient at every stage. -/
theorem cosmological_forced_substrate (U : SingleSubstrate G R) (χ : G →* ℝˣ)
    (hχ : ∀ c : ℚˣ, (χ (U.dilation c) : ℝ) = ((c : ℚ) : ℝ)⁻¹) (n : ℕ) :
    @Forced G _ QEG.PaperII.Cosmo (cosmoAction χ) (U.stage n) (fun _ => True) ⟨0⟩ := by
  let _ := cosmoAction χ
  refine ⟨fun g _ => ?_, trivial, fun s hs _ => ?_⟩
  · ext; change (χ g : ℝ) * 0 = 0; simp
  · let c : ℚˣ := Units.mk0 2 two_ne_zero
    have h := congrArg QEG.PaperII.Cosmo.lam
      (hs (U.dilation c) ((U.mem_stage n _).mpr (U.dilation_fixes n c)))
    change (χ (U.dilation c) : ℝ) * s.lam = s.lam at h
    rw [hχ] at h
    simp only [c, Units.val_mk0] at h
    ext
    change s.lam = 0
    push_cast at h
    linarith

end Cosmological

/-! ## The metric -/

section Metric

open QEG.Forms QEG.Master

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {R : Type*} [MulAction (W ≃ₗ[ℚ] W) R]

/-- **The metric at any stage.** On a single substrate on recorded increments whose unmarked
reversal is `-1`, a pair response physical at a stage, with determined composite grade and
`F 0 = 0`, has exactly one symmetric bilinear form with diagonal `F`. -/
theorem metric_forced_substrate (U : SingleSubstrate (W ≃ₗ[ℚ] W) R)
    (hrev : U.reversal = LinearEquiv.neg ℚ) (n : ℕ) (F : W → ℝ)
    (hF : Physical (U.stage n) F) (hdet : Determined (compGrade F)) (h0 : F 0 = 0) :
    ∃ B₀ : W →ₗ[ℚ] W →ₗ[ℚ] ℝ,
      Selected (fun B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ => (∀ u v, B u v = B v u) ∧ ∀ v, F v = B v v) B₀ :=
  metric_forced (U.record n) (hrev ▸ U.reversal_fixes n) F
    ((physical_iff_generated _ F).mp hF) hdet h0

/-- The scalar dilation of recorded increments. -/
def incrementDilation : ℚˣ →* (W ≃ₗ[ℚ] W) where
  toFun c := LinearEquiv.smulOfUnit c
  map_one' := by ext v; change ((1 : ℚˣ) : ℚ) • v = v; simp
  map_mul' c d := by
    ext v
    change ((c * d : ℚˣ) : ℚ) • v = (c : ℚ) • (d : ℚ) • v
    rw [Units.val_mul, mul_smul]

/-- A single substrate on recorded increments with reversal `-1` and the scalar dilations
(non-vacuity of `metric_forced_substrate`). -/
def incrementSubstrate (W : Type*) [AddCommGroup W] [Module ℚ W] :
    SingleSubstrate (W ≃ₗ[ℚ] W) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := LinearEquiv.neg ℚ
  reversal_fixes _ := rfl
  dilation := incrementDilation
  dilation_fixes _ _ := rfl

end Metric

end QEG.Principle
