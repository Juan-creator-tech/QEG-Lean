module

public import QEG.Principle.SingleSubstrate
public import QEG.PaperIII.SecondDepth

/-!
# Paper III, Lemma S.endpoint-Green as a forced identification

An endpoint determination on the dipole shell is `J = M U_dipᵀ` with a `3 × 3` factor `M`. The
quarter-turns of the cube about two axes change no recorded relation of the cube, so at every
stage of the cube they are automorphisms (clause (a)); they act on determinations by conjugation
of `M`. A determination is compatible when it is positive and Green-normalized,
`Jᵀ G_Δ J = Π_dip` with `G_Δ = (4π)⁻¹ I`. Exactly one determination is physical and compatible:
`M = √(4π) I`, that is `J = J_∂`.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings QEG.PaperIII.Cube Matrix

/-- The `3 × 3` factor of an endpoint determination. -/
@[ext]
structure EndpointFactor where
  /-- The factor `M` in `J = M U_dipᵀ`. -/
  M : Matrix (Fin 3) (Fin 3) ℝ

/-- `3 × 3` real matrices. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

noncomputable instance endpointSMul : SMul M3ˣ EndpointFactor :=
  ⟨fun g F => ⟨(g : M3) * F.M * ((g⁻¹ : M3ˣ) : M3)⟩⟩

theorem endpoint_smul_M (g : M3ˣ) (F : EndpointFactor) :
    (g • F).M = (g : M3) * F.M * ((g⁻¹ : M3ˣ) : M3) := rfl

/-- Invertible changes of the dipole frame act on the factor by conjugation. -/
noncomputable instance endpointAction : MulAction M3ˣ EndpointFactor where
  one_smul F := EndpointFactor.ext (by rw [endpoint_smul_M]; simp)
  mul_smul g h F := EndpointFactor.ext (by
    rw [endpoint_smul_M, endpoint_smul_M, endpoint_smul_M, _root_.mul_inv_rev, Units.val_mul,
      Units.val_mul]
    simp only [Matrix.mul_assoc])

/-- The quarter-turn about the `x` axis as an invertible matrix. -/
def unitRx : M3ˣ where
  val := Rx
  inv := Rxᵀ
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The quarter-turn about the `z` axis as an invertible matrix. -/
def unitRz : M3ˣ where
  val := Rz
  inv := Rzᵀ
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_succ]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Compatibility of an endpoint factor: positive and Green-normalized. -/
def EndpointCompat (F : EndpointFactor) : Prop :=
  0 < F.M 0 0 ∧ (F.M * Udipᵀ)ᵀ * ((4 * Real.pi)⁻¹ • (1 : M3)) *
    (F.M * Udipᵀ) = Pdip

theorem commute_of_fixed {S : Stage M3ˣ} {F : EndpointFactor}
    (hF : Physical S F) {g : M3ˣ} (hg : g ∈ S.Aut) :
    F.M * g = (g : M3) * F.M := by
  have h := congrArg EndpointFactor.M (hF g hg)
  rw [endpoint_smul_M] at h
  calc F.M * g = (g : M3) * F.M *
        ((g⁻¹ : M3ˣ) : M3) * g := by rw [h]
    _ = (g : M3) * F.M := by
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

/-- **Lemma S.endpoint-Green as a forced identification.** At any stage of the cube whose
automorphisms include the two quarter-turns, the endpoint factor `√(4π) I`, i.e. `J = J_∂`, is
the only physical, positive, Green-normalized determination. -/
theorem endpoint_forced (S : Stage M3ˣ) (hx : unitRx ∈ S.Aut)
    (hz : unitRz ∈ S.Aut) :
    Forced S EndpointCompat ⟨Real.sqrt (4 * Real.pi) • 1⟩ := by
  obtain ⟨h1, -⟩ := Udip_isometry
  refine ⟨fun g _ => ?_, ⟨?_, ?_⟩, fun F hF hc => ?_⟩
  · refine EndpointFactor.ext ?_
    rw [endpoint_smul_M, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv]
  · simp only
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    positivity
  · have := endpoint_green.1
    simpa [Jend, Matrix.smul_mul, Matrix.one_mul] using this
  · obtain ⟨hpos, hnorm⟩ := hc
    have hJ := endpoint_unique F.M (commute_of_fixed hF hx) (commute_of_fixed hF hz) hpos hnorm
    refine EndpointFactor.ext ?_
    have := congrArg (fun X => X * Udip) hJ
    simp only [Jend, Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.smul_mul]
      at this
    exact this

/-! ## The quarter-turns from the record of the cube -/

/-- The recorded face directions of the primitive cube: the nonzero vectors along a coordinate
axis. The record keeps directions, not lengths, since no dimensional ruler is recorded. -/
def cubeNormals : Set (Fin 3 → ℝ) :=
  {v | ∃ i, v i ≠ 0 ∧ ∀ j, j ≠ i → v j = 0}

/-- The complete record of the cube: its set of face normals. -/
@[ext]
structure CubeRecord where
  /-- The recorded face normals. -/
  normals : Set (Fin 3 → ℝ)

noncomputable instance cubeSMul : SMul M3ˣ CubeRecord :=
  ⟨fun g r => ⟨(fun v => (g : M3) *ᵥ v) '' r.normals⟩⟩

theorem cube_smul_normals (g : M3ˣ) (r : CubeRecord) :
    (g • r).normals = (fun v => (g : M3) *ᵥ v) '' r.normals := rfl

/-- Invertible frames act on records by moving the normals. -/
noncomputable instance cubeAction : MulAction M3ˣ CubeRecord where
  one_smul r := CubeRecord.ext (by rw [cube_smul_normals]; simp)
  mul_smul g h r := CubeRecord.ext (by
    rw [cube_smul_normals, cube_smul_normals, cube_smul_normals, Set.image_image, Units.val_mul]
    simp only [mulVec_mulVec])

/-- The record of the primitive cube. -/
def cube : CubeRecord := ⟨cubeNormals⟩

/-- A map of the normals into themselves whose inverse also maps them into themselves fixes the
record. -/
theorem fixes_cube (g : M3ˣ)
    (h₁ : ∀ v ∈ cubeNormals, (g : M3) *ᵥ v ∈ cubeNormals)
    (h₂ : ∀ v ∈ cubeNormals, ((g⁻¹ : M3ˣ) : M3) *ᵥ v ∈ cubeNormals) : g • cube = cube := by
  refine CubeRecord.ext ?_
  rw [cube_smul_normals]
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩; exact h₁ w hw
  · intro hv
    refine ⟨((g⁻¹ : M3ˣ) : M3) *ᵥ v, h₂ v hv, ?_⟩
    change (g : M3) *ᵥ (((g⁻¹ : M3ˣ) : M3) *ᵥ v) = v
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]

/-- A signed permutation of the coordinates maps the normals into themselves. -/
theorem signed_perm_normals (σ : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (v : Fin 3 → ℝ) (hv : v ∈ cubeNormals) :
    (fun i => ε i * v (σ i)) ∈ cubeNormals := by
  obtain ⟨i, hi, h0⟩ := hv
  refine ⟨σ.symm i, ?_, fun j hj => ?_⟩
  · simp only [Equiv.apply_symm_apply]
    refine mul_ne_zero ?_ hi
    rcases hε (σ.symm i) with he | he <;> rw [he] <;> norm_num
  · have : σ j ≠ i := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [h0 _ this]

theorem Rx_mulVec (v : Fin 3 → ℝ) :
    Rx *ᵥ v = fun i => ![1, -1, 1] i * v (Equiv.swap (1 : Fin 3) 2 i) := by
  funext i
  fin_cases i <;> simp [Rx, mulVec, dotProduct, Fin.sum_univ_succ, Equiv.swap_apply_of_ne_of_ne]

theorem RxT_mulVec (v : Fin 3 → ℝ) :
    Rxᵀ *ᵥ v = fun i => ![1, 1, -1] i * v (Equiv.swap (1 : Fin 3) 2 i) := by
  funext i
  fin_cases i <;> simp [Rx, mulVec, dotProduct, Fin.sum_univ_succ, Equiv.swap_apply_of_ne_of_ne]

theorem Rz_mulVec (v : Fin 3 → ℝ) :
    Rz *ᵥ v = fun i => ![-1, 1, 1] i * v (Equiv.swap (0 : Fin 3) 1 i) := by
  funext i
  fin_cases i <;> simp [Rz, mulVec, dotProduct, Fin.sum_univ_succ, Equiv.swap_apply_of_ne_of_ne]

theorem RzT_mulVec (v : Fin 3 → ℝ) :
    Rzᵀ *ᵥ v = fun i => ![1, -1, 1] i * v (Equiv.swap (0 : Fin 3) 1 i) := by
  funext i
  fin_cases i <;> simp [Rz, mulVec, dotProduct, Fin.sum_univ_succ, Equiv.swap_apply_of_ne_of_ne]

theorem signs_ok (a b c : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) :
    ∀ i, ![a, b, c] i = 1 ∨ ![a, b, c] i = -1 := by
  intro i; fin_cases i <;> simp [ha, hb, hc]

/-- Clause (a) on the cube: the two quarter-turns change no recorded relation, so they are
automorphisms of the stage of the cube. -/
theorem quarter_turns_mem : unitRx ∈ (stageOf M3ˣ cube).Aut ∧ unitRz ∈ (stageOf M3ˣ cube).Aut := by
  have one : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have mone : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  constructor
  · apply fixes_cube
    · intro v hv; rw [show ((unitRx : M3ˣ) : M3) = Rx from rfl, Rx_mulVec]
      exact signed_perm_normals _ _ (signs_ok _ _ _ one mone one) v hv
    · intro v hv; rw [show ((unitRx⁻¹ : M3ˣ) : M3) = Rxᵀ from rfl, RxT_mulVec]
      exact signed_perm_normals _ _ (signs_ok _ _ _ one one mone) v hv
  · apply fixes_cube
    · intro v hv; rw [show ((unitRz : M3ˣ) : M3) = Rz from rfl, Rz_mulVec]
      exact signed_perm_normals _ _ (signs_ok _ _ _ mone one one) v hv
    · intro v hv; rw [show ((unitRz⁻¹ : M3ˣ) : M3) = Rzᵀ from rfl, RzT_mulVec]
      exact signed_perm_normals _ _ (signs_ok _ _ _ one mone one) v hv

/-- **The endpoint determination at the stage of the cube.** With the stage given by the record
of the cube's face normals (clause (a)), `J = J_∂` is the only physical, positive,
Green-normalized endpoint determination. -/
theorem endpoint_forced_cube :
    Forced (stageOf M3ˣ cube) EndpointCompat ⟨Real.sqrt (4 * Real.pi) • 1⟩ :=
  endpoint_forced _ quarter_turns_mem.1 quarter_turns_mem.2

/-- **The second-depth torsional defect.** On a nonzero sector, the aggregate Gram `15/16` is the
only one carried by a conservative completion of the quarter contraction `T_g = I/4`. -/
theorem quarter_defect_selected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] :
    Selected (fun γ : ℝ => ∃ D : E → E, (∀ y : E, ‖(1 / 4 : ℝ) • y‖ ^ 2 + ‖D y‖ ^ 2 = ‖y‖ ^ 2) ∧
      ∀ y : E, ‖D y‖ ^ 2 = γ * ‖y‖ ^ 2) (15 / 16) := by
  refine ⟨⟨fun y => (Real.sqrt 15 / 4) • y, fun y => (quarter_defect y).1,
    fun y => (quarter_defect y).2 _ fun z => (quarter_defect z).1⟩, fun γ ⟨D, hD, hγ⟩ => ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have h1 := (quarter_defect y).2 D hD
  rw [hγ] at h1
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  exact mul_right_cancel₀ hpos.ne' h1

end QEG.Principle
