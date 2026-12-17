module

public import QEG.Principle.SelectedInstances
public import QEG.PaperII.PhaseClosure
public import QEG.PaperII.ScalarConditions
public import QEG.PaperIII.ExchangeGram
public import QEG.PaperIII.ReturnBlock

/-!
# Sectors of spacetime frames, spatial directions and regions of space

* `frameSubstrate`: before the first change nothing is recorded, afterwards the light cone of the
  derived signature `η = diag(1, -1, -1, -1)`; reversal `-1`, dilations the scalar frames. Every
  frame change preserving `η` (`lorentzUnit`) is an automorphism of every later stage
  (`mem_frame_stage`), in particular the rotations `lz`, `lx`, `rot1`–`rot3` and the boost `lb`.
  A symmetric tensor physical there is a multiple of `η` (`frame_scalar_principal`); a linear
  invariant of the phase two-form vanishes (`frame_no_linear_invariant`); a quadratic invariant
  of the two-form is the Maxwell–pseudoscalar pair (`frame_phase_quadratic`).
* `directionSubstrate`: no spatial direction is recorded. A probability distribution of unit
  directions physical at a stage is isotropic (`direction_isotropic`).
* `regionSpaceSubstrate`: no position or direction of space is recorded. An open, bounded,
  connected region about the source physical at a stage is a ball (`storage_domain_stage`).
-/

@[expose] public section

open Matrix MeasureTheory

namespace QEG.Principle

open QEG.PaperII QEG.Readings

/-! ## Spacetime frames -/

/-- The derived signature `η = diag(1, -1, -1, -1)` satisfies `η² = 1`. -/
theorem gmat_sq : gmat * gmat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gmat]

/-- A matrix preserving `η` is a unit, with inverse `η Lᵀ η`. -/
def lorentzUnit (L : M4) (h : L * gmat * Lᵀ = gmat) : M4ˣ where
  val := L
  inv := gmat * Lᵀ * gmat
  val_inv := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, gmat_sq]
  inv_val := by
    have h1 : L * (gmat * Lᵀ * gmat) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, gmat_sq]
    exact mul_eq_one_comm.mp h1

/-- The recorded light cone: the ray of the derived signature. -/
@[ext] structure ConeRec where
  cone : Set M4

instance : MulAction M4ˣ ConeRec where
  smul g r := ⟨(fun X => (g : M4) * X * (g : M4)ᵀ) '' r.cone⟩
  one_smul r := ConeRec.ext (by
    change (fun X => ((1 : M4ˣ) : M4) * X * ((1 : M4ˣ) : M4)ᵀ) '' r.cone = r.cone
    simp)
  mul_smul g h r := ConeRec.ext (by
    change (fun X => ((g * h : M4ˣ) : M4) * X * ((g * h : M4ˣ) : M4)ᵀ) '' r.cone =
      (fun X => (g : M4) * X * (g : M4)ᵀ) '' ((fun X => (h : M4) * X * (h : M4)ᵀ) '' r.cone)
    rw [Set.image_image]
    congr 1; funext X
    simp [Units.val_mul, transpose_mul, Matrix.mul_assoc])

theorem cone_smul (g : M4ˣ) (r : ConeRec) :
    (g • r).cone = (fun X => (g : M4) * X * (g : M4)ᵀ) '' r.cone := rfl

/-- The ray of `η`. -/
def etaCone : ConeRec := ⟨{X | ∃ c : ℝ, 0 < c ∧ X = c • gmat}⟩

theorem fixes_etaCone (g : M4ˣ) (hg : (g : M4) * gmat * (g : M4)ᵀ = gmat) :
    g • etaCone = etaCone := by
  ext X
  simp only [cone_smul, etaCone, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, by rw [Matrix.mul_smul, Matrix.smul_mul, hg]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c • gmat, ⟨c, hc, rfl⟩, by rw [Matrix.mul_smul, Matrix.smul_mul, hg]⟩

theorem scalar_fixes_etaCone (c : ℚˣ) : scalarFrame4 c • etaCone = etaCone := by
  have hv : ((scalarFrame4 c : M4ˣ) : M4) = ((c : ℚ) : ℝ) • (1 : M4) := by
    simp only [scalarFrame4, Units.coe_map, MonoidHom.coe_ofClass, Algebra.algebraMap_eq_smul_one]
    exact (Rat.cast_smul_eq_qsmul ℝ (c : ℚ) (1 : M4)).symm
  have hc : (0 : ℝ) < ((c : ℚ) : ℝ) ^ 2 := by
    have : ((c : ℚ) : ℝ) ≠ 0 := by exact_mod_cast c.ne_zero
    positivity
  ext X
  simp only [cone_smul, etaCone, Set.mem_image, Set.mem_ofPred_eq, hv]
  constructor
  · rintro ⟨Y, ⟨d, hd, rfl⟩, rfl⟩
    refine ⟨((c : ℚ) : ℝ) ^ 2 * d, mul_pos hc hd, ?_⟩
    simp [transpose_smul, smul_smul]; ring_nf
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(d / ((c : ℚ) : ℝ) ^ 2) • gmat, ⟨d / ((c : ℚ) : ℝ) ^ 2, div_pos hd hc, rfl⟩, ?_⟩
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_smul]
    congr 1; field_simp

theorem neg_fixes_etaCone : (-1 : M4ˣ) • etaCone = etaCone :=
  fixes_etaCone _ (by simp)

/-- The single substrate of spacetime frames: before the first change nothing is recorded,
afterwards the light cone of the derived signature. The reversal is `-1`, the dilations are the
scalar frames. -/
noncomputable def frameSubstrate : SingleSubstrate M4ˣ ConeRec where
  record n := if n = 0 then ⟨∅⟩ else etaCone
  uniform g := by simp only [↓reduceIte]; ext X; simp [cone_smul]
  accumulate n g h := by
    rcases n with _ | n
    · simp only [↓reduceIte]; ext X; simp [cone_smul]
    · simpa using h
  reversal := -1
  reversal_fixes n := by
    rcases n with _ | n
    · simp only [↓reduceIte]; ext X; simp [cone_smul]
    · simpa using neg_fixes_etaCone
  dilation := scalarFrame4
  dilation_fixes n c := by
    rcases n with _ | n
    · simp only [↓reduceIte]; ext X; simp [cone_smul]
    · simpa using scalar_fixes_etaCone c

theorem mem_frame_stage {n : ℕ} (hn : 1 ≤ n) (L : M4) (h : L * gmat * Lᵀ = gmat) :
    lorentzUnit L h ∈ (frameSubstrate.stage n).Aut := by
  have hn0 : n ≠ 0 := by omega
  rw [SingleSubstrate.mem_stage]
  simp only [frameSubstrate, hn0, ↓reduceIte]
  exact fixes_etaCone _ h

/-- Second-rank tensors, relabelled by `A ↦ g A gᵀ`. -/
@[ext] structure Tensor2 where
  A : M4

instance : MulAction M4ˣ Tensor2 where
  smul g t := ⟨(g : M4) * t.A * (g : M4)ᵀ⟩
  one_smul t := Tensor2.ext (by change ((1 : M4ˣ) : M4) * t.A * ((1 : M4ˣ) : M4)ᵀ = t.A; simp)
  mul_smul g h t := Tensor2.ext (by
    change ((g * h : M4ˣ) : M4) * t.A * ((g * h : M4ˣ) : M4)ᵀ =
      (g : M4) * ((h : M4) * t.A * (h : M4)ᵀ) * (g : M4)ᵀ
    simp [Units.val_mul, transpose_mul, Matrix.mul_assoc])

theorem tensor_smul_A (g : M4ˣ) (t : Tensor2) : (g • t).A = (g : M4) * t.A * (g : M4)ᵀ := rfl

theorem lorentzUnit_val (L : M4) (h : L * gmat * Lᵀ = gmat) : ((lorentzUnit L h : M4ˣ) : M4) = L :=
  rfl

theorem lorentz_fixed {n : ℕ} (hn : 1 ≤ n) {A : M4}
    (hA : Physical (frameSubstrate.stage n) (⟨A⟩ : Tensor2)) (L : M4) (h : L * gmat * Lᵀ = gmat) :
    L * A * Lᵀ = A := by
  have h1 := congrArg Tensor2.A (hA _ (mem_frame_stage hn L h))
  rwa [tensor_smul_A, lorentzUnit_val] at h1

theorem lorentz_invariant {n : ℕ} (hn : 1 ≤ n) {Y : Type*} {φ : M4 → Y}
    (hinv : InvariantFun (frameSubstrate.stage n) (fun t : Tensor2 => φ t.A)) (L : M4)
    (h : L * gmat * Lᵀ = gmat) (f : M4) : φ (L * f * Lᵀ) = φ f := by
  have h1 := hinv _ (mem_frame_stage hn L h) ⟨f⟩
  simp only [tensor_smul_A, lorentzUnit_val] at h1
  exact h1

theorem lz_lorentz : lz * gmat * lzᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lz, gmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply]
theorem lx_lorentz : lx * gmat * lxᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lx, gmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply]
theorem lb_lorentz : lb * gmat * lbᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lb, gmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply] <;> norm_num
theorem rot1_lorentz : rot1 * gmat * rot1ᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot1, gmat, Matrix.mul_apply, Matrix.diagonal_apply]
theorem rot2_lorentz : rot2 * gmat * rot2ᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot2, gmat, Matrix.mul_apply, Matrix.diagonal_apply]
theorem rot3_lorentz : rot3 * gmat * rot3ᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot3, gmat, Matrix.mul_apply, Matrix.diagonal_apply]

/-- **The principal tensor at a stage of spacetime frames.** -/
theorem frame_scalar_principal {n : ℕ} (hn : 1 ≤ n) (A : M4) (hs : ∀ i j, A i j = A j i)
    (hA : Physical (frameSubstrate.stage n) (⟨A⟩ : Tensor2)) : A = A 0 0 • gmat :=
  scalar_principal_tensor A hs (lorentz_fixed hn hA lz lz_lorentz)
    (lorentz_fixed hn hA lx lx_lorentz) (lorentz_fixed hn hA lb lb_lorentz)

/-- **No linear invariant of the phase two-form at a stage of spacetime frames.** -/
theorem frame_no_linear_invariant {n : ℕ} (hn : 1 ≤ n) (L : M4 →ₗ[ℝ] ℝ)
    (hinv : InvariantFun (frameSubstrate.stage n) (fun t : Tensor2 => L t.A))
    (f : M4) (hf : fᵀ = -f) : L f = 0 := by
  refine no_linear_invariant L (fun R hR g _ => ?_) f hf
  rcases hR with rfl | rfl | rfl
  · exact lorentz_invariant hn hinv rot1 rot1_lorentz g
  · exact lorentz_invariant hn hinv rot2 rot2_lorentz g
  · exact lorentz_invariant hn hinv rot3 rot3_lorentz g

/-- **The quadratic invariants of the phase two-form at a stage of spacetime frames.** -/
theorem frame_phase_quadratic {n : ℕ} (hn : 1 ≤ n) (q : Matrix (Fin 6) (Fin 6) ℝ)
    (hs : ∀ a b, q a b = q b a)
    (hinv : InvariantFun (frameSubstrate.stage n) (fun t : Tensor2 => quad q (coords t.A)))
    (f : M4) (hf : fᵀ = -f) :
    quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
      - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2) := by
  refine phase_quadratic_invariants q hs (fun Λ hΛ g _ => ?_) f hf
  rcases hΛ with rfl | rfl | rfl
  · exact lorentz_invariant (φ := fun X => quad q (coords X)) hn hinv lz lz_lorentz g
  · exact lorentz_invariant (φ := fun X => quad q (coords X)) hn hinv lx lx_lorentz g
  · exact lorentz_invariant (φ := fun X => quad q (coords X)) hn hinv lb lb_lorentz g

/-! ## Spatial directions -/

/-- The orthogonal frames of space. -/
abbrev O3 := ↥(Matrix.orthogonalGroup (Fin 3) ℝ)

theorem mulVec_measurable (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Measurable (fun v : Fin 3 → ℝ => A *ᵥ v) :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- A distribution of directions, relabelled by pushing it forward. -/
@[ext] structure DirMeasure where
  μ : Measure (Fin 3 → ℝ)

noncomputable instance : MulAction O3 DirMeasure where
  smul g m := ⟨m.μ.map (fun v => (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)⟩
  one_smul m := DirMeasure.ext (by
    change m.μ.map (fun v => ((1 : O3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = m.μ
    simp)
  mul_smul g h m := DirMeasure.ext (by
    change m.μ.map (fun v => ((g * h : O3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      (m.μ.map (fun v => (h : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)).map
        (fun v => (g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)
    rw [Measure.map_map (mulVec_measurable _) (mulVec_measurable _)]
    congr 1; funext v
    simp [Function.comp, Matrix.mulVec_mulVec])

/-- The single substrate of spatial directions: no direction is recorded. -/
def directionSubstrate : SingleSubstrate O3 Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := -1
  reversal_fixes _ := rfl
  dilation := 1
  dilation_fixes _ _ := rfl

theorem direction_stage_top (n : ℕ) : (directionSubstrate.stage n).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- **Isotropy of directions at a stage of space.** A probability distribution of unit directions
that is physical at a stage of the directions is isotropic. -/
theorem direction_isotropic (n : ℕ) (μ : Measure (Fin 3 → ℝ)) (hprob : IsProbabilityMeasure μ)
    (hsph : ∀ᵐ v ∂μ, ∑ i, v i ^ 2 = 1)
    (hphys : Physical (directionSubstrate.stage n) (⟨μ⟩ : DirMeasure)) :
    QEG.PaperIII.IsotropicDirections μ where
  prob := hprob
  sphere := hsph
  invariant A hA := by
    have hmem : A ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr hA
    exact congrArg DirMeasure.μ
      (hphys ⟨A, hmem⟩ (by rw [direction_stage_top]; exact Subgroup.mem_top _))

/-! ## Domains of space -/

/-- A region of space, relabelled by its image. -/
@[ext] structure Domain where
  D : Set QEG.Green.E3

instance : MulAction (QEG.Green.E3 ≃ₗᵢ[ℝ] QEG.Green.E3) Domain where
  smul g d := ⟨g '' d.D⟩
  one_smul d := Domain.ext (by change (1 : QEG.Green.E3 ≃ₗᵢ[ℝ] QEG.Green.E3) '' d.D = d.D; simp)
  mul_smul g h d := Domain.ext (by
    change ((g * h : QEG.Green.E3 ≃ₗᵢ[ℝ] QEG.Green.E3)) '' d.D = g '' (h '' d.D)
    rw [Set.image_image]; rfl)

/-- The single substrate of the regions of space: no position or direction is recorded. -/
noncomputable def regionSpaceSubstrate :
    SingleSubstrate (QEG.Green.E3 ≃ₗᵢ[ℝ] QEG.Green.E3) Unit where
  record _ := ()
  uniform _ := rfl
  accumulate _ _ _ := rfl
  reversal := LinearIsometryEquiv.neg ℝ
  reversal_fixes _ := rfl
  dilation := 1
  dilation_fixes _ _ := rfl

theorem regionSpace_stage_top (n : ℕ) : (regionSpaceSubstrate.stage n).Aut = ⊤ := by
  ext g; simp [SingleSubstrate.mem_stage]

/-- **The storage domain at a stage of space.** An open, bounded, connected region about the
source that is physical at a stage of space is a ball. -/
theorem storage_domain_stage (n : ℕ) (D : Set QEG.Green.E3) (hopen : IsOpen D)
    (hbdd : Bornology.IsBounded D) (hconn : IsPreconnected D) (h0 : (0 : QEG.Green.E3) ∈ D)
    (hphys : Physical (regionSpaceSubstrate.stage n) (⟨D⟩ : Domain)) :
    ∃ R : ℝ, 0 < R ∧ D = Metric.ball 0 R := by
  refine QEG.PaperIII.storage_domain_ball D hopen hbdd hconn h0 (fun R _ x hx => ?_)
  have h := congrArg Domain.D (hphys R (by rw [regionSpace_stage_top]; exact Subgroup.mem_top _))
  change R '' D = D at h
  rw [← h]; exact Set.mem_image_of_mem R hx

end QEG.Principle
