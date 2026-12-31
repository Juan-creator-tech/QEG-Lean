module

public import QEG.Unification.Rotations

/-!
# Unit directions of `ℝ³` and the transitivity of `SO(3)` (neutral, moved from `PaperIV/ChargedFactors`)
-/

@[expose] public section

namespace QEG.PaperIV.ChargedFactors

open Matrix QEG.Principle

/-- Unit incidences of the spatial carrier: unit vectors of `ℝ³`. -/
abbrev UnitInc := {u : Fin 3 → ℝ // u ⬝ᵥ u = 1}

theorem SO_preserves (R : SO 3) (u : Fin 3 → ℝ) :
    ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) = u ⬝ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, SO_transpose_mul, one_mulVec]

noncomputable instance : MulAction (SO 3) UnitInc where
  smul R u := ⟨(R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1, by rw [SO_preserves]; exact u.2⟩
  one_smul u := Subtype.ext (by show (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = u.1; simp)
  mul_smul R S u := Subtype.ext (by
    show ((R * S : SO 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ((S : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1)
    rw [mulVec_mulVec]; rfl)

/-- `SO(3)` acts transitively on the unit sphere of `ℝ³` (standard). -/
def SphereTransitive : Prop := ∀ u v : UnitInc, ∃ R : SO 3, R • u = v

/-- Householder reflection along `w` (in any dimension; used here for `ℝ³` and in `PaperVN/FastRotN` for the
retained components of Paper V). -/
noncomputable def hh {n : ℕ} (w : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (w ⬝ᵥ w)) • vecMulVec w w

theorem hh_transpose {n : ℕ} (w : Fin n → ℝ) : (hh w)ᵀ = hh w := by
  ext i j; simp [hh, vecMulVec, Matrix.one_apply, eq_comm, mul_comm]

theorem hh_mul_self {n : ℕ} (w : Fin n → ℝ) (hw : w ⬝ᵥ w ≠ 0) : hh w * hh w = 1 := by
  set c := 2 / (w ⬝ᵥ w)
  have hP : vecMulVec w w * vecMulVec w w = (w ⬝ᵥ w) • vecMulVec w w := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hc : c * c * (w ⬝ᵥ w) = 2 * c := by simp only [c]; field_simp
  calc hh w * hh w = 1 - (2 * c) • vecMulVec w w + (c * c) • (vecMulVec w w * vecMulVec w w) := by
        simp only [hh, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
          smul_smul]
        module
    _ = 1 := by rw [hP, smul_smul, hc]; abel

theorem hh_det {n : ℕ} (w : Fin n → ℝ) (hw : w ⬝ᵥ w ≠ 0) : (hh w).det = -1 := by
  have he : hh w = 1 + replicateCol Unit (-(2 / (w ⬝ᵥ w)) • w) * replicateRow Unit w := by
    ext i j
    simp [hh, vecMulVec, replicateCol, replicateRow, Matrix.mul_apply, sub_eq_add_neg]; ring
  rw [he, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, smul_eq_mul]
  field_simp; ring

theorem hh_apply {n : ℕ} (w x : Fin n → ℝ) :
    hh w *ᵥ x = x - (2 * (w ⬝ᵥ x) / (w ⬝ᵥ w)) • w := by
  rw [hh, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  congr 2
  ring

theorem hh_orth {n : ℕ} (w : Fin n → ℝ) (hw : w ⬝ᵥ w ≠ 0) :
    hh w ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, hh_transpose, hh_mul_self w hw]

/-- **`SO(3)` acts transitively on unit directions** (proved, replacing the hypothesis
`SphereTransitive`): the product of the Householder reflection along `u − v` and a reflection
along a vector orthogonal to `v` is a rotation taking `u` to `v`. -/
theorem sphere_transitive : SphereTransitive := by
  intro u v
  -- a nonzero vector orthogonal to v
  obtain ⟨p, hpv, hpp⟩ : ∃ p : Fin 3 → ℝ, p ⬝ᵥ v.1 = 0 ∧ p ⬝ᵥ p ≠ 0 := by
    by_cases h : v.1 0 = 0 ∧ v.1 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, h.1]
      · simp [dotProduct, Fin.sum_univ_three]
    · refine ⟨![-v.1 1, v.1 0, 0], ?_, ?_⟩
      · simp [dotProduct, Fin.sum_univ_three]; ring
      · simp only [dotProduct, Fin.sum_univ_three]
        simp
        intro h0
        apply h
        constructor <;> nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  have hu := u.2; have hv := v.2
  by_cases huv : u.1 = v.1
  · exact ⟨1, Subtype.ext (by show (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u.1 = v.1; simp [huv])⟩
  set w := u.1 - v.1 with hwdef
  have hww : w ⬝ᵥ w ≠ 0 := by
    intro h0
    apply huv
    have : w = 0 := by
      have h' : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using h0
      ext i; fin_cases i <;> simp <;> nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1),
        mul_self_nonneg (w 2)]
    exact sub_eq_zero.mp this
  have hwu : 2 * (w ⬝ᵥ u.1) / (w ⬝ᵥ w) = 1 := by
    rw [div_eq_one_iff_eq hww]
    simp only [hwdef, sub_dotProduct, dotProduct_sub, hu, hv, dotProduct_comm v.1 u.1]
    ring
  have hR : hh p * hh w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    exact ⟨Submonoid.mul_mem _ (hh_orth p hpp) (hh_orth w hww),
      by rw [Matrix.det_mul, hh_det p hpp, hh_det w hww]; norm_num⟩
  refine ⟨⟨_, hR⟩, Subtype.ext ?_⟩
  show (hh p * hh w) *ᵥ u.1 = v.1
  rw [← Matrix.mulVec_mulVec, hh_apply w u.1, hwu, one_smul, hwdef, sub_sub_cancel, hh_apply, hpv]
  simp

end QEG.PaperIV.ChargedFactors
