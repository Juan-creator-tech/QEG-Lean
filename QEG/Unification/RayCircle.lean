module

public import Mathlib
public import QEG.PaperIV.ChargedFactors
public import QEG.Unification.RadiativeContent

/-!
# Lemma 4.1 (i) on the rays of the carrier

Rays of null momenta are spatial directions (`dirOf`, invariant under positive rescaling:
`dirOf_smul`). The rotations about a direction are Rodrigues' rotations `rod n φ`, a
one-parameter group (`rod_add`), transported by every rotation, `g R_n(φ) gᵀ = R_{gn}(φ)`
(`rod_equivariant`, from `SO_cross`, `SO_crossMat`, `SO_vecMulVec`). The return circle of the ray
`n` acts on the tensors of space by conjugation with `R_n(θ/2)` (`circleOp`, `circleOp_add`); on the
transverse traceless tensors of `e₃` it multiplies `p + i q` by `e^{iθ}` (`circleOp_weight`). A
rotation carrying `n` to `n'` identifies the two circles with the same angle
(`circle_identified`), independently of the rotation (`circle_identified_indep`), and every two
directions are so related (`one_circle_rays`, from `sphere_transitive`).
-/

@[expose] public section

namespace QEG.Unification.RayCircle

open Matrix QEG.Principle QEG.PaperIV.ChargedFactors

abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The cross-product matrix, `crossMat v *ᵥ w = v × w`. -/
def crossMat (v : Fin 3 → ℝ) : M3 := !![0, -v 2, v 1; v 2, 0, -v 0; -v 1, v 0, 0]

theorem crossMat_mulVec (v w : Fin 3 → ℝ) : crossMat v *ᵥ w = v ⨯₃ w := by
  ext i; fin_cases i <;> simp [crossMat, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- `(g a) × (g b) = adj(g)ᵀ (a × b)` for every `3 × 3` matrix. -/
theorem cross_mulVec_adj (g : M3) (a b : Fin 3 → ℝ) :
    (g *ᵥ a) ⨯₃ (g *ᵥ b) = (adjugate g)ᵀ *ᵥ (a ⨯₃ b) := by
  ext i; fin_cases i <;>
    simp [adjugate_fin_three, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem adjugate_SO (R : SO 3) : adjugate (R : M3) = (R : M3)ᵀ := by
  have hdet : (R : M3).det = 1 := R.2.2
  have h1 : (R : M3) * adjugate (R : M3) = 1 := by rw [mul_adjugate, hdet, one_smul]
  calc adjugate (R : M3) = ((R : M3)ᵀ * (R : M3)) * adjugate (R : M3) := by
        rw [SO_transpose_mul, Matrix.one_mul]
    _ = (R : M3)ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **Rotations commute with the cross product.** -/
theorem SO_cross (R : SO 3) (a b : Fin 3 → ℝ) :
    ((R : M3) *ᵥ a) ⨯₃ ((R : M3) *ᵥ b) = (R : M3) *ᵥ (a ⨯₃ b) := by
  rw [cross_mulVec_adj, adjugate_SO, transpose_transpose]

theorem SO_crossMat (R : SO 3) (v : Fin 3 → ℝ) :
    (R : M3) * crossMat v * (R : M3)ᵀ = crossMat ((R : M3) *ᵥ v) := by
  refine Matrix.ext_iff_mulVec.mpr fun w => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, crossMat_mulVec, crossMat_mulVec, ← SO_cross,
    mulVec_mulVec, SO_mul_transpose, one_mulVec]

theorem SO_vecMulVec (R : SO 3) (v : Fin 3 → ℝ) :
    (R : M3) * vecMulVec v v * (R : M3)ᵀ = vecMulVec ((R : M3) *ᵥ v) ((R : M3) *ᵥ v) := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- **Rodrigues' rotation** about the unit direction `n` by the angle `φ`. -/
noncomputable def rod (n : Fin 3 → ℝ) (φ : ℝ) : M3 :=
  Real.cos φ • (1 : M3) + Real.sin φ • crossMat n + (1 - Real.cos φ) • vecMulVec n n

/-- **The rotations about a ray are transported by a rotation**: `g R_n(φ) gᵀ = R_{gn}(φ)`. -/
theorem rod_equivariant (R : SO 3) (n : Fin 3 → ℝ) (φ : ℝ) :
    (R : M3) * rod n φ * (R : M3)ᵀ = rod ((R : M3) *ᵥ n) φ := by
  unfold rod
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    SO_mul_transpose, SO_crossMat, SO_vecMulVec]

theorem crossMat_sq (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    crossMat n * crossMat n = vecMulVec n n - 1 := by
  have h : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hn
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [crossMat, vecMulVec_apply, mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    first | ring1 | linear_combination h | linear_combination (-1 : ℝ) * h

theorem crossMat_transpose (n : Fin 3 → ℝ) : (crossMat n)ᵀ = -crossMat n := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [crossMat]

theorem crossMat_vecMulVec (n : Fin 3 → ℝ) : crossMat n * vecMulVec n n = 0 := by
  rw [mul_vecMulVec, crossMat_mulVec, cross_self]
  ext i j; simp [vecMulVec_apply]

theorem vecMulVec_crossMat (n : Fin 3 → ℝ) : vecMulVec n n * crossMat n = 0 := by
  rw [vecMulVec_mul]
  have : n ᵥ* crossMat n = 0 := by
    rw [← transpose_transpose (crossMat n), vecMul_transpose, crossMat_transpose, neg_mulVec,
      crossMat_mulVec, cross_self, neg_zero]
  rw [this]
  ext i j; simp [vecMulVec_apply]

theorem vecMulVec_sq (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    vecMulVec n n * vecMulVec n n = vecMulVec n n := by
  rw [vecMulVec_mul_vecMulVec, hn, one_smul]

/-- **The rotations about one ray form a one-parameter group**. -/
theorem rod_add (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (α β : ℝ) :
    rod n (α + β) = rod n α * rod n β := by
  unfold rod
  rw [Real.cos_add, Real.sin_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_one, crossMat_sq n hn, crossMat_vecMulVec, vecMulVec_crossMat, vecMulVec_sq n hn,
    smul_zero, add_zero, zero_add, smul_sub, smul_smul]
  module

/-! ### Lemma 4.1 (i) on the rays of the carrier -/

/-- The direction of a nonzero spatial momentum. -/
noncomputable def dirOf (v : Fin 3 → ℝ) : Fin 3 → ℝ := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

/-- **The return circle depends only on the ray**: a positive rescaling of the momentum leaves its
direction unchanged. -/
theorem dirOf_smul (v : Fin 3 → ℝ) {l : ℝ} (hl : 0 < l) : dirOf (l • v) = dirOf v := by
  unfold dirOf
  rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.sqrt_mul (mul_self_nonneg l), Real.sqrt_mul_self hl.le, smul_smul, mul_inv,
    mul_comm l⁻¹, mul_assoc, inv_mul_cancel₀ hl.ne', mul_one]

/-- The element of angle `θ` of the return circle of the ray `n`, acting on the tensors of space:
conjugation by the rotation by `θ/2` about `n` (on the transverse traceless tensors of the ray,
of weight two, it is `exp(θ I_n)`). -/
noncomputable def circleOp (n : Fin 3 → ℝ) (θ : ℝ) (T : M3) : M3 :=
  rod n (θ / 2) * T * (rod n (θ / 2))ᵀ

/-- The circle is a one-parameter group. -/
theorem circleOp_add (n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) (θ θ' : ℝ) (T : M3) :
    circleOp n (θ + θ') T = circleOp n θ (circleOp n θ' T) := by
  unfold circleOp
  rw [show (θ + θ') / 2 = θ / 2 + θ' / 2 by ring, rod_add n hn, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Conjugation of a tensor by a rotation. -/
def conjR (R : SO 3) (T : M3) : M3 := (R : M3) * T * (R : M3)ᵀ

/-- **A rotation carrying one ray to another identifies their circles by the same angle**
(Lemma 4.1 (i)): `g ∘ exp(θ I_n) ∘ g⁻¹ = exp(θ I_{gn})`. -/
theorem circle_identified (R : SO 3) (n : Fin 3 → ℝ) (θ : ℝ) (T : M3) :
    conjR R (circleOp n θ T) = circleOp ((R : M3) *ᵥ n) θ (conjR R T) := by
  unfold conjR circleOp
  rw [← rod_equivariant R n (θ / 2), transpose_mul, transpose_mul, transpose_transpose]
  have h := SO_transpose_mul R
  calc (R : M3) * (rod n (θ / 2) * T * (rod n (θ / 2))ᵀ) * (R : M3)ᵀ
      = (R : M3) * rod n (θ / 2) * ((R : M3)ᵀ * (R : M3)) * T * ((R : M3)ᵀ * (R : M3)) *
          (rod n (θ / 2))ᵀ * (R : M3)ᵀ := by
        rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The identification does not depend on the rotation** (Lemma 4.1 (i)): two rotations
carrying `n` to `n'` induce the same isomorphism `exp(θ I_n) ↦ exp(θ I_{n'})`. -/
theorem circle_identified_indep (R R' : SO 3) (n n' : Fin 3 → ℝ) (hR : (R : M3) *ᵥ n = n')
    (hR' : (R' : M3) *ᵥ n = n') (θ : ℝ) (X : M3) :
    conjR R (circleOp n θ (conjR R⁻¹ X)) = conjR R' (circleOp n θ (conjR R'⁻¹ X)) := by
  have hinv : ∀ S : SO 3, conjR S (conjR S⁻¹ X) = X := by
    intro S
    unfold conjR
    have h1 : ((S⁻¹ : SO 3) : M3) = (S : M3)ᵀ := by
      rw [show ((S⁻¹ : SO 3) : M3) = star (S : M3) from rfl, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial]
    rw [h1, transpose_transpose]
    simp only [← Matrix.mul_assoc, SO_mul_transpose, Matrix.one_mul]
    rw [Matrix.mul_assoc, SO_mul_transpose, Matrix.mul_one]
  rw [circle_identified, circle_identified, hR, hR', hinv, hinv]

/-- **One circle at each point** (Lemma 4.1 (i)): for any two directions there is a rotation
carrying one to the other (`sphere_transitive`), and it identifies their return circles by the
same angle. -/
theorem one_circle_rays (u v : UnitInc) :
    ∃ R : SO 3, (R : M3) *ᵥ u.1 = v.1 ∧
      ∀ θ T, conjR R (circleOp u.1 θ T) = circleOp v.1 θ (conjR R T) := by
  obtain ⟨R, hR⟩ := sphere_transitive u v
  have hRv : (R : M3) *ᵥ u.1 = v.1 := congrArg Subtype.val hR
  exact ⟨R, hRv, fun θ T => by rw [circle_identified, hRv]⟩

/-! ### The weight-two meaning of the angle -/

/-- The third axis. -/
def e₃ : Fin 3 → ℝ := ![0, 0, 1]

theorem rod_e₃ (φ : ℝ) :
    rod e₃ φ = !![Real.cos φ, -Real.sin φ, 0; Real.sin φ, Real.cos φ, 0; 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rod, crossMat, e₃, vecMulVec_apply]

/-- A tensor of the transverse plane of `e₃`, placed in space. -/
def embT (s : Fin 2 → Fin 2 → ℝ) : M3 := !![s 0 0, s 0 1, 0; s 1 0, s 1 1, 0; 0, 0, 0]

theorem circleOp_embT (θ : ℝ) (s : Fin 2 → Fin 2 → ℝ) :
    circleOp e₃ θ (embT s) = embT (rotT (θ / 2) s) := by
  unfold circleOp
  rw [rod_e₃]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [embT, rotT, rotM, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

/-- **The circle of the ray `e₃` on its transverse traceless tensors is `exp(θ I)`**: the element of
angle `θ` multiplies the coordinate `p + i q` by `e^{iθ}`. -/
theorem circleOp_weight (θ : ℝ) (s : sym0) :
    circleOp e₃ θ (embT s) = embT (rotS (θ / 2) s) ∧
      sym0Equiv (rotS (θ / 2) s) = rot 2 (θ / 2) (sym0Equiv s) ∧
      rot 2 (θ / 2) (sym0Equiv s) = Complex.exp ((θ : ℂ) * Complex.I) * sym0Equiv s := by
  refine ⟨circleOp_embT θ s, strain_weight_two (θ / 2) s, ?_⟩
  unfold rot
  congr 2
  push_cast
  ring

end QEG.Unification.RayCircle
