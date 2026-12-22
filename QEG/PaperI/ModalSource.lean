module

public import Mathlib

@[expose] public section

/-!
# Paper I, Supplement, Proposition «Modal source map»

In a frame adapted to the unit timelike `u` (index type `Unit ⊕ Fin 3`: the direction `u` and the
spatial plane `Σ = u^⊥`), a symmetric carrier `h = fromBlocks A B C D` splits into the scalar
component `𝓗_sc` (`A`, and `D` proportional to the identity), the transverse component `𝓗_tr`
(`B`, `C`) and the shear component `𝓗_sh` (`D` traceless). A spatial rotation `Q ∈ O(3)` acts by
`fromBlocks 1 0 0 Q`.

* `invariant_functional_trace`: an `O(3)`-invariant linear functional on `3 × 3` matrices is a
  multiple of the trace (axis reflections kill the off-diagonal units, permutations equate the
  diagonal ones).
* `modal_block_diagonal`: an `O(3)`-equivariant bilinear pairing on the symmetric carrier (the
  canonical source pairing) is block diagonal between the three components: the reflection
  `Q = −1` separates `𝓗_tr`, and the trace functional separates `𝓗_sc` from `𝓗_sh`.

Within `𝓗_sc ≃ ℝ²` the spectral projectors are those of the Hessian (`natural_is_spectral`).
-/

namespace QEG.PaperI.Modal

open Matrix

/-- **An `O(3)`-invariant linear functional is a multiple of the trace.** -/
theorem invariant_functional_trace (f : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ)
    (hf : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 → ∀ S, f (Q * S * Qᵀ) = f S) :
    ∀ S, f S = f (single 0 0 1) * S.trace := by
  have hoff : ∀ i j : Fin 3, i ≠ j → f (single i j 1) = 0 := by
    intro i j hij
    set D : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun r => if r = i then -1 else 1
    have hD : D * Dᵀ = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1; funext r; split_ifs <;> norm_num
    have h := hf D hD (single i j 1)
    have hc : D * single i j 1 * Dᵀ = -single i j 1 := by
      rw [diagonal_transpose]
      ext a b
      rw [mul_diagonal, diagonal_mul]
      simp only [single_apply, neg_apply]
      by_cases ha : a = i <;> by_cases hb : b = j
      · subst ha hb; simp [hij.symm]
      · simp [hb, Ne.symm hb]
      · simp [ha, Ne.symm ha]
      · simp [ha, Ne.symm ha]
    rw [hc, map_neg] at h
    linarith
  have hperm : ∀ (P : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3), P * Pᵀ = 1 →
      P * single i i 1 * Pᵀ = single 0 0 1 → f (single i i 1) = f (single 0 0 1) := by
    intro P i hP hc; have h := hf P hP (single i i 1); rw [hc] at h; exact h.symm
  have h1 : f (single 1 1 1) = f (single 0 0 1) := hperm !![0, 1, 0; 1, 0, 0; 0, 0, 1] 1
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, single_apply, vecMul, dotProduct])
  have h2 : f (single 2 2 1) = f (single 0 0 1) := hperm !![0, 0, 1; 0, 1, 0; 1, 0, 0] 2
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, single_apply, vecMul, dotProduct])
  intro S
  have hS : S = ∑ i, ∑ j, S i j • single i j (1 : ℝ) := by
    ext a b; simp [Matrix.sum_apply, single_apply, Fin.sum_univ_three]; fin_cases a <;> fin_cases b <;> simp
  conv_lhs => rw [hS]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [diag_apply]
  rw [hoff 0 1 (by decide), hoff 0 2 (by decide), hoff 1 0 (by decide), hoff 1 2 (by decide),
    hoff 2 0 (by decide), hoff 2 1 (by decide), h1, h2]
  ring


/-- The spatial rotation `Q` acting on the adapted frame. -/
def rot (Q : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ :=
  fromBlocks 1 0 0 Q

theorem rot_conj (Q : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix Unit Unit ℝ) (B : Matrix Unit (Fin 3) ℝ)
    (C : Matrix (Fin 3) Unit ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    rot Q * fromBlocks A B C D * (rot Q)ᵀ = fromBlocks A (B * Qᵀ) (Q * C) (Q * D * Qᵀ) := by
  simp [rot, fromBlocks_transpose, fromBlocks_multiply]

/-- The scalar component: `A` arbitrary, no transverse part, `D = a·1`. -/
def IsSc (h : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ) : Prop :=
  ∃ (A : Matrix Unit Unit ℝ) (a : ℝ), h = fromBlocks A 0 0 (a • (1 : Matrix (Fin 3) (Fin 3) ℝ))

/-- The transverse component: only `B`, `C`. -/
def IsTr (h : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ) : Prop :=
  ∃ (B : Matrix Unit (Fin 3) ℝ) (C : Matrix (Fin 3) Unit ℝ), h = fromBlocks 0 B C 0

/-- The shear component: only a traceless `D`. -/
def IsSh (h : Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ) : Prop :=
  ∃ D : Matrix (Fin 3) (Fin 3) ℝ, D.trace = 0 ∧ h = fromBlocks 0 0 0 D

/-- **Proposition «Modal source map»: the canonical source pairing is block diagonal.** -/
theorem modal_block_diagonal (P : LinearMap.BilinForm ℝ (Matrix (Unit ⊕ Fin 3) (Unit ⊕ Fin 3) ℝ))
    (hP : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 → ∀ h k,
      P (rot Q * h * (rot Q)ᵀ) (rot Q * k * (rot Q)ᵀ) = P h k) :
    (∀ x y, IsSc x → IsTr y → P x y = 0) ∧ (∀ x y, IsSh x → IsTr y → P x y = 0) ∧
      ∀ x y, IsSc x → IsSh y → P x y = 0 := by
  have hm1 : (-1 : Matrix (Fin 3) (Fin 3) ℝ) * (-1)ᵀ = 1 := by simp
  -- the reflection fixes the scalar and shear components and reverses the transverse one
  have htr : ∀ y, IsTr y → rot (-1) * y * (rot (-1))ᵀ = -y := by
    rintro y ⟨B, C, rfl⟩
    rw [rot_conj]; simp [fromBlocks_neg]
  have hsc : ∀ x, IsSc x → rot (-1) * x * (rot (-1))ᵀ = x := by
    rintro x ⟨A, a, rfl⟩
    rw [rot_conj]; simp
  have hsh : ∀ x, IsSh x → rot (-1) * x * (rot (-1))ᵀ = x := by
    rintro x ⟨D, -, rfl⟩
    rw [rot_conj]; simp
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have h := hP (-1) hm1 x y
    rw [hsc x hx, htr y hy, map_neg] at h
    linarith
  · have h := hP (-1) hm1 x y
    rw [hsh x hx, htr y hy, map_neg] at h
    linarith
  · obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨D, hD, rfl⟩ := hy
    -- the trace functional
    let f : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun S => P (fromBlocks A 0 0 (a • (1 : Matrix (Fin 3) (Fin 3) ℝ))) (fromBlocks 0 0 0 S)
        map_add' := fun S T => by
          rw [show fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (S + T) =
            fromBlocks 0 0 0 S + fromBlocks 0 0 0 T by simp [fromBlocks_add], map_add]
        map_smul' := fun c S => by
          rw [show fromBlocks (0 : Matrix Unit Unit ℝ) 0 0 (c • S) = c • fromBlocks 0 0 0 S by
            simp [fromBlocks_smul], map_smul]; rfl }
    have hf : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q * Qᵀ = 1 → ∀ S, f (Q * S * Qᵀ) = f S := by
      intro Q hQ S
      have h := hP Q hQ (fromBlocks A 0 0 (a • (1 : Matrix (Fin 3) (Fin 3) ℝ))) (fromBlocks 0 0 0 S)
      rw [rot_conj, rot_conj] at h
      simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hQ] at h
      exact h
    have := invariant_functional_trace f hf D
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
    rw [this, hD, mul_zero]

end QEG.PaperI.Modal
