module

public import Mathlib

/-!
# Paper I, Supplement, Proposition «Hodge realization of the reflexive source return»

* `scalar_of_commutes_SO` (higher transverse dimensions): for `n ≥ 3`, an endomorphism of `ℝⁿ`
  commuting with every special orthogonal matrix is a real scalar; hence it commutes with
  reflections and cannot depend on the orientation.
* Two dimensions: the Hodge map `J = [[0,-1],[1,0]]` on one-forms satisfies `J² = -1`, commutes with
  every rotation and anticommutes with reflections (`hodge_sq`, `hodge_rot`, `hodge_refl`); the
  commutant of the rotations is `{a 1 + b J}` and its elements of square `-1` are exactly `± J`
  (`commutant_rotation`, `square_minus_one`).
-/

@[expose] public section

namespace QEG.PaperI.Hodge

open Matrix

/-- **For `n ≥ 3` the commutant of `SO(n)` on `ℝⁿ` is the scalars.** -/
theorem scalar_of_commutes_SO {n : ℕ} (hn : 3 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ M : Matrix (Fin n) (Fin n) ℝ, Mᵀ * M = 1 → M.det = 1 → A * M = M * A) :
    ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  -- a third index distinct from two given ones
  have third : ∀ k l : Fin n, ∃ j, j ≠ k ∧ j ≠ l := by
    intro k l
    by_contra h
    push_neg at h
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {k, l} := fun j _ => by
      by_cases hj : j = k
      · simp [hj]
      · simp [h j hj]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have := this.trans Finset.card_le_two
    omega
  -- Step 1: off-diagonal entries vanish
  have hoff : ∀ k l, k ≠ l → A k l = 0 := by
    intro k l hkl
    obtain ⟨j, hjk, hjl⟩ := third k l
    let s : Fin n → ℝ := fun m => (if m = k then -1 else 1) * (if m = j then -1 else 1)
    have hs2 : ∀ m, s m * s m = 1 := fun m => by
      simp only [s]; split_ifs <;> norm_num
    have hD : (diagonal s)ᵀ * diagonal s = 1 := by
      rw [diagonal_transpose, diagonal_mul_diagonal]
      simp only [hs2]; rfl
    have hdet : (diagonal s).det = 1 := by
      rw [det_diagonal]
      simp only [s, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
      norm_num
    have h := congrFun (congrFun (hA _ hD hdet) k) l
    rw [mul_diagonal, diagonal_mul] at h
    have hsk : s k = -1 := by simp [s, Ne.symm hjk]
    have hsl : s l = 1 := by simp [s, Ne.symm hkl, Ne.symm hjl]
    rw [hsk, hsl] at h
    linarith
  have hdiag : A = diagonal (fun i => A i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [diagonal_apply_ne _ hij, hoff i j hij]
  -- Step 2: the diagonal is constant
  have heq : ∀ k l, A k k = A l l := by
    intro k l
    by_cases hkl : k = l
    · rw [hkl]
    let t : Fin n → ℝ := fun m => if m = k then -1 else 1
    let P := (Equiv.swap k l).permMatrix ℝ
    have htt : diagonal t * diagonal t = 1 := by
      rw [diagonal_mul_diagonal]
      have : (fun m => t m * t m) = fun _ => (1 : ℝ) := by
        funext m; simp only [t]; split_ifs <;> norm_num
      rw [this]; rfl
    have hO : (diagonal t * P)ᵀ * (diagonal t * P) = 1 := by
      rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal t),
        htt, Matrix.one_mul]
      simp only [P, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
    have hdet : (diagonal t * P).det = 1 := by
      rw [det_mul, det_diagonal]
      simp only [t, P, det_permutation, Equiv.Perm.sign_swap hkl, Finset.prod_ite_eq',
        Finset.mem_univ, if_true]
      norm_num
    have h := congrFun (congrFun (hA _ hO hdet) k) l
    rw [hdiag, mul_diagonal, diagonal_mul] at h
    have hP : (diagonal t * P) k l = -1 := by
      rw [diagonal_mul]
      simp [t, P, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Equiv.swap_apply_left]
    rw [hP] at h
    linarith
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i0⟩ := hne
  refine ⟨A i0 i0, ?_⟩
  rw [hdiag]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [heq i i0]
  · simp [hij]

/-- The two-dimensional Hodge map on one-forms. -/
def hodge : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Rotation through `φ`. -/
noncomputable def rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ]

/-- Reflection. -/
def refl : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem hodge_sq : hodge * hodge = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodge, Matrix.mul_apply, Fin.sum_univ_two]

theorem hodge_rot (φ : ℝ) : hodge * rot φ = rot φ * hodge := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodge, rot, Matrix.mul_apply, Fin.sum_univ_two]

theorem hodge_refl : hodge * refl = -(refl * hodge) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodge, refl, Matrix.mul_apply, Fin.sum_univ_two]

theorem rot_quarter : rot (Real.pi / 2) = hodge := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodge, rot]

/-- **The commutant of the rotations is `{a 1 + b J}`.** -/
theorem commutant_rotation (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ φ, A * rot φ = rot φ * A) :
    A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℝ) + A 1 0 • hodge := by
  have h := hA (Real.pi / 2)
  rw [rot_quarter] at h
  have e := fun i j => congrFun (congrFun h i) j
  have e00 := e 0 0; have e01 := e 0 1
  simp [hodge, Matrix.mul_apply, Fin.sum_univ_two] at e00 e01
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodge] <;> linarith

/-- **The elements of square `-1` of the commutant are `± J`.** -/
theorem square_minus_one (a b : ℝ)
    (h : (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • hodge) * (a • 1 + b • hodge) = -1) :
    a = 0 ∧ (b = 1 ∨ b = -1) := by
  have e := fun i j => congrFun (congrFun h i) j
  have e00 := e 0 0; have e10 := e 1 0
  simp [hodge, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  have hab : a * b = 0 := by linarith
  rcases mul_eq_zero.mp hab with ha | hb
  · refine ⟨ha, ?_⟩
    subst ha
    have hb : (b - 1) * (b + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hb with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · subst hb; nlinarith

end QEG.PaperI.Hodge
