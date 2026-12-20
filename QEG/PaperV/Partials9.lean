module

public import Mathlib

/-!
# Paper V: completion of partially formalized statements (ninth batch)

* Schur-complement reconstruction of the eigenspaces (Supp. Lemma `lem:qeguvfeshbachproperties`(i)):
  `feshbach_lift`, `feshbach_restrict`.
* Triangularity of the Gaussian one-step Jacobian, derived from the Gaussian step (Supp. Cor.
  `cor:qeguvjacobian`): `wickStep`, `wickStep_natDegree`, `wickStep_coeff_self`, `gaussJacobian`,
  `gaussJacobian_triangular`, `gaussJacobian_charpoly`.
-/

@[expose] public section

open Polynomial Matrix

namespace QEG.PaperV.Partials

/-! ## Schur-complement reconstruction of the eigenspaces (Supp. Lemma `lem:qeguvfeshbachproperties`(i)) -/

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- **Lift**: a zero mode `u` of the Feshbach (Schur) operator `A − B D⁻¹ C` lifts to the zero mode
`(u, −D⁻¹ C u)` of the full operator `[[A, B], [C, D]]`. -/
theorem feshbach_lift (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (hD : IsUnit D.det) (u : m → ℝ) (hu : (A - B * D⁻¹ * C) *ᵥ u = 0) :
    fromBlocks A B C D *ᵥ Sum.elim u (-(D⁻¹ * C) *ᵥ u) = 0 := by
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD
  have e1 : A *ᵥ u + B *ᵥ (-(D⁻¹ * C) *ᵥ u) = 0 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      ← sub_eq_add_neg, ← Matrix.sub_mulVec]
    exact hu
  have e2 : C *ᵥ u + D *ᵥ (-(D⁻¹ * C) *ᵥ u) = 0 := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hDD,
      Matrix.one_mul, add_neg_cancel]
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, e1, e2]
  funext x; cases x <;> rfl

/-- **Restriction**: every zero mode `(u, w)` of the full operator has `w = −D⁻¹ C u` and `u` a zero
mode of the Feshbach operator; the reconstruction map is a bijection of the kernels. -/
theorem feshbach_restrict (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) (u : m → ℝ) (w : n → ℝ)
    (h : fromBlocks A B C D *ᵥ Sum.elim u w = 0) :
    w = -(D⁻¹ * C) *ᵥ u ∧ (A - B * D⁻¹ * C) *ᵥ u = 0 := by
  have hDD : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD
  rw [fromBlocks_mulVec] at h
  have h1 : A *ᵥ u + B *ᵥ w = 0 := by
    funext i; have := congrFun h (Sum.inl i); simpa using this
  have h2 : C *ᵥ u + D *ᵥ w = 0 := by
    funext j; have := congrFun h (Sum.inr j); simpa using this
  have hw : w = -(D⁻¹ * C) *ᵥ u := by
    have : D⁻¹ *ᵥ (C *ᵥ u + D *ᵥ w) = 0 := by rw [h2, Matrix.mulVec_zero]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec] at this
    rw [Matrix.neg_mulVec]
    funext i; have := congrFun this i; simp at this ⊢; linarith
  refine ⟨hw, ?_⟩
  rw [hw] at h1
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [Matrix.neg_mulVec, Matrix.mulVec_neg, ← Matrix.mulVec_mulVec] at h1
  funext i; have := congrFun h1 i; simp at this ⊢; linarith

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## Triangularity of the Gaussian one-step Jacobian (Supp. Cor. `cor:qeguvjacobian`) -/

/-- **The Gaussian step on a monomial**: integrating out the fast fluctuation `Y` (moments `m`) in
`(x + Y)^k` gives `∑_j C(k,j) m_{k−j} x^j`. -/
noncomputable def wickStep (m : ℕ → ℝ) (k : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 1), C ((k.choose j : ℝ) * m (k - j)) * X ^ j

/-- **The Gaussian step never raises the degree**: contractions only lower it. -/
theorem wickStep_natDegree (m : ℕ → ℝ) (k : ℕ) : (wickStep m k).natDegree ≤ k := by
  unfold wickStep
  refine (natDegree_sum_le_of_forall_le _ _ fun j hj => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- The diagonal entry: the coefficient of `x^k` in the image of `x^k` is `m₀ = 1`. -/
theorem wickStep_coeff_self (m : ℕ → ℝ) (k : ℕ) : (wickStep m k).coeff k = m 0 := by
  unfold wickStep
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · rw [coeff_C_mul_X_pow, if_pos rfl, Nat.sub_self, Nat.choose_self]; simp
  · intro j _ hj; rw [coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
  · intro h; simp at h

/-- **Block upper-triangular Jacobian**: in the coupling chart ordered by degree, the Gaussian step
followed by the engineering rescaling has matrix `J_{ij} = s_i · [x^i] wickStep(x^j)`, which vanishes
below the diagonal. -/
noncomputable def gaussJacobian (N : ℕ) (m : ℕ → ℝ) (s : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => s i * (wickStep m j).coeff i

theorem gaussJacobian_triangular (N : ℕ) (m : ℕ → ℝ) (s : Fin N → ℝ) :
    (gaussJacobian N m s).BlockTriangular id := by
  intro i j hij
  simp only [gaussJacobian]
  rw [coeff_eq_zero_of_natDegree_lt ((wickStep_natDegree m j).trans_lt (by simpa using hij)),
    mul_zero]

/-- **The spectrum is the diagonal**: `det(J − λ) = ∏ (s_i m₀ − λ)`; with `m₀ = 1` the eigenvalues
are the engineering factors `s_i` (`16, 4, 4, 1, …` and the irrelevant block). -/
theorem gaussJacobian_charpoly (N : ℕ) (m : ℕ → ℝ) (s : Fin N → ℝ) (L : ℝ) :
    (gaussJacobian N m s - L • (1 : Matrix (Fin N) (Fin N) ℝ)).det = ∏ i, (s i * m 0 - L) := by
  have ht : (gaussJacobian N m s - L • (1 : Matrix (Fin N) (Fin N) ℝ)).BlockTriangular id := by
    intro i j hij
    have := gaussJacobian_triangular N m s hij
    simp only [Matrix.sub_apply, Matrix.smul_apply, this, smul_eq_mul]
    rw [Matrix.one_apply_ne (by intro h; subst h; exact lt_irrefl _ hij)]; ring
  rw [Matrix.det_of_isUpperTriangular ht]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [gaussJacobian, wickStep_coeff_self]

end QEG.PaperV.Partials
