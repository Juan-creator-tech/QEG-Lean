module

public import QEG.Foundations.LorentzDecomposition

/-!
# Coordinate rotations and coordinate boosts

The rotation in the spatial coordinate plane `(i, j)` with `c² + s² = 1` and the boost in the
plane `(0, k)` with `ch² - sh² = 1` preserve the carrier pairing and have determinant one.
-/

@[expose] public section

namespace QEG.Foundations

open QEG.Frames

/-- Rotation in the coordinate plane `(i, j)`. -/
def rot (i j : Fin 4) (c s : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => if k = i then c * x i - s * x j else if k = j then s * x i + c * x j else x k

/-- Boost in the coordinate plane `(0, k)`. -/
def bst (k : Fin 4) (ch sh : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun l => if l = t0 then ch * x t0 + sh * x k else if l = k then sh * x t0 + ch * x k else x l

/-- The coordinate rotation as a linear map. -/
def rotL (i j : Fin 4) (c s : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := rot i j c s
  map_add' x y := by ext k; simp only [rot, Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext k; simp only [rot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- The coordinate boost as a linear map. -/
def bstL (k : Fin 4) (ch sh : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := bst k ch sh
  map_add' x y := by ext l; simp only [bst, Pi.add_apply]; split_ifs <;> ring
  map_smul' r x := by
    ext l; simp only [bst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

/-- Spatial coordinate rotations preserve the pairing. -/
theorem rot_preserves (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (c s : ℝ)
    (hcs : c ^ 2 + s ^ 2 = 1) (x y : Fin 4 → ℝ) :
    gpair (rot i j c s x) (rot i j c s y) = gpair x y := by
  fin_cases i <;> fin_cases j <;>
    simp_all only [Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Fin.reduceFinMk,
      Fin.reduceEq, Fin.zero_eta, not_true_eq_false, ↓reduceIte, gpair, rot] <;>
    first
    | linear_combination (-(x 1 * y 1) - x 2 * y 2) * hcs
    | linear_combination (-(x 1 * y 1) - x 3 * y 3) * hcs
    | linear_combination (-(x 2 * y 2) - x 3 * y 3) * hcs

/-- Coordinate boosts preserve the pairing. -/
theorem bst_preserves (k : Fin 4) (hk : k ≠ 0) (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1)
    (x y : Fin 4 → ℝ) : gpair (bst k ch sh x) (bst k ch sh y) = gpair x y := by
  fin_cases k <;>
    simp_all only [Fin.mk_one, Fin.isValue, ne_eq, one_ne_zero, not_false_eq_true, Fin.reduceFinMk,
      Fin.reduceEq, Fin.zero_eta, not_true_eq_false, ↓reduceIte, gpair, t0_eq, bst] <;>
    first
    | linear_combination (x 0 * y 0 - x 1 * y 1) * h
    | linear_combination (x 0 * y 0 - x 2 * y 2) * h
    | linear_combination (x 0 * y 0 - x 3 * y 3) * h

/-- A coordinate rotation is undone by the opposite rotation. -/
theorem rot_inv (i j : Fin 4) (hij : i ≠ j) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1)
    (x : Fin 4 → ℝ) : rot i j c (-s) (rot i j c s x) = x := by
  ext k
  have hji : j ≠ i := hij.symm
  by_cases hk : k = i
  · subst hk; simp [rot, hji]; linear_combination x k * hcs
  · by_cases hk' : k = j
    · subst hk'; simp [rot, hk]; linear_combination x k * hcs
    · simp [rot, hk, hk']

/-- A coordinate boost is undone by the opposite boost. -/
theorem bst_inv (k : Fin 4) (hk : k ≠ 0) (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1)
    (x : Fin 4 → ℝ) : bst k ch (-sh) (bst k ch sh x) = x := by
  ext l
  by_cases hl : l = 0
  · subst hl; simp [bst, hk]; linear_combination x 0 * h
  · by_cases hl' : l = k
    · subst hl'; simp [bst, hl]; linear_combination x l * h
    · simp [bst, hl, hl']

/-- Two coordinate columns `e_i`, `e_j`. -/
def colsU (i j : Fin 4) : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun a t => if t = 0 then (if a = i then 1 else 0) else (if a = j then 1 else 0)

/-- Rows of the rank-two part of a map acting as `[[p, q], [r, w]] - 1` on the plane
`(i, j)`. -/
def rowsV (i j : Fin 4) (p q r w : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun t b =>
    if t = 0 then (if b = i then p - 1 else if b = j then q else 0)
    else (if b = i then r else if b = j then w - 1 else 0)

/-- A map that is the identity off a coordinate plane has the determinant of its block. -/
theorem det_plane (i j : Fin 4) (hij : i ≠ j) (p q r w : ℝ) :
    (1 + colsU i j * rowsV i j p q r w).det = p * w - q * r := by
  have hji : j ≠ i := hij.symm
  rw [Matrix.det_one_add_mul_comm, Matrix.det_fin_two]
  simp [Matrix.mul_apply, colsU, rowsV, mul_ite, Finset.sum_ite_eq', hji]

theorem rot_matrix (i j : Fin 4) (hij : i ≠ j) (c s : ℝ) :
    LinearMap.toMatrix' (rotL i j c s) = 1 + colsU i j * rowsV i j c (-s) s c := by
  have hji : j ≠ i := hij.symm
  ext a b
  simp only [LinearMap.toMatrix'_apply, rotL, LinearMap.coe_mk, AddHom.coe_mk, rot,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, colsU, rowsV, Matrix.of_apply,
    Matrix.one_apply, Pi.single_apply]
  by_cases ha : a = i <;> by_cases hb : b = i <;> by_cases ha' : a = j <;>
    by_cases hb' : b = j <;> simp_all [eq_comm]

theorem bst_matrix (k : Fin 4) (hk : k ≠ 0) (ch sh : ℝ) :
    LinearMap.toMatrix' (bstL k ch sh) = 1 + colsU 0 k * rowsV 0 k ch sh sh ch := by
  have hk0 : (0 : Fin 4) ≠ k := fun e => hk e.symm
  ext a b
  simp only [LinearMap.toMatrix'_apply, bstL, LinearMap.coe_mk, AddHom.coe_mk, bst,
    Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, colsU, rowsV, Matrix.of_apply,
    Matrix.one_apply, Pi.single_apply]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases ha' : a = k <;>
    by_cases hb' : b = k <;> simp_all [eq_comm]

/-- Coordinate rotations have determinant one. -/
theorem rot_det (i j : Fin 4) (hij : i ≠ j) (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    LinearMap.det (rotL i j c s) = 1 := by
  rw [← LinearMap.det_toMatrix', rot_matrix i j hij, det_plane i j hij]
  linear_combination hcs

/-- Coordinate boosts have determinant one. -/
theorem bst_det (k : Fin 4) (hk : k ≠ 0) (ch sh : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) :
    LinearMap.det (bstL k ch sh) = 1 := by
  rw [← LinearMap.det_toMatrix', bst_matrix k hk, det_plane 0 k (fun e => hk e.symm)]
  linear_combination h

/-- Givens step: a rotation of the plane `(a, b)` sends it to `(√(a²+b²), 0)`. -/
theorem givens (a b : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c * a - s * b = Real.sqrt (a ^ 2 + b ^ 2)
    ∧ s * a + c * b = 0 := by
  set r := Real.sqrt (a ^ 2 + b ^ 2) with hr
  by_cases h0 : r = 0
  · have hab : a ^ 2 + b ^ 2 = 0 := by
      have := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b)); rw [← hr, h0] at this
      linarith
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨1, 0, by norm_num, by rw [h0, ha, hb]; ring, by rw [ha, hb]; ring⟩
  · have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg a) (sq_nonneg b))
    refine ⟨a / r, -b / r, ?_, ?_, ?_⟩
    · field_simp; linarith
    · field_simp; linarith
    · field_simp; ring

end QEG.Foundations
