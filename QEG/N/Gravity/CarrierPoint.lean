module

public import Mathlib

@[expose] public section

/-!
# Quantum gravity, tanda 7: the compact block of the cube and the margin at the carrier point

* `octahedron_spectrum`: the Gram matrix of the oriented face boundaries of the cube (the
  Laplacian of the dual octahedron: `4` on the diagonal, `-1` between adjacent faces, `0`
  between opposite faces) has the eigenvalue `0` on the constant vector, `4` on the three
  antisymmetric opposite-pair vectors and `6` on the two symmetric zero-sum vectors. These
  six vectors are linearly independent, so the spectrum is `{0, 4, 4, 4, 6, 6}` and the
  harmonic frequencies of the compact block are `(2, 2, 2, √6, √6)`, independent of `g`.
* `quarter_contraction`: on the window where the mixing ratio is at most `1/5`, the
  contraction factor `max(1/4, η/(1 - η))` equals `1/4`.
* `small_cell_margin`: at the carrier point (`B₀,₀ ≤ 7·10⁻⁴⁶`, `μ_τ,₀ ≥ 6.5·10⁻⁵²`,
  `U₀ ≤ 5·10⁻⁹⁵`, `R₀ = 9`, `𝔍₁ = 7/512`) and for every extraction norm `𝔎 ≤ 10³⁰`, the
  three entries of the small-cell parameter are below one: `ε < 1`.
* `scale_range_margin`: the scale range `n* = ⌊1/(108 R₀² U₀ 𝔍₁)⌋` contains the `143`
  pair-blocks between the cell scale and the Hubble length.
-/

namespace QEG.N.Gravity

open Matrix

/-- Faces of the cube, opposite pairs `(0,1)`, `(2,3)`, `(4,5)`. -/
def opposite (i j : Fin 6) : Prop := i ≠ j ∧ i.val / 2 = j.val / 2

instance (i j : Fin 6) : Decidable (opposite i j) := by unfold opposite; infer_instance

/-- The Gram matrix of the oriented face boundaries (Laplacian of the octahedron). -/
def faceGram : Matrix (Fin 6) (Fin 6) ℚ := fun i j =>
  if i = j then 4 else if opposite i j then 0 else -1

def vConst : Fin 6 → ℚ := fun _ => 1
def vA1 : Fin 6 → ℚ := ![1, -1, 0, 0, 0, 0]
def vA2 : Fin 6 → ℚ := ![0, 0, 1, -1, 0, 0]
def vA3 : Fin 6 → ℚ := ![0, 0, 0, 0, 1, -1]
def vS1 : Fin 6 → ℚ := ![1, 1, -1, -1, 0, 0]
def vS2 : Fin 6 → ℚ := ![1, 1, 0, 0, -1, -1]

theorem octahedron_spectrum :
    faceGram *ᵥ vConst = 0 ∧
    faceGram *ᵥ vA1 = (4 : ℚ) • vA1 ∧ faceGram *ᵥ vA2 = (4 : ℚ) • vA2 ∧
    faceGram *ᵥ vA3 = (4 : ℚ) • vA3 ∧
    faceGram *ᵥ vS1 = (6 : ℚ) • vS1 ∧ faceGram *ᵥ vS2 = (6 : ℚ) • vS2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [faceGram, opposite, mulVec, dotProduct, Fin.sum_univ_succ, vConst, vA1, vA2, vA3,
        vS1, vS2] <;> norm_num

/-- The six eigenvectors form a basis: their matrix has nonzero determinant. -/
theorem octahedron_basis :
    (Matrix.of ![vConst, vA1, vA2, vA3, vS1, vS2]).det ≠ 0 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix, vConst, vA1, vA2, vA3,
    vS1, vS2, Fin.succAbove]
  norm_num

/-- The harmonic frequencies are the square roots of the nonzero eigenvalues. -/
theorem harmonic_frequencies : Real.sqrt 4 = 2 ∧ (Real.sqrt 6) ^ 2 = 6 := by
  refine ⟨?_, Real.sq_sqrt (by norm_num)⟩
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem quarter_contraction (η : ℝ) (_h0 : 0 ≤ η) (h : η ≤ 1 / 5) :
    max (1 / 4) (η / (1 - η)) = 1 / 4 := by
  apply max_eq_left
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The small-cell parameter is below one at the carrier point.** -/
theorem small_cell_margin (B μ U K : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 7e-46) (hμ : 6.5e-52 ≤ μ)
    (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    5 * B < 1 ∧ K * 9 * U * (7 / 512) / 27 < 1 ∧ 4 * K * B ^ 2 / ((1 - B) * μ) < 1 := by
  refine ⟨by linarith, ?_, ?_⟩
  · rw [div_lt_one (by norm_num)]
    have : K * 9 * U * (7 / 512) ≤ 1e30 * 9 * 5e-95 * (7 / 512) := by gcongr
    linarith [show (1e30 : ℝ) * 9 * 5e-95 * (7 / 512) < 27 by norm_num]
  · have hden : 0 < (1 - B) * μ := by
      apply mul_pos <;> linarith
    rw [div_lt_one hden]
    have h1 : 4 * K * B ^ 2 ≤ 4 * 1e30 * (7e-46) ^ 2 := by gcongr
    have h2 : (1 - 7e-46) * 6.5e-52 ≤ (1 - B) * μ := by
      apply mul_le_mul (by linarith) hμ (by norm_num) (by linarith)
    have h3 : (4 : ℝ) * 1e30 * (7e-46) ^ 2 < (1 - 7e-46) * 6.5e-52 := by norm_num
    linarith

/-- **The scale range contains every physical length.** -/
theorem scale_range_margin (U : ℝ) (hU0 : 0 < U) (hU : U ≤ 5e-95) :
    143 ≤ ⌊1 / (108 * 9 ^ 2 * U * (7 / 512))⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  have : (143 : ℝ) * (108 * 9 ^ 2 * U * (7 / 512)) ≤ 143 * (108 * 9 ^ 2 * 5e-95 * (7 / 512)) := by
    gcongr
  push_cast
  linarith [show (143 : ℝ) * (108 * 9 ^ 2 * 5e-95 * (7 / 512)) < 1 by norm_num]

end QEG.N.Gravity
