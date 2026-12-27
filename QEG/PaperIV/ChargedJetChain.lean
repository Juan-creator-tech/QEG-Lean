module

public import Mathlib

/-!
# Paper IV, Lemma 4.22 and Thm 4.23: complements

* `invariant_form_plane`: a symmetric form on `ℂ ≅ ℝ²` invariant under the quarter turn is a multiple
  of `|x|²` (so `T*G_⊥T`, `T*G_∥T`, `T*MT` are `⟨v_e, ·v_e⟩|x|²`);
* `storage_coefficient`: with `d²Q[v_h,v_h] = |h|² = 1`, the coefficient `(d²Q)²/(8DD*)` is
  `1/(8DD*) = c₄/4` for `c₄ = (2DD*)⁻¹`.
-/

@[expose] public section

namespace QEG.PaperIV.ChargedJetChain

open Matrix

/-- A symmetric `2 × 2` form invariant under the quarter turn `J = [[0,-1],[1,0]]` is scalar. -/
theorem invariant_form_plane (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (hJ : (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * B * !![0, -1; 1, 0] = B) :
    B = B 0 0 • 1 := by
  have s : B 0 1 = B 1 0 := by
    have := congrFun (congrFun hB 1) 0; simpa [transpose_apply] using this
  have e00 := congrFun (congrFun hJ 0) 0
  have e01 := congrFun (congrFun hJ 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply] at e00 e01
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> linarith

/-- **Riesz-storage coefficient on the plane** (Lemma 4.22): `(|h|²)²/(8DD*)` at `|h| = 1` is
`1/(8DD*) = c₄/4` with `c₄ = (2DD*)⁻¹`. -/
theorem storage_coefficient (D : ℝ) (hD : D ≠ 0) :
    (1 : ℝ) ^ 2 / (8 * D) = 1 / (8 * D) ∧ 1 / (8 * D) = (2 * D)⁻¹ / 4 := by
  constructor
  · ring
  · field_simp; ring

end QEG.PaperIV.ChargedJetChain
