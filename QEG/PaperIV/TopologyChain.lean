module

public import Mathlib

/-!
# Paper IV, Section 5: algebraic content of the topological statements

* `sym_rotation`, `sym_reflection` (Thm 5.5): on `Sym²₀(P)` a rotation by `θ` acts as a rotation
  by `2θ` (determinant `+1`) and a reflection as `diag(1, −1)` (determinant `−1`), so the
  determinant characters of `P` and `Sym²₀(P)` agree;
* `power_equivariant`, `Gm_equivariant` (Lemma 5.11): equivariance of the quaternion power and of
  `G_m = −1 + 2h_m h_mᵀ`;
* `spatial_negative` (Prop 5.12): a spatial perturbation of operator norm `< 1` keeps the spatial
  block negative definite, hence the signature `(+,−,−,−)`.
-/

@[expose] public section

namespace QEG.PaperIV.TopologyChain

open Matrix
/-- Rotation by `θ` on `P` acts on `(ε₊, ε×)` as rotation by `2θ` (determinant `+1`); the reflection
`diag(1,−1)` acts as `diag(1,−1)` (determinant `−1`). -/
theorem sym_rotation (θ : ℝ) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
    let ep : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let ex : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    R * ep * Rᵀ = Real.cos (2 * θ) • ep + Real.sin (2 * θ) • ex ∧
    R * ex * Rᵀ = -Real.sin (2 * θ) • ep + Real.cos (2 * θ) • ex ∧
    (!![Real.cos (2 * θ), -Real.sin (2 * θ); Real.sin (2 * θ), Real.cos (2 * θ)] :
      Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  intro R ep ex
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, ep, ex, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, ep, ex, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [h]
  · simp [Matrix.det_fin_two]; nlinarith [h]

theorem sym_reflection :
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let ep : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let ex : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    T * ep * Tᵀ = ep ∧ T * ex * Tᵀ = -ex ∧ T.det = -1 := by
  intro T ep ex
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T, ep, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [T, ex, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [T, Matrix.det_fin_two]

/-- **Conjugation-equivariance of the power map** (Lemma 5.11). -/
theorem power_equivariant {G : Type*} [Group G] (g ζ : G) (m : ℤ) :
    (g * ζ * g⁻¹) ^ m = g * ζ ^ m * g⁻¹ := by
  rw [conj_zpow]

/-- **Equivariance of `G_m`** (Lemma 5.11): if `h(Rx) = R̂ h(x)` with `R̂` orthogonal, then
`−1 + 2 h(Rx) h(Rx)ᵀ = R̂ (−1 + 2 h(x)h(x)ᵀ) R̂ᵀ`. -/
theorem Gm_equivariant (Rh : Matrix (Fin 4) (Fin 4) ℝ) (hR : Rh * Rhᵀ = 1) (u : Fin 4 → ℝ) :
    -1 + 2 • vecMulVec (Rh *ᵥ u) (Rh *ᵥ u) = Rh * (-1 + 2 • vecMulVec u u) * Rhᵀ := by
  have : vecMulVec (Rh *ᵥ u) (Rh *ᵥ u) = Rh * vecMulVec u u * Rhᵀ := by
    ext i j; simp [vecMulVec_apply, mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [this, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, hR,
    Matrix.mul_smul, Matrix.smul_mul]

/-- **Small spatial perturbations stay Lorentzian** (Prop 5.12): if `‖S v‖ ≤ s‖v‖` with `s < 1`,
then `⟨v, (−1 + S)v⟩ < 0` for `v ≠ 0`. -/
theorem spatial_negative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : E →L[ℝ] E) {s : ℝ} (hs : s < 1) (hS : ∀ v, ‖S v‖ ≤ s * ‖v‖) (v : E) (hv : v ≠ 0) :
    inner ℝ v (-v + S v) < 0 := by
  rw [inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have h1 : inner ℝ v (S v) ≤ ‖v‖ * ‖S v‖ := real_inner_le_norm v (S v)
  have h2 : ‖v‖ * ‖S v‖ ≤ ‖v‖ * (s * ‖v‖) := mul_le_mul_of_nonneg_left (hS v) (norm_nonneg v)
  have h3 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have h4 : s * ‖v‖ ^ 2 < 1 * ‖v‖ ^ 2 := mul_lt_mul_of_pos_right hs (pow_pos h3 2)
  nlinarith

end QEG.PaperIV.TopologyChain
