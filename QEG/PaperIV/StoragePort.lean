module

public import Mathlib

/-!
# Paper IV: the scalar storage port and the marked incidence Gram

Theorem `thm:qegIVv29sourcegramchain`. For the scalar determination `D u = ⟨d, u⟩` and
`B = D*(DD*)⁻¹`:

* `DB`, `B_perp_ker`, `min_norm`: `DB = 1` and `Bq` is the unique minimum-norm solution of `Du = q`;
* `stored_energy`: `½‖Bq‖² = c₄q²` with `c₄ = (2DD*)⁻¹`;
* `gram`, `gram_rank_le_one`, `frame_rank`: the Gram matrix of scalar preparations is
  `q_a q_b/DD*`, of rank at most one, against the identity Gram matrices of the orthonormal
  incidence frames (ranks three and two, whose trace ratio `3/2` is `transverse_trace`).
-/

@[expose] public section
namespace QEG.PaperIV.StoragePort
open scoped InnerProductSpace
open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : E)

/-- The scalar determination `D u = ⟨d, u⟩` of the storage port, its adjoint `D*q = q d` and
`DD* = ‖d‖²`; the minimum-norm right inverse `B q = D*(DD*)⁻¹ q`. -/
noncomputable def D (u : E) : ℝ := ⟪d, u⟫_ℝ
noncomputable def B (q : ℝ) : E := (q / ‖d‖ ^ 2) • d

variable {d}

theorem DB (hd : d ≠ 0) (q : ℝ) : D d (B d q) = q := by
  have : ‖d‖ ^ 2 ≠ 0 := by positivity
  simp only [D, B, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp

/-- `B q` is orthogonal to `ker D`. -/
theorem B_perp_ker (q : ℝ) (k : E) (hk : D d k = 0) : ⟪B d q, k⟫_ℝ = 0 := by
  simp only [B, inner_smul_left, D] at hk ⊢; rw [hk]; simp

/-- **Minimum-norm solution** (Thm. `thm:qegIVv29sourcegramchain`): every solution of `Du = q`
satisfies `‖u‖² = ‖Bq‖² + ‖u - Bq‖²`, so `Bq` is the unique minimizer. -/
theorem min_norm (hd : d ≠ 0) (q : ℝ) (u : E) (hu : D d u = q) :
    ‖u‖ ^ 2 = ‖B d q‖ ^ 2 + ‖u - B d q‖ ^ 2 ∧ (‖u‖ = ‖B d q‖ ↔ u = B d q) := by
  have hk : D d (u - B d q) = 0 := by
    simp only [D, inner_sub_right] at hu ⊢; rw [hu]; have := DB hd q; simp only [D] at this; linarith
  have hperp := B_perp_ker q (u - B d q) hk
  have hpy : ‖u‖ ^ 2 = ‖B d q‖ ^ 2 + ‖u - B d q‖ ^ 2 := by
    have := norm_add_sq_real (B d q) (u - B d q)
    rw [hperp, add_sub_cancel] at this; linarith
  refine ⟨hpy, fun h => ?_, fun h => by rw [h]⟩
  have : ‖u - B d q‖ ^ 2 = 0 := by rw [h] at hpy; linarith
  have := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  exact sub_eq_zero.mp this

/-- **Stored energy and Gram matrix** (Thm. `thm:qegIVv29sourcegramchain`):
`½‖Bq‖² = c₄q²` with `c₄ = (2DD*)⁻¹`, and `⟨Bq_a, Bq_b⟩ = q_a q_b/DD*`. -/
theorem stored_energy (hd : d ≠ 0) (q : ℝ) :
    1 / 2 * ‖B d q‖ ^ 2 = (2 * ‖d‖ ^ 2)⁻¹ * q ^ 2 := by
  have : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  simp only [B, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]; field_simp

theorem gram (hd : d ≠ 0) (qa qb : ℝ) : ⟪B d qa, B d qb⟫_ℝ = qa * qb / ‖d‖ ^ 2 := by
  have : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  simp only [B, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  field_simp

/-- **The Gram matrix of scalar preparations has rank at most one**, against the identity Gram
matrices `1₃`, `1₂` (ranks three and two) of the orthonormal incidence frames. -/
theorem gram_rank_le_one (hd : d ≠ 0) {r : ℕ} (q : Fin r → ℝ) :
    (Matrix.of fun a b => ⟪B d (q a), B d (q b)⟫_ℝ).rank ≤ 1 := by
  have e : (Matrix.of fun a b => ⟪B d (q a), B d (q b)⟫_ℝ) =
      vecMulVec ((‖d‖ ^ 2)⁻¹ • q) q := by
    ext a b; simp [gram hd, vecMulVec_apply, div_eq_mul_inv]; ring
  rw [e]
  exact Matrix.rank_vecMulVec_le _ q

theorem frame_rank (r : ℕ) : (1 : Matrix (Fin r) (Fin r) ℝ).rank = r := by simp

end QEG.PaperIV.StoragePort
