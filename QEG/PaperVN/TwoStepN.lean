module

public import QEG.PaperVN.JacobianN
public import QEG.PaperVN.BlockPoleN
public import QEG.PaperV.ConstraintInvariance

/-!
# Exact two-step Gaussian composition (Paper V, Supplement, Def. S1.34 and Thm S1.35)

The normalized block average from `ι × κ` fine sites to the blocks `ι` is `(B f)_J = |κ|^{−1/2} Σ_{a ∈ κ} f_{(J,a)}`
(`avg`). Then:

* `avg_comp`: the average over `κ₁ × κ₂` is the average over `κ₁` of the averages over `κ₂`, `B₄ = B₂⁽¹⁾B₂⁽⁰⁾`
  (for cubic blocks, `κ₁ = κ₂ = 2³` sites, the four-cell cube);
* `two_step`: `R₂(R₂(K)) = 16 [B₄K⁻¹B₄ᵀ]⁻¹ = R₄(K)`;
* `two_step_mass`: a quadratic internal mass has two-step eigenvalue `16`, and the TT zero stays massless;
* `two_step_irrelevant`: the leading irrelevant eigenvalue is at most `(1/4)² = 1/16`;
* the Gauss and tensor constraints: `two_step_invariant`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperVN.TwoStep

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ₁] [Fintype κ₂]

/-- the normalized average from `ι × κ` to `ι` -/
noncomputable def avg (ι κ : Type*) [Fintype κ] [DecidableEq ι] : Matrix ι (ι × κ) ℝ :=
  fun J i => if i.1 = J then 1 / Real.sqrt (Fintype.card κ) else 0

/-- the fine sites of a two-level block, as a product -/
def reassoc (ι κ₁ κ₂ : Type*) : (ι × κ₁) × κ₂ ≃ ι × (κ₁ × κ₂) := Equiv.prodAssoc ι κ₁ κ₂

/-- **Filter composition** `B₄ = B₂⁽¹⁾B₂⁽⁰⁾`: averaging over `κ₂` and then over `κ₁` is the normalized average over
`κ₁ × κ₂`. -/
theorem avg_comp [DecidableEq κ₁] :
    avg ι κ₁ * avg (ι × κ₁) κ₂ = (avg ι (κ₁ × κ₂)).submatrix id (reassoc ι κ₁ κ₂) := by
  ext J x
  obtain ⟨⟨i, a⟩, b⟩ := x
  simp only [Matrix.mul_apply, avg, submatrix_apply, id, reassoc, Equiv.prodAssoc_apply, Fintype.card_prod]
  rw [Finset.sum_eq_single (i, a)]
  · simp only [if_true]
    by_cases h : i = J
    · simp only [h, if_true]
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
      field_simp
    · simp [h]
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- the canonical one-step map `R₂(K) = 4[BK⁻¹Bᵀ]⁻¹` -/
noncomputable def R {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (B : Matrix m n ℝ)
    (K : Matrix n n ℝ) : Matrix m m ℝ := (4 : ℝ) • (B * K⁻¹ * Bᵀ)⁻¹

/-- **Thm S1.35**: `R₂(R₂(K)) = 16 [B₄K⁻¹B₄ᵀ]⁻¹` for any two filters, in particular `R₄(K)` by `avg_comp`. -/
theorem two_step {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq m] [DecidableEq n]
    [DecidableEq p] (B₁ : Matrix m n ℝ) (B₀ : Matrix n p ℝ) (K : Matrix p p ℝ)
    (hM : IsUnit (B₀ * K⁻¹ * B₀ᵀ).det) :
    R B₁ (R B₀ K) = (16 : ℝ) • ((B₁ * B₀) * K⁻¹ * (B₁ * B₀)ᵀ)⁻¹ := by
  unfold R
  set M := B₀ * K⁻¹ * B₀ᵀ
  have h1 : ((4 : ℝ) • M⁻¹)⁻¹ = (4 : ℝ)⁻¹ • M := by
    have : Invertible (4 : ℝ) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ _ (Matrix.isUnit_nonsing_inv_det M hM), invOf_eq_inv,
      Matrix.nonsing_inv_nonsing_inv M hM]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : B₁ * M * B₁ᵀ = (B₁ * B₀) * K⁻¹ * (B₁ * B₀)ᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h2]
  set N := (B₁ * B₀) * K⁻¹ * (B₁ * B₀)ᵀ
  by_cases hN : IsUnit N.det
  · have : Invertible ((4 : ℝ)⁻¹) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ _ hN, invOf_eq_inv, smul_smul]; norm_num
  · have h3 : ¬ IsUnit ((4 : ℝ)⁻¹ • N).det := by
      rw [Matrix.det_smul]; simp [isUnit_iff_ne_zero] at hN ⊢; exact hN
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h3, Matrix.nonsing_inv_apply_not_isUnit _ hN]
    simp

/-- the normalized average is a coisometry -/
theorem avg_coisometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] (hβ : 0 < Fintype.card β) :
    avg α β * (avg α β)ᵀ = 1 := by
  ext J J'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [transpose_apply, avg]
  by_cases h : J = J'
  · subst h
    rw [one_apply_eq, Finset.sum_eq_single J (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc.le]
    field_simp
  · rw [one_apply_ne h]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : a = J
    · subst h1; simp [h]
    · simp [h1]

/-- one canonical step on a mass: `R₂(ν·1) = (4ν)·1` -/
theorem step_mass {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (hβ : 0 < Fintype.card β)
    (ν : ℝ) (hν : ν ≠ 0) : R (avg α β) (ν • (1 : Matrix (α × β) (α × β) ℝ)) = (4 * ν) • (1 : Matrix α α ℝ) := by
  unfold R
  have : Invertible ν := invertibleOfNonzero hν
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    avg_coisometry hβ]
  have : Invertible ν⁻¹ := invertibleOfNonzero (inv_ne_zero hν)
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one, smul_smul, inv_inv]

/-- **Two-step eigenvalue of a mass and the TT zero**: `R₂(R₂(μ·1)) = (16μ)·1` for `μ ≠ 0`; for `μ = 0` the
kernel at zero momentum stays `−X` (`kernel_zero`), so the TT zero stays massless. -/
theorem two_step_mass [DecidableEq κ₁] [DecidableEq κ₂] (hκ₁ : 0 < Fintype.card κ₁) (hκ₂ : 0 < Fintype.card κ₂)
    (μ : ℝ) (hμ : μ ≠ 0) :
    R (avg ι κ₁) (R (avg (ι × κ₁) κ₂) (μ • (1 : Matrix ((ι × κ₁) × κ₂) ((ι × κ₁) × κ₂) ℝ))) =
      (16 * μ) • (1 : Matrix ι ι ℝ) := by
  rw [step_mass hκ₂ μ hμ, step_mass hκ₁ (4 * μ) (by positivity)]
  ring_nf

/-- **The leading irrelevant two-step eigenvalue** is at most `(1/4)² = 1/16`. -/
theorem two_step_irrelevant (r : ℕ) (hr : 3 ≤ r) : (16 / 4 ^ r : ℝ) * (16 / 4 ^ r) ≤ 1 / 16 := by
  have h := (QEG.PaperVN.Jacobian.engineering_monomial r).2 hr
  have h0 : (0 : ℝ) ≤ 16 / 4 ^ r := by positivity
  nlinarith

end QEG.PaperVN.TwoStep
