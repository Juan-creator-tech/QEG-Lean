module

public import Mathlib

@[expose] public section

/-!
# Quantum gravity, tanda 2: Gaussian blocking keeps the physical pole

A finite-resolution quadratic operator splits into slow (retained) and fast (blocked)
modes, `K = [[A, B], [C, D]]`, with the fast block `D` gapped (invertible). Blocking the
fast modes replaces `K` by the Schur complement `S = A - B D⁻¹ C` on the slow modes.

* `blocking_det`: `det K = det D · det S`. Since `det D ≠ 0`, the zeros of `det K` (the
  poles of the propagator) are exactly the zeros of `det S`: blocking keeps the pole.
* `blocking_pole_iff`: `det K = 0 ↔ det S = 0`.
* `blocking_kernel`: a configuration `(s, f)` solves the full equations exactly when
  `f = -D⁻¹ C s` and `S s = 0`: the slow solutions of the blocked theory are the
  solutions of the full theory.
-/

namespace QEG.N.Gravity

open Matrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The blocked (Schur-complement) operator on the slow modes. -/
noncomputable def blocked (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) : Matrix m m ℝ := A - B * D⁻¹ * C

theorem blocking_det (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) :
    (fromBlocks A B C D).det = D.det * (blocked A B C D).det := by
  let _ : Invertible D := D.invertibleOfIsUnitDet hD
  rw [det_fromBlocks₂₂, blocked, invOf_eq_nonsing_inv]

/-- **Blocking keeps the pole.** -/
theorem blocking_pole_iff (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) :
    (fromBlocks A B C D).det = 0 ↔ (blocked A B C D).det = 0 := by
  rw [blocking_det A B C D hD, mul_eq_zero]
  have : D.det ≠ 0 := hD.ne_zero
  tauto

omit [DecidableEq m] in
/-- **The blocked solutions are the full solutions.** -/
theorem blocking_kernel (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ)
    (D : Matrix n n ℝ) (hD : IsUnit D.det) (s : m → ℝ) (f : n → ℝ) :
    (A *ᵥ s + B *ᵥ f = 0 ∧ C *ᵥ s + D *ᵥ f = 0) ↔
      (f = -(D⁻¹ *ᵥ (C *ᵥ s)) ∧ blocked A B C D *ᵥ s = 0) := by
  have hinv : D⁻¹ * D = 1 := nonsing_inv_mul D hD
  have hinv' : D * D⁻¹ = 1 := mul_nonsing_inv D hD
  constructor
  · rintro ⟨h1, h2⟩
    have hf : f = -(D⁻¹ *ᵥ (C *ᵥ s)) := by
      have : D⁻¹ *ᵥ (C *ᵥ s + D *ᵥ f) = 0 := by rw [h2, mulVec_zero]
      rw [mulVec_add, mulVec_mulVec f D⁻¹ D, hinv, one_mulVec] at this
      exact eq_neg_of_add_eq_zero_right this
    refine ⟨hf, ?_⟩
    rw [hf, mulVec_neg] at h1
    simp only [blocked, sub_mulVec, ← mulVec_mulVec]
    rw [← sub_eq_add_neg] at h1
    exact h1
  · rintro ⟨hf, hS⟩
    subst hf
    constructor
    · simp only [blocked, sub_mulVec, ← mulVec_mulVec] at hS
      rw [mulVec_neg, ← sub_eq_add_neg]
      exact hS
    · rw [mulVec_neg, mulVec_mulVec, hinv', one_mulVec, add_neg_cancel]

end QEG.N.Gravity
