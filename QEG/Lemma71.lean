module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Lemma 7.1: the persistent primitive return, derived

The return `R(s) = e^{sB}` of a retained datum on an irreducible primitive block is
carried by automorphisms that commute with the connected stabilizer (naturality) and
preserve the recorded inertia form `M`. This file derives `B² = -ω² I`, `ω > 0`, and
`K = ω² M` from these facts alone:

* `schur`: an operator commuting with an irreducible family is zero or invertible.
* `minpoly_irreducible`: the minimal polynomial of `B` over `ℝ` is irreducible, since
  every polynomial in `B` commutes with the family.
* `quadratic_structure`: an irreducible real polynomial has degree one or two (the
  fundamental theorem of algebra, in Mathlib), so either `B = b I` or
  `(B - b I)² = -ω² I` with `ω > 0`.
* `persistent_return_derived`: if `B` also preserves `M` (`Bᵀ M + M B = 0`), is not
  zero (a nontrivial return) and solves the one-pole equation `M B² + K = 0`, then
  `B² = -ω² I` with `ω > 0` and `K = ω² M`.
-/

namespace QEG.Lemma71

open Matrix Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The block is irreducible under the family `S`: no subspace other than `0` and the
whole block is invariant. -/
def IrreducibleBlock (S : Set (Matrix n n ℝ)) : Prop :=
  ∀ V : Submodule ℝ (n → ℝ), (∀ A ∈ S, ∀ v ∈ V, A *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤

/-- **Schur's lemma.** An operator commuting with an irreducible family is zero or
invertible. -/
theorem schur {S : Set (Matrix n n ℝ)} (hS : IrreducibleBlock S) {T : Matrix n n ℝ}
    (hT : ∀ A ∈ S, Commute A T) : T = 0 ∨ IsUnit T := by
  let V : Submodule ℝ (n → ℝ) := LinearMap.ker (Matrix.toLin' T)
  have hV : ∀ A ∈ S, ∀ v ∈ V, A *ᵥ v ∈ V := by
    intro A hA v hv
    simp only [V, LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← (hT A hA).eq, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  rcases hS V hV with h | h
  · right
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have : Matrix.toLin' T x = Matrix.toLin' T y := by simpa [Matrix.toLin'_apply] using hxy
    exact (LinearMap.ker_eq_bot.mp h) this
  · left
    have h0 : Matrix.toLin' T = 0 := LinearMap.ker_eq_top.mp h
    exact Matrix.toLin'.injective (by rw [h0, map_zero])

theorem commute_algebraMap (a : ℝ) (A : Matrix n n ℝ) :
    Commute A (algebraMap ℝ (Matrix n n ℝ) a) := (Algebra.commutes a A).symm

/-- Every polynomial in `B` commutes with whatever commutes with `B`. -/
theorem commute_aeval {A B : Matrix n n ℝ} (h : Commute A B) (p : ℝ[X]) :
    Commute A (aeval B p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact commute_algebraMap a A
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial k a _ =>
    rw [map_mul, map_pow, aeval_X, aeval_C]
    exact (commute_algebraMap a A).mul_right (h.pow_right (k + 1))

/-- **The minimal polynomial is irreducible.** -/
theorem minpoly_irreducible [Nonempty n] {S : Set (Matrix n n ℝ)} (hS : IrreducibleBlock S)
    {B : Matrix n n ℝ} (hB : ∀ A ∈ S, Commute A B) : Irreducible (minpoly ℝ B) := by
  have hint : IsIntegral ℝ B := Matrix.isIntegral B
  have hne : minpoly ℝ B ≠ 0 := minpoly.ne_zero hint
  rw [irreducible_iff]
  refine ⟨minpoly.not_isUnit ℝ B, fun f g hfg => ?_⟩
  have h0 : aeval B f * aeval B g = 0 := by rw [← map_mul, ← hfg, minpoly.aeval]
  rcases schur hS (fun A hA => commute_aeval (hB A hA) f) with hf | hf
  · obtain ⟨h, hh⟩ := minpoly.dvd ℝ B hf
    right
    have e : minpoly ℝ B * (h * g) = minpoly ℝ B * 1 := by
      rw [mul_one, ← mul_assoc, ← hh, ← hfg]
    have e' := mul_left_cancel₀ hne e
    exact isUnit_iff_exists_inv.mpr ⟨h, by rw [mul_comm]; exact e'⟩
  · have hg : aeval B g = 0 := (hf.mul_right_eq_zero).mp h0
    obtain ⟨h, hh⟩ := minpoly.dvd ℝ B hg
    left
    have e : minpoly ℝ B * (h * f) = minpoly ℝ B * 1 := by
      rw [mul_one, ← mul_assoc, ← hh, mul_comm, ← hfg]
    have e' := mul_left_cancel₀ hne e
    exact isUnit_iff_exists_inv.mpr ⟨h, by rw [mul_comm]; exact e'⟩

/-- **The quadratic structure of the return.** Either `B = b I`, or
`(B - b I)² = -ω² I` with `ω > 0`. -/
theorem quadratic_structure [Nonempty n] {S : Set (Matrix n n ℝ)} (hS : IrreducibleBlock S)
    {B : Matrix n n ℝ} (hB : ∀ A ∈ S, Commute A B) :
    ∃ b : ℝ, B = b • (1 : Matrix n n ℝ) ∨
      ∃ ω : ℝ, 0 < ω ∧ (B - b • 1) * (B - b • 1) = -(ω ^ 2) • (1 : Matrix n n ℝ) := by
  have hirr := minpoly_irreducible hS hB
  set p := minpoly ℝ B with hp
  have hint : IsIntegral ℝ B := Matrix.isIntegral B
  have hmon : p.Monic := minpoly.monic hint
  have hdeg2 : p.natDegree ≤ 2 := hirr.natDegree_le_two
  have hdeg1 : 0 < p.natDegree := Irreducible.natDegree_pos hirr
  have hq := eq_quadratic_of_degree_le_two (natDegree_le_iff_degree_le.mp hdeg2)
  have hev : p.coeff 2 • (B * B) + p.coeff 1 • B + p.coeff 0 • (1 : Matrix n n ℝ) = 0 := by
    have := minpoly.aeval ℝ B
    rw [← hp, hq] at this
    simpa [Algebra.algebraMap_eq_smul_one, pow_two, map_add, map_mul, aeval_C, aeval_X] using this
  rcases (show p.natDegree = 1 ∨ p.natDegree = 2 by omega) with h1 | h2
  · -- `B` is a multiple of the identity
    have hc2 : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1 : p.coeff 1 = 1 := by
      have := hmon.coeff_natDegree; rwa [h1] at this
    refine ⟨-p.coeff 0, Or.inl ?_⟩
    rw [hc2, hc1, zero_smul, zero_add, one_smul] at hev
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact hev
  · have hc2 : p.coeff 2 = 1 := by
      have := hmon.coeff_natDegree; rwa [h2] at this
    rw [hc2, one_smul] at hev
    set a := p.coeff 1
    set c := p.coeff 0
    -- no real root
    have hnoroot : ∀ r : ℝ, r ^ 2 + a * r + c ≠ 0 := by
      intro r hr
      have hroot : IsRoot p r := by
        rw [IsRoot, hq]; simp [hc2]; linear_combination hr
      have := degree_eq_one_of_irreducible_of_root hirr hroot
      rw [degree_eq_natDegree hirr.ne_zero, h2] at this
      exact absurd this (by decide)
    have hpos : 0 < c - a ^ 2 / 4 := by
      by_contra hle
      push Not at hle
      apply hnoroot (-a / 2 + Real.sqrt (a ^ 2 / 4 - c))
      have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 / 4 - c by linarith)
      linear_combination hs
    refine ⟨-a / 2, Or.inr ⟨Real.sqrt (c - a ^ 2 / 4), Real.sqrt_pos.mpr hpos, ?_⟩⟩
    rw [Real.sq_sqrt hpos.le]
    have e : (B - (-a / 2) • (1 : Matrix n n ℝ)) * (B - (-a / 2) • 1) =
        (B * B + a • B + c • 1) + (a ^ 2 / 4 - c) • (1 : Matrix n n ℝ) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module
    rw [e, hev, zero_add]
    congr 1; ring

/-- **Lemma 7.1, with no return hypothesis.** On a block irreducible under the
connected stabilizer, let the return generator `B` commute with the stabilizer
(naturality), preserve the recorded inertia form `M` (`Bᵀ M + M B = 0`), be nonzero
(a nontrivial return) and solve the one-pole equation `M B² + K = 0`. Then
`B² = -ω² I` with `ω > 0` and `K = ω² M`. -/
theorem persistent_return_derived [Nonempty n] {S : Set (Matrix n n ℝ)}
    (hS : IrreducibleBlock S) {B : Matrix n n ℝ} (hB : ∀ A ∈ S, Commute A B)
    (M K : Matrix n n ℝ) (hM : M.det ≠ 0) (hpres : Bᵀ * M + M * B = 0) (hB0 : B ≠ 0)
    (hosc : M * (B * B) + K = 0) :
    ∃ ω : ℝ, 0 < ω ∧ B * B = -(ω ^ 2) • (1 : Matrix n n ℝ) ∧ K = ω ^ 2 • M := by
  have hMu : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hM)
  have hM0 : M ≠ 0 := by
    intro h; rw [h] at hM; simp at hM
  have hBM : Bᵀ * M = -(M * B) := eq_neg_of_add_eq_zero_left hpres
  obtain ⟨b, hcase⟩ := quadratic_structure hS hB
  rcases hcase with hb | ⟨ω, hω, hsq⟩
  · -- `B = b I` and preservation give `b = 0`
    exfalso
    rw [hb] at hpres
    simp only [transpose_smul, transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one] at hpres
    have h2 : (2 * b) • M = 0 := by rw [two_mul, add_smul]; exact hpres
    rcases smul_eq_zero.mp h2 with h | h
    · apply hB0; rw [hb, show b = 0 by linarith, zero_smul]
    · exact hM0 h
  · -- `B² = 2b B - (b² + ω²) I`
    have hB2 : B * B = (2 * b) • B - (b ^ 2 + ω ^ 2) • (1 : Matrix n n ℝ) := by
      have e : (B - b • (1 : Matrix n n ℝ)) * (B - b • 1) =
          B * B - (2 * b) • B + b ^ 2 • (1 : Matrix n n ℝ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one]
        module
      rw [e] at hsq
      have : B * B = (2 * b) • B - b ^ 2 • (1 : Matrix n n ℝ) + -(ω ^ 2) • 1 := by
        rw [← hsq]; abel
      rw [this]; module
    -- conjugating by `M`: `(B²)ᵀ M = M B²`
    have hT : (B * B)ᵀ * M = M * (B * B) := by
      rw [transpose_mul, Matrix.mul_assoc, hBM, Matrix.mul_neg, ← Matrix.mul_assoc, hBM,
        Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
    have h4 : (4 * b) • (M * B) = 0 := by
      have e1 : (B * B)ᵀ * M = -((2 * b) • (M * B)) - (b ^ 2 + ω ^ 2) • M := by
        rw [hB2, transpose_sub, transpose_smul, transpose_smul, transpose_one, Matrix.sub_mul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hBM, smul_neg]
      have e2 : M * (B * B) = (2 * b) • (M * B) - (b ^ 2 + ω ^ 2) • M := by
        rw [hB2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
      rw [e1, e2] at hT
      have : (4 * b) • (M * B) = (2 * b) • (M * B) - (b ^ 2 + ω ^ 2) • M -
          (-((2 * b) • (M * B)) - (b ^ 2 + ω ^ 2) • M) := by module
      rw [this, ← hT, sub_self]
    have hb0 : b = 0 := by
      rcases smul_eq_zero.mp h4 with h | h
      · linarith
      · exfalso; apply hB0
        have := congrArg (fun X => M⁻¹ * X) h
        simp only [Matrix.mul_zero] at this
        rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hM), Matrix.one_mul] at this
    have hBB : B * B = -(ω ^ 2) • (1 : Matrix n n ℝ) := by
      rw [hB2, hb0]; module
    refine ⟨ω, hω, hBB, ?_⟩
    have : K = -(M * (B * B)) := eq_neg_of_add_eq_zero_right hosc
    rw [this, hBB, Matrix.mul_smul, Matrix.mul_one, neg_smul, neg_neg]

end QEG.Lemma71
