module

public import Mathlib

/-!
# Paper III, Supplement Proposition S6.1 and Corollary S5.8

* `invariant_constant`, `invariant_line`: a vector on a finite set invariant under a transitive action is
  constant, so the fixed subspace is the line of the mean (S6.1 (i));
* `scalar_line_count`: the count `1 · 1 = 1` of S6.1 (iii) (the split `Sym²(ℝ³) = 1 ⊕ 5` is
  `trace_shear_split`, `PaperIII/TraceShear`);
* `pair_trace`, `pair_shear`: the second Feshbach term of the vertices `3u/(2n)` and `u/(4n)`, measured against
  `(δu/4)τ₀⁴`, equals `−18 J⁽ⁿ⁾ u²` and `−½ J⁽ⁿ⁾ u²` with `J⁽ⁿ⁾ = (4n²)⁻¹ Σ ω⁻²(2ω − ε)⁻¹`; `five_shear`: `5 · ½ = 5/2`;
* `bubble_ratio`: the ratios `J⁽ⁿ⁾(ε)/J⁽ⁿ⁾(0)` do not depend on `n`;
* `orthogonal_contraction`: `⟨Ov, (OROᵀ)Ov⟩ = ⟨v, Rv⟩` for orthogonal `O` (S5.8, basis invariance).
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix

theorem invariant_constant {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (v : X → ℝ) (hv : ∀ (g : G) x, v (g • x) = v x) (x₀ : X) : ∀ x, v x = v x₀ := by
  intro x
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
  rw [← hg, hv]

theorem invariant_line {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (x₀ : X) : {v : X → ℝ | ∀ (g : G) x, v (g • x) = v x} = Set.range (fun c : ℝ => fun _ : X => c) := by
  ext v
  constructor
  · intro hv
    exact ⟨v x₀, funext fun x => (invariant_constant (G := G) v hv x₀ x).symm⟩
  · rintro ⟨c, rfl⟩ g x
    rfl

theorem scalar_line_count : (1 : ℕ) * 1 = 1 := rfl

noncomputable def bubbleJ {ι : Type*} [Fintype ι] (n : ℝ) (ω : ι → ℝ) (ε : ℝ) : ℝ :=
  1 / (4 * n ^ 2) * ∑ σ, 1 / (ω σ ^ 2 * (2 * ω σ - ε))

theorem pair_trace {ι : Type*} [Fintype ι] (n u ε : ℝ) (ω : ι → ℝ) (hn : n ≠ 0) :
    -(4 * (3 * u / (2 * n)) ^ 2 * ∑ σ, 1 / (2 * ω σ ^ 2 * (2 * ω σ - ε))) = -18 * bubbleJ n ω ε * u ^ 2 := by
  unfold bubbleJ
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : ω σ = 0
  · simp [h1]
  by_cases h2 : 2 * ω σ - ε = 0
  · simp [h2]
  field_simp; ring

theorem pair_shear {ι : Type*} [Fintype ι] (n u ε : ℝ) (ω : ι → ℝ) (hn : n ≠ 0) :
    -(4 * (u / (4 * n)) ^ 2 * ∑ σ, 1 / (2 * ω σ ^ 2 * (2 * ω σ - ε))) = -(1 / 2) * bubbleJ n ω ε * u ^ 2 := by
  unfold bubbleJ
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h1 : ω σ = 0
  · simp [h1]
  by_cases h2 : 2 * ω σ - ε = 0
  · simp [h2]
  field_simp

theorem five_shear : (5 : ℝ) * (1 / 2) = 5 / 2 := by norm_num

theorem bubble_ratio {ι : Type*} [Fintype ι] (n m : ℝ) (ω : ι → ℝ) (ε : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) :
    bubbleJ n ω ε / bubbleJ n ω 0 = bubbleJ m ω ε / bubbleJ m ω 0 := by
  unfold bubbleJ
  have h : ∀ x : ℝ, x ≠ 0 → 1 / (4 * x ^ 2) ≠ 0 := fun x hx => by positivity
  rw [mul_div_mul_left _ _ (h n hn), mul_div_mul_left _ _ (h m hm)]

theorem orthogonal_contraction {k : Type*} [Fintype k] [DecidableEq k] (O R : Matrix k k ℝ) (v : k → ℝ)
    (hO : Oᵀ * O = 1) : (O *ᵥ v) ⬝ᵥ ((O * R * Oᵀ) *ᵥ (O *ᵥ v)) = v ⬝ᵥ (R *ᵥ v) := by
  rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hO, Matrix.mul_one, dotProduct_mulVec,
    ← vecMul_transpose, vecMul_vecMul, ← Matrix.mul_assoc, hO, Matrix.one_mul, ← dotProduct_mulVec]

end QEG.PaperIII
