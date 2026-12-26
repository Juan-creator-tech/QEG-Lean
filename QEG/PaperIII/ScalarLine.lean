module

public import QEG.PaperIII.SecondDepth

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

open QEG.PaperIII.Cube in
private theorem orth_mem (R : Matrix (Fin 3) (Fin 3) ℝ) (h : R * Rᵀ = 1) :
    R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; exact h

open QEG.PaperIII.Cube in
/-- S6.1 (iii): an unmarked scalar source on the refined carrier, a `G_ref`-invariant field
`v : X → Sym²(ℝ³)` whose values are `O(3)`-invariant, is `c · (1_X ⊗ I₃)`: the invariant scalar
lines of `ℝ^X ⊗ Sym²(ℝ³)` form exactly one dimension. -/
theorem scalar_source_line {G X : Type*} [Group G] [MulAction G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (v : X → Matrix (Fin 3) (Fin 3) ℝ) (hv : ∀ (g : G) x, v (g • x) = v x)
    (hO : ∀ x, ∀ R ∈ Matrix.orthogonalGroup (Fin 3) ℝ, R * v x * Rᵀ = v x) :
    ∃ c : ℝ, ∀ x, v x = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hRx : Rx * Rxᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rx, Matrix.mul_apply, Fin.sum_univ_three]
  have hRz : Rz * Rzᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rz, Matrix.mul_apply, Fin.sum_univ_three]
  have comm : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 → R * v x₀ * Rᵀ = v x₀ →
      v x₀ * R = R * v x₀ := by
    intro R hR h
    have hR' : Rᵀ * R = 1 := mul_eq_one_comm.1 hR
    calc v x₀ * R = R * v x₀ * Rᵀ * R := by rw [h]
      _ = R * v x₀ := by rw [Matrix.mul_assoc, hR', Matrix.mul_one]
  have hM := cube_commutant (v x₀) (comm Rx hRx (hO x₀ Rx (orth_mem Rx hRx)))
    (comm Rz hRz (hO x₀ Rz (orth_mem Rz hRz)))
  refine ⟨v x₀ 0 0, fun x => ?_⟩
  have hx : v x = v x₀ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
    rw [← hg, hv]
  rw [hx]; exact hM

/-- S5.8: the mixed trace--shear vertex `¼u_τS τ_c²|S_c|²` at `τ_c = τ₀/√n` is `(u_τS/(4n)) τ₀²|S_c|²`,
with no binomial factor. -/
theorem mixed_shear_vertex (u τ0 n : ℝ) (hn : 0 < n) : u / 4 * (τ0 / Real.sqrt n) ^ 2 = u / (4 * n) * τ0 ^ 2 := by
  rw [div_pow, Real.sq_sqrt hn.le]; field_simp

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
