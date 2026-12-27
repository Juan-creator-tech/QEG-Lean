module

public import Mathlib
public import QEG.PaperII.ScalarBridge

/-!
# Paper IV, Thm. `thm:massmatrix`: principal part, stability and reduced blocks

Neutral complements to `GeneralizedMasses`:

* `pair_split`: a principal tensor with the pair symmetry `A^{μν}_{ab} = A^{νμ}_{ba}` is the sum of
  a part symmetric in both pairs and a part antisymmetric in both;
* `antisym_null`: the doubly antisymmetric part pairs to zero with symmetric second derivatives, so
  `A^{μν}_{ab}∂_μσ^a∂_νσ^b = ∂_μ(A^{μν}_{ab}σ^a∂_νσ^b)` is a divergence (null Lagrangian);
* `principal_isotropic`: the doubly symmetric part with the carrier null cone for every internal
  vector is `K_{ab}g^{μν}` (long II Lemma 11.3 = AFLB row 2290, `common_null_cone`, and polarization);
* `mode_growth`: a negative squared mass gives an exponentially growing homogeneous mode, and for a
  nonnegative one every solution grows at most linearly (conserved energy);
* `affine_pencil_coeffs`: the affine pencil `H − sK` has value `H` and slope `−K` at `s = 0`.
-/

@[expose] public section

namespace QEG.PaperIV.ReducedBlocks

open Matrix QEG.PaperII.ScalarBridge

/-! ### Principal part -/

/-- **Pair symmetry splits the principal tensor** into a part symmetric in `(μν)` and in `(ab)` and a
part antisymmetric in both. -/
theorem pair_split {d n : Type*} (A : d → d → n → n → ℝ)
    (hA : ∀ μ ν a b, A μ ν a b = A ν μ b a) :
    let S := fun μ ν a b => (A μ ν a b + A ν μ a b) / 2
    let N := fun μ ν a b => (A μ ν a b - A ν μ a b) / 2
    (∀ μ ν a b, A μ ν a b = S μ ν a b + N μ ν a b) ∧
    (∀ μ ν a b, S μ ν a b = S ν μ a b ∧ S μ ν a b = S μ ν b a) ∧
    (∀ μ ν a b, N μ ν a b = -N ν μ a b ∧ N μ ν a b = -N μ ν b a) := by
  intro S N
  refine ⟨fun μ ν a b => by simp only [S, N]; ring, fun μ ν a b => ⟨by simp only [S]; ring, ?_⟩,
    fun μ ν a b => ⟨by simp only [N]; ring, ?_⟩⟩
  · simp only [S]; rw [hA μ ν a b, hA ν μ a b]; ring
  · simp only [N]; rw [hA μ ν a b, hA ν μ a b]; ring

/-- **The doubly antisymmetric part is a null Lagrangian**: with constant coefficients
`∂_μ(N^{μν}_{ab}σ^a∂_νσ^b) = N^{μν}_{ab}∂_μσ^a∂_νσ^b + N^{μν}_{ab}σ^a∂_μ∂_νσ^b`, and the last sum
vanishes because `N` is antisymmetric in `(μν)` and second derivatives are symmetric. -/
theorem antisym_null {d n : Type*} [Fintype d] [Fintype n] (N : d → d → n → n → ℝ)
    (hN : ∀ μ ν a b, N μ ν a b = -N ν μ a b) (σ : n → ℝ) (D : d → d → n → ℝ)
    (hD : ∀ μ ν b, D μ ν b = D ν μ b) :
    ∑ μ, ∑ ν, ∑ a, ∑ b, N μ ν a b * σ a * D μ ν b = 0 := by
  have h : ∑ μ, ∑ ν, ∑ a, ∑ b, N μ ν a b * σ a * D μ ν b =
      -∑ μ, ∑ ν, ∑ a, ∑ b, N μ ν a b * σ a * D μ ν b := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hN ν μ a b, hD ν μ b]; ring
  linarith

/-- **The isotropic principal form** (Thm. `thm:massmatrix`, principal part): let `S^{μν}_{ab}` be
symmetric in `(μν)` and `(ab)` in spacetime dimension `m + 1 ≥ 3`, and for every internal vector
`ξ` let the principal form `S^{μν}_{ab}ξ^aξ^b` vanish on the carrier null cone. Then
`S^{μν}_{ab} = S^{00}_{ab}·η^{μν}` with `η = diag(1, −1, …, −1)`: the principal part is `K_{ab}g^{μν}`,
`K_{ab} = S^{00}_{ab}` (common null cone, long II Lemma 11.3 = AFLB 2290, then polarization in
the internal indices). -/
theorem principal_isotropic {m : ℕ} (hm : 2 ≤ m) {n : Type*} [Fintype n] [DecidableEq n]
    (S : Fin (m + 1) → Fin (m + 1) → n → n → ℝ)
    (hsμ : ∀ μ ν a b, S μ ν a b = S ν μ a b) (hsa : ∀ μ ν a b, S μ ν a b = S μ ν b a)
    (hnull : ∀ ξ : n → ℝ, ∀ k, gform k = 0 →
      qform (Matrix.of fun μ ν => ∑ a, ∑ b, S μ ν a b * ξ a * ξ b) k = 0) :
    ∀ μ ν a b, S μ ν a b = S 0 0 a b * (if μ = ν then (if μ = 0 then 1 else -1) else 0) := by
  set η : Fin (m + 1) → Fin (m + 1) → ℝ := fun μ ν => if μ = ν then (if μ = 0 then 1 else -1) else 0
  have hB : ∀ ξ : n → ℝ, ∀ μ ν, ∑ a, ∑ b, S μ ν a b * ξ a * ξ b =
      (∑ a, ∑ b, S 0 0 a b * ξ a * ξ b) * η μ ν := fun ξ μ ν => by
    have := common_null_cone hm (Matrix.of fun μ ν => ∑ a, ∑ b, S μ ν a b * ξ a * ξ b)
      (fun i j => by simp only [Matrix.of_apply]; exact Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by rw [hsμ]) (hnull ξ) μ ν
    simp only [Matrix.of_apply] at this
    rw [this]
  intro μ ν a b
  -- the symmetric bilinear form `T(a,b) = S^{μν}_{ab} − S^{00}_{ab}η^{μν}` has zero quadratic form
  set T : n → n → ℝ := fun a b => S μ ν a b - S 0 0 a b * η μ ν
  have hT : ∀ ξ : n → ℝ, ∑ a, ∑ b, T a b * ξ a * ξ b = 0 := fun ξ => by
    simp only [T, sub_mul, Finset.sum_sub_distrib]
    rw [hB ξ μ ν, Finset.sum_mul]
    rw [sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hTs : ∀ a b, T a b = T b a := fun a b => by simp only [T]; rw [hsa μ ν a b, hsa 0 0 a b]
  have q1 : ∀ a, T a a = 0 := fun a => by
    have := hT (Pi.single a 1)
    simpa [Pi.single_apply, Finset.sum_ite_eq', mul_ite, ite_mul] using this
  have q2 := hT (Pi.single a 1 + Pi.single b 1)
  by_cases hab : a = b
  · subst hab; have := q1 a; simp only [T] at this; linarith
  · simp only [Pi.add_apply, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib,
      mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq', Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at q2
    rw [q1 a, q1 b, hTs b a] at q2
    have : T a b = 0 := by linarith
    simp only [T] at this; linarith

/-! ### Stability of the homogeneous modes -/

/-- **Growth of a homogeneous mode** (Thm. `thm:massmatrix`, stability): for `φ'' = −λφ`, a
negative `λ` has the exponentially growing solution `e^{√(−λ)t}`; for `λ ≥ 0` every solution obeys
`|φ(t) − φ(0)| ≤ √(φ'(0)² + λφ(0)²)·|t|` (the energy `φ'² + λφ²` is conserved), so no mode grows
exponentially. -/
theorem mode_growth (lam : ℝ) :
    (lam < 0 → ∀ t, HasDerivAt (fun s => Real.sqrt (-lam) * Real.exp (Real.sqrt (-lam) * s))
        (-lam * Real.exp (Real.sqrt (-lam) * t)) t) ∧
    (0 ≤ lam → ∀ φ φ' : ℝ → ℝ, (∀ t, HasDerivAt φ (φ' t) t) →
      (∀ t, HasDerivAt φ' (-lam * φ t) t) →
      ∀ t, |φ t - φ 0| ≤ Real.sqrt (φ' 0 ^ 2 + lam * φ 0 ^ 2) * |t|) := by
  constructor
  · intro hl t
    have hs : Real.sqrt (-lam) ^ 2 = -lam := Real.sq_sqrt (by linarith)
    have := ((hasDerivAt_id' t).const_mul (Real.sqrt (-lam))).exp.const_mul (Real.sqrt (-lam))
    convert this using 1
    linear_combination (-Real.exp (Real.sqrt (-lam) * t)) * hs
  · intro hl φ φ' hφ hφ' t
    set E0 := φ' 0 ^ 2 + lam * φ 0 ^ 2
    have hE : ∀ s, φ' s ^ 2 + lam * φ s ^ 2 = E0 := by
      have hd : ∀ s, HasDerivAt (fun s => φ' s ^ 2 + lam * φ s ^ 2) 0 s := fun s => by
        have := ((hφ' s).pow 2).add (((hφ s).pow 2).const_mul lam)
        convert this using 1; push_cast; ring
      intro s
      have := is_const_of_deriv_eq_zero (f := fun s => φ' s ^ 2 + lam * φ s ^ 2)
        (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
      simpa [E0] using this
    have hb : ∀ s, |φ' s| ≤ Real.sqrt E0 := fun s => by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have := hE s; have : 0 ≤ lam * φ s ^ 2 := by positivity
      linarith
    rcases le_total 0 t with ht | ht
    · have key := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := φ') (C := Real.sqrt E0)
        (fun x _ => (hφ x).hasDerivWithinAt) (fun x _ => by simpa using hb x)
        (Set.left_mem_Icc.2 ht) (Set.right_mem_Icc.2 ht)
      simpa [Real.norm_eq_abs, abs_of_nonneg ht] using key
    · have key := (convex_Icc t 0).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := φ) (f' := φ') (C := Real.sqrt E0)
        (fun x _ => (hφ x).hasDerivWithinAt) (fun x _ => by simpa using hb x)
        (Set.right_mem_Icc.2 ht) (Set.left_mem_Icc.2 ht)
      simpa [Real.norm_eq_abs, abs_of_nonpos ht] using key

/-! ### Reduced blocks -/

/-- **The affine pencil** (Thm. `thm:massmatrix`, reduced blocks): `F(s) = H − sK` has `F(0) = H` and
`F'(0) = −K`, so `H = F(0) = H_red` and the temporal coefficient is `−F'(0) = K = TᵀMT`
(`EnergyReduction.pencil_slope`, `kinetic_pullback_pos`). -/
theorem affine_pencil_coeffs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (H K : V) :
    (fun s : ℝ => H - s • K) 0 = H ∧ HasDerivAt (fun s : ℝ => H - s • K) (-K) 0 := by
  refine ⟨by simp, ?_⟩
  have := ((hasDerivAt_id (0:ℝ)).smul_const K).const_sub H
  simpa using this

end QEG.PaperIV.ReducedBlocks
