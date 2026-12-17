module

public import QEG.PaperIII.CubeCochain

/-!
# Paper III, §8: directional dual response, Schur polarity and universality

* `directional_dual_response`, `isotropic_compliance` (Thm. 8.3): for a unit generator `u` of
  an incidence line, `J A_ret D = α P` with `P = uuᵀ`, its inverse on the line is `α⁻¹ P`, and
  isotropy over three orthonormal directions gives `C_sp = α⁻¹ I₃`.
* `diagonal_resolvent_trace`, `direct_electric_factor`, `direct_magnetic_factor`
  (Lemma 8.13, Cor. 8.20, Thm. 8.21): the passive resolvent
  `τ[A(I+αA)⁻¹] = (1/N) Σ λᵢ/(1+αλᵢ)` on the spectra `{2,2,2,3,3}` and `{2}` gives `F_E` and
  `F_B`.
* `torsional_modulus_factor` (Lemma 8.13, Lemma 8.16, Thm. 8.21): with `A = 3I` on `Ran V_μ` and
  `V_μ*V_μ = 4`, `[1 - α V*(I+αA)⁻¹V]⁻¹ = F_μ`.
* `directed_labels`, `transverse_cayley_product` (Lemma 8.14): the labels
  `e_dir = (x̂+ŷ)/√2`, `e_ret = (x̂-ŷ)/√2` are orthonormal and exchanged by the boundary
  reversal; `C_{P₁}C_{P₂} = I - (2z/(1+z)) P`.
* `resolvent_trace_orthogonal` (Thm. 8.23): an orthonormal change of basis leaves
  `tr[A(I+αA)⁻¹]` unchanged.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

/-! ## Directional dual response -/

theorem directional_dual_response {n : Type*} [Fintype n] (α : ℝ) (hα : α ≠ 0) (u : n → ℝ)
    (hu : u ⬝ᵥ u = 1) :
    let P := vecMulVec u u
    replicateCol Unit u * (α • (1 : Matrix Unit Unit ℝ)) * replicateRow Unit u = α • P ∧
    P * P = P ∧ (α⁻¹ • P) * (α • P) = P := by
  intro P
  have hPP : P * P = P := by simp only [P, vecMulVec_mul_vecMulVec, hu, one_smul]
  refine ⟨?_, hPP, ?_⟩
  · ext i j
    simp [P, vecMulVec, Matrix.mul_apply, replicateCol, replicateRow]
    ring
  · rw [smul_mul_smul_comm, hPP, inv_mul_cancel₀ hα, one_smul]

theorem isotropic_compliance (α : ℝ) :
    ∑ i : Fin 3, α⁻¹ • vecMulVec (Pi.single i (1 : ℝ)) (Pi.single i 1) =
      α⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.sum_apply, vecMulVec_apply, Pi.single_apply]

/-! ## Passive resolvents -/

theorem diagonal_resolvent_trace {n : Type*} [Fintype n] [DecidableEq n] (ev : n → ℝ) (α : ℝ)
    (h : ∀ i, 1 + α * ev i ≠ 0) :
    (diagonal ev * (1 + α • diagonal ev)⁻¹).trace = ∑ i, ev i / (1 + α * ev i) := by
  have hd : (1 : Matrix n n ℝ) + α • diagonal ev = diagonal (fun i => 1 + α * ev i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hinv : (diagonal fun i => 1 + α * ev i)⁻¹ = diagonal fun i => (1 + α * ev i)⁻¹ := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; exact inv_mul_cancel₀ (h i)
  rw [hd, hinv, diagonal_mul_diagonal, trace_diagonal]
  simp only [div_eq_mul_inv]

theorem direct_electric_factor (α : ℝ) (hα : 0 ≤ α) :
    1 + α * ((1 / 5) * (diagonal ![(2 : ℝ), 2, 2, 3, 3] *
      (1 + α • diagonal ![(2 : ℝ), 2, 2, 3, 3])⁻¹).trace) = FE α := by
  have hv : ∀ i, 0 ≤ ![(2 : ℝ), 2, 2, 3, 3] i := by intro i; fin_cases i <;> norm_num
  rw [diagonal_resolvent_trace _ _ (fun i => by have := hv i; positivity), Fin.sum_univ_five]
  change 1 + α * (1 / 5 * (2 / (1 + α * 2) + 2 / (1 + α * 2) + 2 / (1 + α * 2) +
    3 / (1 + α * 3) + 3 / (1 + α * 3))) = FE α
  unfold FE
  have h1 : (1 + 2 * α) ≠ 0 := by positivity
  have h2 : (1 + 3 * α) ≠ 0 := by positivity
  have h3 : (1 + 5 * α + 6 * α ^ 2) ≠ 0 := by positivity
  field_simp
  ring

theorem direct_magnetic_factor (α : ℝ) (hα : 0 ≤ α) :
    1 + α * ((1 / 3) * (diagonal ![(2 : ℝ), 2, 2] *
      (1 + α • diagonal ![(2 : ℝ), 2, 2])⁻¹).trace) = FB α := by
  have hv : ∀ i, 0 ≤ ![(2 : ℝ), 2, 2] i := by intro i; fin_cases i <;> norm_num
  rw [diagonal_resolvent_trace _ _ (fun i => by have := hv i; positivity), Fin.sum_univ_three]
  change 1 + α * (1 / 3 * (2 / (1 + α * 2) + 2 / (1 + α * 2) + 2 / (1 + α * 2))) = FB α
  unfold FB
  have h1 : (1 + 2 * α) ≠ 0 := by positivity
  field_simp
  ring

theorem torsional_modulus_factor {n : Type*} [Fintype n] [DecidableEq n] (α : ℝ) (hα : 0 ≤ α)
    (hα1 : α < 1) (V : n → ℝ) (hV : V ⬝ᵥ V = 4) :
    (1 - α * (V ⬝ᵥ ((1 + α • (3 : ℝ) • (1 : Matrix n n ℝ))⁻¹ *ᵥ V)))⁻¹ = Fmu α := by
  have h1 : (1 + 3 * α) ≠ 0 := by positivity
  have hM : (1 : Matrix n n ℝ) + α • (3 : ℝ) • 1 = (1 + 3 * α) • 1 := by
    rw [smul_smul, add_smul, one_smul]; ring_nf
  have hinv : ((1 + 3 * α) • (1 : Matrix n n ℝ))⁻¹ = (1 + 3 * α)⁻¹ • 1 := by
    apply inv_eq_left_inv
    rw [smul_mul_smul_comm, inv_mul_cancel₀ h1, one_mul, one_smul]
  rw [hM, hinv, smul_mulVec, one_mulVec, dotProduct_smul, hV, smul_eq_mul]
  rw [← (core_closure α hα hα1).1]
  congr 1
  field_simp

/-! ## Directed labels and the transverse Cayley product -/

theorem directed_labels {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : inner ℝ x y = 0) (I : E →ₗ[ℝ] E) (hIx : I x = x)
    (hIy : I y = -y) :
    let edir := (Real.sqrt 2)⁻¹ • (x + y)
    let eret := (Real.sqrt 2)⁻¹ • (x - y)
    ‖edir‖ = 1 ∧ ‖eret‖ = 1 ∧ inner ℝ edir eret = 0 ∧ I edir = eret := by
  intro edir eret
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hplus : ‖x + y‖ ^ 2 = 2 := by
    rw [@norm_add_sq_real, hxy, hx, hy]; norm_num
  have hminus : ‖x - y‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, hxy, hx, hy]; norm_num
  have hn : ∀ v : E, ‖v‖ ^ 2 = 2 → ‖(Real.sqrt 2)⁻¹ • v‖ = 1 := by
    intro v hv
    have hv' : ‖v‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg v), hv]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hv', inv_mul_cancel₀ hs.ne']
  refine ⟨hn _ hplus, hn _ hminus, ?_, ?_⟩
  · simp only [edir, eret, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      real_inner_self_eq_norm_sq, hx, hy, hxy, real_inner_comm x y]
    simp
  · simp only [edir, eret, map_smul, map_add, hIx, hIy, sub_eq_add_neg]

theorem transverse_cayley_product {A : Type*} [Ring A] [Algebra ℝ A] (P₁ P₂ : A)
    (h : P₁ * P₂ = 0) (c : ℝ) :
    (1 - c • P₁) * (1 - c • P₂) = 1 - c • (P₁ + P₂) := by
  have : (1 - c • P₁) * (1 - c • P₂) = 1 - c • P₁ - c • P₂ + (c * c) • (P₁ * P₂) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, smul_mul_smul_comm]; abel
  rw [this, h, smul_zero, add_zero, smul_add]; abel

/-! ## Unitary universality -/

theorem resolvent_trace_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℝ) (hU : Uᵀ * U = 1) (hU' : U * Uᵀ = 1) (α : ℝ) :
    ((U * A * Uᵀ) * (1 + α • (U * A * Uᵀ))⁻¹).trace = (A * (1 + α • A)⁻¹).trace := by
  have hconj : 1 + α • (U * A * Uᵀ) = U * (1 + α • A) * Uᵀ := by
    rw [mul_add, add_mul, mul_one, hU', mul_smul_comm, smul_mul_assoc]
  have hUinv : U⁻¹ = Uᵀ := inv_eq_left_inv hU
  have hUtinv : (Uᵀ)⁻¹ = U := inv_eq_left_inv hU'
  rw [hconj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hUtinv, hUinv]
  have : U * A * Uᵀ * (U * ((1 + α • A)⁻¹ * Uᵀ)) = U * (A * (1 + α • A)⁻¹) * Uᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, Matrix.one_mul]
  rw [this, trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end QEG.PaperIII
