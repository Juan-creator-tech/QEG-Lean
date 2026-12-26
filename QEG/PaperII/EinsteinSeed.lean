module

public import QEG.FPGeneral

@[expose] public section

/-!
# Paper II, Section 6: the Einstein second variation is the Fierz–Pauli seed

In momentum space, with `M` the symmetric inverse carrier metric, `k` a covector,
`u = Mk` and `H` a symmetric perturbation, the linearized Ricci tensor is
`R¹ = ½ (k ⊗ Hu + Hu ⊗ k - k² H - tr(MH) k ⊗ k)` and its trace is `R¹ = tr(M R¹)`.

* `einstein_quadratic_eq_fp`: the quadratic Einstein action
  `h^{μν}R¹_{μν} - ½ h R¹` equals the Fierz–Pauli action with coefficients
  `(-½, 1, -1, ½)`, the ray derived in Paper I, for every symmetric metric and in every
  dimension.
* `einstein_quadratic_gauge`: hence it is invariant under the linearized relabellings
  `H ↦ H + k ⊗ ξ + ξ ⊗ k`.
-/

namespace QEG.PaperII

open Matrix QEG.FPGeneral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linearized Ricci tensor in momentum space. -/
noncomputable def ricci1 (M : Matrix ι ι ℝ) (k : ι → ℝ) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (vecMulVec k (H *ᵥ (M *ᵥ k)) + vecMulVec (H *ᵥ (M *ᵥ k)) k
    - k2 M k • H - trace (M * H) • vecMulVec k k)

/-- The quadratic Einstein action `h^{μν}R¹_{μν} - ½ h R¹`. -/
noncomputable def einsteinQuad (M : Matrix ι ι ℝ) (k : ι → ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  trace (M * H * M * ricci1 M k H) - (1 / 2) * trace (M * H) * trace (M * ricci1 M k H)

theorem einstein_quadratic_eq_fp (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (k : ι → ℝ)
    (H : Matrix ι ι ℝ) (hH : Hᵀ = H) :
    einsteinQuad M k H = Lgen (M := M) ![-(1/2), 1, -1, 1/2] k H := by
  set u := M *ᵥ k with hu
  have hMHM : ∀ v, (M * H * M) *ᵥ v = M *ᵥ (H *ᵥ (M *ᵥ v)) := by
    intro v; simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hS : (M * H * M)ᵀ = M * H * M := by
    simp [Matrix.transpose_mul, hM, hH, Matrix.mul_assoc]
  -- the four contractions with `M H M`
  have t1 : trace (M * H * M * vecMulVec k (H *ᵥ u)) = I2 M k H := by
    rw [trace_mul_vmv, hMHM]; rfl
  have t2 : trace (M * H * M * vecMulVec (H *ᵥ u) k) = I2 M k H := by
    rw [trace_mul_vmv, dot_sym _ hS, hMHM]
    simp only [I2, ← hu]
  have t3 : trace (M * H * M * vecMulVec k k) = u ⬝ᵥ (H *ᵥ u) := by
    rw [trace_mul_vmv, hMHM, dot_sym _ hM, ← hu, dotProduct_comm]
  have s1 : trace (M * vecMulVec k (H *ᵥ u)) = u ⬝ᵥ (H *ᵥ u) := by
    rw [trace_mul_vmv, ← hu, dotProduct_comm]
  have s2 : trace (M * vecMulVec (H *ᵥ u) k) = u ⬝ᵥ (H *ᵥ u) := by
    rw [trace_mul_vmv, dot_sym _ hM, ← hu, dotProduct_comm]
  have s3 : trace (M * vecMulVec k k) = k2 M k := by
    rw [trace_mul_vmv]; rfl
  unfold einsteinQuad ricci1 Lgen I1 I3 I4
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, trace_smul, trace_add, trace_sub,
    smul_eq_mul, t1, t2, t3, s1, s2, s3, ← hu]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  rw [show M * H * M * H = M * H * M * H from rfl]
  ring

/-- **The Einstein seed is relabelling invariant.** -/
theorem einstein_quadratic_gauge (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (k ξ : ι → ℝ)
    (H : Matrix ι ι ℝ) (hH : Hᵀ = H) :
    einsteinQuad M k (H + gaugeM k ξ) = einsteinQuad M k H + einsteinQuad M k (gaugeM k ξ) := by
  have hg : (gaugeM k ξ)ᵀ = gaugeM k ξ := by
    simp [gaugeM, Matrix.transpose_add, transpose_vecMulVec, add_comm]
  have hHg : (H + gaugeM k ξ)ᵀ = H + gaugeM k ξ := by rw [Matrix.transpose_add, hH, hg]
  rw [einstein_quadratic_eq_fp M hM k _ hHg, einstein_quadratic_eq_fp M hM k _ hH,
    einstein_quadratic_eq_fp M hM k _ hg]
  have := fp_invariant_general hM (1/2) k ξ H hH
  convert this using 2 <;> norm_num

/-- **Lemma 6.6: the Einstein second variation lies on the Paper I seed ray.** The coefficients
`(−½, 1, −1, ½)` are half of the ray `(−1, 2, −2, 1)` of Paper I's one-pole seed
(`tensor_pole_master`, `fp_coefficient_eq_U0`). -/
theorem einstein_seed_paperI_ray (M : Matrix ι ι ℝ) (hM : Mᵀ = M) (k : ι → ℝ)
    (H : Matrix ι ι ℝ) (hH : Hᵀ = H) :
    einsteinQuad M k H = (1 / 2) * Lgen (M := M) ![-1, 2, -2, 1] k H := by
  rw [einstein_quadratic_eq_fp M hM k H hH]
  simp only [Lgen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

end QEG.PaperII
