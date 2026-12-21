module

public import QEG.PaperI.SupplementConstructions

/-!
# Supplement S16: the modal source map is block diagonal

`Sym²(T*M) ≅ (ℝ(u*)² ⊕ ℝγ) ⊕ u*⊙Σ* ⊕ Sym²₀(Σ*)` under `O(d)` acting by `1 ⊕ Q`. An invariant
bilinear pairing has no cross term between the vector component and the others (the reflection
`−1 ∈ O(d)` acts by `−1` on the vector component only), and none between the scalar and the shear
components: an `O(d)`-invariant functional on matrices is a multiple of the trace
(`invariant_functional`, from the axis reflections and transpositions), so it vanishes on traceless
matrices.
-/

@[expose] public section
open Matrix

namespace QEG.PaperI.SVT

variable {d : ℕ}

/-- The diagonal sign reflection flipping the `i`-th axis. -/
def refl (i : Fin d) : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun j => if j = i then -1 else 1

/-- The transposition of two axes. -/
def swapM (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ := (Equiv.swap i j).permMatrix ℝ

theorem refl_orth (i : Fin d) : refl i * (refl i)ᵀ = 1 := by
  rw [refl, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext j; split_ifs <;> norm_num

theorem swap_orth (i j : Fin d) : swapM i j * (swapM i j)ᵀ = 1 := by
  rw [swapM, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
  simp

theorem refl_conj_single {i j : Fin d} (hij : i ≠ j) :
    refl i * Matrix.single i j (1 : ℝ) * (refl i)ᵀ = -Matrix.single i j 1 := by
  ext a b
  simp only [refl, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.single_apply, Matrix.neg_apply]
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb; simp [Ne.symm hij]
  all_goals simp [ha, hb]

theorem swap_conj_single (i j : Fin d) :
    swapM i j * Matrix.single i i (1 : ℝ) * (swapM i j)ᵀ = Matrix.single j j 1 := by
  rw [swapM, Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.single_apply, id]
  have e : (Equiv.symm (Equiv.swap i j)⁻¹) = Equiv.swap i j := by
    rw [Equiv.Perm.inv_def, Equiv.symm_symm]
  rw [e]
  have key : ∀ x, (i = Equiv.swap i j x ↔ j = x) := fun x => by
    constructor
    · intro h; have := congrArg (Equiv.swap i j) h; simp at this; exact this
    · intro h; subst h; simp
  simp only [key]

/-- **An `O(d)`-invariant linear functional on matrices is a multiple of the trace.** -/
theorem invariant_functional (ℓ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ M, ℓ (Q * M * Qᵀ) = ℓ M) (i0 : Fin d) :
    ∀ M, ℓ M = ℓ (Matrix.single i0 i0 1) * M.trace := by
  intro M
  have hoff : ∀ i j, i ≠ j → ℓ (Matrix.single i j 1) = 0 := by
    intro i j hij
    have := hinv (refl i) (refl_orth i) (Matrix.single i j 1)
    rw [refl_conj_single hij, map_neg] at this
    linarith
  have hdiag : ∀ j, ℓ (Matrix.single j j 1) = ℓ (Matrix.single i0 i0 1) := by
    intro j
    have := hinv (swapM i0 j) (swap_orth i0 j) (Matrix.single i0 i0 1)
    rwa [swap_conj_single] at this
  have hsc : ∀ i j (c : ℝ), ℓ (Matrix.single i j c) = c * ℓ (Matrix.single i j 1) := by
    intro i j c
    have : Matrix.single i j c = c • Matrix.single i j (1 : ℝ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  rw [map_sum]
  simp_rw [map_sum]
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [hsc, hoff i j (Ne.symm hj), mul_zero]) (by simp)]
  rw [hsc, hdiag, Matrix.diag_apply, mul_comm]

/-- **No invariant pairing between the scalar and the shear components** (`d ≥ 1`): an
`O(d)`-invariant linear functional vanishes on traceless matrices. -/
theorem invariant_functional_traceless (ℓ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ M, ℓ (Q * M * Qᵀ) = ℓ M)
    (M : Matrix (Fin d) (Fin d) ℝ) (htr : M.trace = 0) : ℓ M = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : M = 0 := by ext i; exact Fin.elim0 i
    rw [this, map_zero]
  · rw [invariant_functional ℓ hinv ⟨0, hd⟩ M, htr, mul_zero]

/-- The rotation `1 ⊕ Q` of the spatial plane. -/
def lift (Q : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 1 0 0 Q

/-- The scalar component `(G₀₀, tr γ)`: `a dt² + b γ`. -/
def embS (a b : ℝ) : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks (a • 1) 0 0 (b • 1)

/-- The vector component `G₀ᵢ`. -/
def embV (v : Fin d → ℝ) : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 (Matrix.of fun _ j => v j) (Matrix.of fun i _ => v i) 0

/-- The shear component `G_ij^TF`. -/
def embT (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 0 0 M

theorem lift_conj_S {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q * Qᵀ = 1) (a b : ℝ) :
    lift Q * embS a b * (lift Q)ᵀ = embS a b := by
  simp only [lift, embS, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_smul, hQ]

theorem lift_conj_T (Q M : Matrix (Fin d) (Fin d) ℝ) :
    lift Q * embT M * (lift Q)ᵀ = embT (Q * M * Qᵀ) := by
  simp [lift, embT, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]

theorem lift_neg_conj_V (v : Fin d → ℝ) :
    lift (-1) * embV v * (lift (-1))ᵀ = -embV v := by
  simp only [lift, embV, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg]
  congr 1 <;> ext <;> simp [Matrix.mul_apply]

theorem neg_one_orth : (-1 : Matrix (Fin d) (Fin d) ℝ) * (-1)ᵀ = 1 := by simp

/-- **Prop. «Modal source map»: the canonical source pairing is block diagonal.** An `O(d)`-invariant
bilinear pairing on `Sym²(T*M)` has no cross term between the vector component and the scalar or
shear components (the reflection `−1`), nor between the scalar and the shear components (an
invariant functional on traceless matrices vanishes). -/
theorem source_pairing_block_diagonal
    (P : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ →ₗ[ℝ] Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ →ₗ[ℝ] ℝ)
    (hinv : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ X Y,
      P (lift Q * X * (lift Q)ᵀ) (lift Q * Y * (lift Q)ᵀ) = P X Y) :
    (∀ v a b, P (embV v) (embS a b) = 0) ∧ (∀ v M, P (embV v) (embT M) = 0) ∧
    (∀ a b M, M.trace = 0 → P (embS a b) (embT M) = 0) := by
  refine ⟨fun v a b => ?_, fun v M => ?_, fun a b M htr => ?_⟩
  · have := hinv (-1) neg_one_orth (embV v) (embS a b)
    rw [lift_neg_conj_V, lift_conj_S neg_one_orth, map_neg, LinearMap.neg_apply] at this
    linarith
  · have := hinv (-1) neg_one_orth (embV v) (embT M)
    rw [lift_neg_conj_V, lift_conj_T, map_neg, LinearMap.neg_apply] at this
    simp only [neg_mul, mul_neg, neg_neg, Matrix.transpose_neg, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one] at this
    linarith
  · let E : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ :=
      { toFun := embT, map_add' := fun M N => by simp [embT, Matrix.fromBlocks_add],
        map_smul' := fun c M => by simp [embT, Matrix.fromBlocks_smul] }
    let ℓ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ := (P (embS a b)) ∘ₗ E
    have hℓ : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ M, ℓ (Q * M * Qᵀ) = ℓ M := by
      intro Q hQ M
      have := hinv Q hQ (embS a b) (embT M)
      rw [lift_conj_S hQ, lift_conj_T] at this
      exact this
    exact invariant_functional_traceless ℓ hℓ M htr

end QEG.PaperI.SVT
