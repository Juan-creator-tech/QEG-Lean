module

public import QEG.PaperI.SVTBlocks
public import QEG.Commutant

/-!
# Paper I, Supplement, Corollary «Projector provenance», at the unmarked stage

At the unmarked stage the automorphisms of the stage include the orthogonal group of the carrier
comparison, and a projector that is a datum of the stage is equivariant under them
(`projector_provenance`, from naturality). On symmetric two-tensors in dimension `d ≥ 3`,
an equivariant idempotent is one of the four spectral projectors of the constructed trace datum:
`0`, the trace projector, the traceless projector, or the identity
(`unmarked_projector_classification`). Every other projector is selected by no recorded datum.
-/

@[expose] public section

open Matrix

namespace QEG.PaperI.SVT

variable {d : ℕ}

/-- **An orthogonally invariant matrix is scalar.** -/
theorem invariant_matrix_scalar (X : Matrix (Fin d) (Fin d) ℝ)
    (hX : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → Q * X * Qᵀ = X) (i0 : Fin d) :
    X = X i0 i0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let ℓ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (Xᵀ * M).trace
      map_add' := fun a b => by simp [Matrix.mul_add, trace_add]
      map_smul' := fun c a => by simp [Matrix.mul_smul, trace_smul] }
  have hinv : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ M, ℓ (Q * M * Qᵀ) = ℓ M := by
    intro Q hQ M
    have hQ' : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hQ
    have hXQ : Qᵀ * X * Q = X := by
      have := hX Qᵀ (by rw [Matrix.transpose_transpose]; exact hQ')
      rwa [Matrix.transpose_transpose] at this
    show (Xᵀ * (Q * M * Qᵀ)).trace = (Xᵀ * M).trace
    rw [show Xᵀ * (Q * M * Qᵀ) = (Xᵀ * Q * M) * Qᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm, show Qᵀ * (Xᵀ * Q * M) = (Qᵀ * Xᵀ * Q) * M by simp only [Matrix.mul_assoc]]
    congr 2
    have := congrArg Matrix.transpose hXQ
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using this
  have key := invariant_functional ℓ hinv i0
  have hl : ∀ i j, ℓ (Matrix.single i j 1) = X i j := by
    intro i j
    show (Xᵀ * Matrix.single i j 1).trace = X i j
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, transpose_apply, ite_and,
      Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
  have ht : ∀ i j : Fin d, (Matrix.single i j (1 : ℝ)).trace = if i = j then (1 : ℝ) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [Matrix.trace, Matrix.single_apply]
    · simp [Matrix.trace, Matrix.single_apply, h]
  ext i j
  have e := key (Matrix.single i j 1)
  rw [hl, hl, ht] at e
  by_cases hij : i = j
  · subst hij; simp [e]
  · simp [hij, e]


/-- **Corollary «Projector provenance», at the unmarked stage.** A projector on symmetric
two-tensors in dimension `d ≥ 3` that is a datum of the stage (equivariant under the orthogonal
group of the comparison) is one of the four spectral projectors of the trace datum: it acts as
`c` on the traceless part and as `a` on the trace part, with `a, c ∈ {0, 1}`. -/
theorem unmarked_projector_classification (hd : 3 ≤ d)
    (P : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hsym : ∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = M → (P M)ᵀ = P M)
    (heq : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ M, P (Q * M * Qᵀ) = Q * P M * Qᵀ)
    (hidem : ∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = M → P (P M) = P M) :
    ∃ a c : ℝ, (a = 0 ∨ a = 1) ∧ (c = 0 ∨ c = 1) ∧
      ∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = M →
        P M = c • (M - (M.trace / d) • 1) + a • ((M.trace / d) • 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  let i0 : Fin d := ⟨0, by omega⟩
  -- the trace of `P` is a multiple of the trace
  let φ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (P M).trace
      map_add' := fun a b => by simp [trace_add]
      map_smul' := fun c a => by simp [trace_smul] }
  have hφinv : ∀ Q : Matrix (Fin d) (Fin d) ℝ, Q * Qᵀ = 1 → ∀ M, φ (Q * M * Qᵀ) = φ M := by
    intro Q hQ M
    show (P (Q * M * Qᵀ)).trace = (P M).trace
    have hQ' : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hQ
    rw [heq Q hQ, trace_mul_comm, ← Matrix.mul_assoc, hQ', Matrix.one_mul]
  have hφ := invariant_functional φ hφinv i0
  -- `P 1` is scalar
  have hP1 := invariant_matrix_scalar (P 1) (fun Q hQ => by
    rw [← heq Q hQ, Matrix.mul_one, hQ]) i0
  set β := P 1 i0 i0
  -- `P` is a scalar on traceless symmetric tensors
  obtain ⟨c, hc⟩ := QEG.Commutant.commutant (T := P) (by simpa using hd)
    (fun h hs ht => ⟨hsym h hs, by
      have := hφ h; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at this; rw [this, ht, mul_zero]⟩)
    (fun Q hQ h _ _ => by
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff] at hQ
      exact heq Q (by simpa [Matrix.star_eq_conjTranspose] using hQ.1) h)
  have hdecomp : ∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = M →
      P M = c • (M - (M.trace / d) • 1) + β • ((M.trace / d) • 1) := by
    intro M hM
    have hh : (M - (M.trace / d) • 1)ᵀ = M - (M.trace / d) • 1 := by
      rw [transpose_sub, hM, transpose_smul, transpose_one]
    have htr : (M - (M.trace / d) • 1).trace = 0 := by
      rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]; field_simp; ring
    have e : M = (M - (M.trace / d) • 1) + (M.trace / d) • 1 := by abel
    conv_lhs => rw [e]
    rw [map_add, map_smul, hc _ hh htr, hP1, smul_comm]
  -- idempotency
  let h0 : Matrix (Fin d) (Fin d) ℝ := Matrix.single i0 ⟨1, by omega⟩ 1 + Matrix.single ⟨1, by omega⟩ i0 1
  have hi01 : i0 ≠ ⟨1, by omega⟩ := by simp [i0, Fin.ext_iff]
  have hh0s : h0ᵀ = h0 := by simp [h0, transpose_add, add_comm]
  have hh0t : h0.trace = 0 := by
    simp only [h0, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h1 : ¬(i0 = i ∧ (⟨1, by omega⟩ : Fin d) = i) := fun ⟨a, b⟩ => hi01 (a.trans b.symm)
    have h2 : ¬((⟨1, by omega⟩ : Fin d) = i ∧ i0 = i) := fun ⟨a, b⟩ => hi01 (b.trans a.symm)
    simp [h1, h2]
  have hh0 : h0 ≠ 0 := by
    intro hz; have := congrFun (congrFun hz i0) ⟨1, by omega⟩
    simp [h0, Matrix.single_apply, hi01] at this
  have hcc : c * c = c := by
    have e := hidem h0 hh0s
    rw [hc h0 hh0s hh0t, map_smul, hc h0 hh0s hh0t, smul_smul] at e
    have e2 : (c * c - c) • h0 = 0 := by rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.mp e2 with h | h
    · linarith
    · exact absurd h hh0
  have hββ : β * β = β := by
    have e := hidem 1 (by simp)
    rw [hP1, map_smul, hP1, smul_smul] at e
    have := congrFun (congrFun e i0) i0
    simpa using this
  refine ⟨β, c, ?_, ?_, hdecomp⟩
  · have : β * (β - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith
  · have : c * (c - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linarith

end QEG.PaperI.SVT
