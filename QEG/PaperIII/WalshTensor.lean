module

public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Supplementary Theorem S5.4: Walsh diagonalization and quadratic character gap

The quadratic potential of the relational carrier with stiffness `𝖠` on the carrier coordinates is the incidence
operator of the cell of the world tensored with `𝖠` (`tensorOp`). On a Walsh character `σ` times a carrier vector
`v` it acts as `2κ|σ| · 𝖠 v` (`walsh_tensor`, from `atlas_spectrum`, hence from the postulate); on the nonzero
characters the form `|σ| 𝖠` dominates `λ_min(𝖠)` (`tensor_gap`); in the normalized chart `𝖠 = I` the frequencies are
`√|σ|` and the gap is one (`freq_eq`, `freq_pos`).
-/

@[expose] public section

open Matrix Finset QEG.PaperI QEG.Gravity.Alpha QEG.Unification.Chain

namespace QEG.PaperIII

/-- the incidence operator of the cell tensored with a carrier stiffness `𝖠`: the edge term of the relational carrier
Hamiltonian (S5.4); the edge weight `κ₀𝖠` here plays the role of the text's `𝖠` with its normalization, so the
eigenvalue `2κ|σ|` on `𝖠v` is the text's `½|σ|` in its units. The global bound `K_f ⪰ λ_min I₇₀` combines the
character bounds by Walsh orthogonality (`walsh_parseval`). -/
noncomputable def tensorOp {𝒲 : World} (I : Incidence 𝒲) {m : Type*} [Fintype m] (A : Matrix m m ℝ)
    (X : (Fin 3 → Bool) → m → ℝ) (c : Fin 3 → Bool) : m → ℝ :=
  ∑ i, I.κ i • (A *ᵥ (X c - X (flipAt c i)))

/-- **Walsh diagonalization** (S5.4): `(op ⊗ 𝖠)(w_σ ⊗ v) = 2κ|σ| w_σ ⊗ 𝖠v`. -/
theorem walsh_tensor {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲) {m : Type*} [Fintype m]
    (A : Matrix m m ℝ) (σ : Fin 3 → Bool) (v : m → ℝ) (c : Fin 3 → Bool) :
    tensorOp I A (fun c => walsh σ c • v) c = (2 * I.κ 0 * (QEG.Gravity.Alpha.wt σ : ℝ) * walsh σ c) • (A *ᵥ v) := by
  have h := atlas_spectrum h𝒲 I σ c
  unfold Incidence.op at h
  rw [← h]
  simp only [tensorOp, ← sub_smul, mulVec_smul, smul_smul, Finset.sum_smul]

/-- **The character gap** (S5.4): if `𝖠 ⪰ λ I` with `λ ≥ 0`, then on every nonzero character `|σ| 𝖠 ⪰ λ I`. -/
theorem tensor_gap {m : Type*} [Fintype m] (A : Matrix m m ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hA : ∀ x : m → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) (σ : Fin 3 → Bool) (hσ : QEG.Gravity.Alpha.wt σ ≠ 0)
    (x : m → ℝ) : lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (((QEG.Gravity.Alpha.wt σ : ℕ) : ℝ) • A) *ᵥ x := by
  have h1 : (1 : ℝ) ≤ (QEG.Gravity.Alpha.wt σ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hσ
  have hx : 0 ≤ x ⬝ᵥ x := by simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have := hA x
  have h2 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := le_trans (mul_nonneg hlam hx) this
  nlinarith

end QEG.PaperIII
