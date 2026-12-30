module

public import Mathlib

/-!
# Paper V, Supp. Thm. S5.5 and main Thm. 13.21: closure of the cosmological history

* `feshbach_retained`: Feshbach isospectrality on a finite block: if the eliminated block `D` and the
  Feshbach map `A − B D⁻¹ C` are invertible, the retained block of the full resolvent is the inverse of
  the Feshbach map: the retained resolvent is reconstructed exactly.
* `pencil_coefficients_unique`: the coefficients `(H, Z, Γ, K)` of a pencil
  `H + k²Z − iωΓ − ω²K` are determined by its values (Taylor coefficients at the origin).
* `first_order_form`: with `K` invertible, `KM̈ + ΓṀ + HM = J` is the first-order system
  `(M, Ṁ)′ = 𝔄(M, Ṁ) + (0, K⁻¹J)`, `𝔄 = [[0, 1], [−K⁻¹H, −K⁻¹Γ]]`; the Chernoff composition of the
  bounded generator (Paper I `Chernoff.evolution_from_updates`) gives the unique retarded solution.
* `source_zero_mode`: at `k = 0` the Newtonian source kernel `−q·(k − q)` is `|q|² ≥ 0`.
* `ground_energy`: (Thm. 13.21) in normal modes `⟨H₂⟩ − (ħ/2)Σω_A = Σħω_A⟨n_A⟩ ≥ 0`, zero exactly when
  every occupation vanishes (the Fock vacuum, whose covariance is `(ħ/2)diag(Ω⁻¹, Ω)`, CITED).
-/

@[expose] public section

open Matrix

namespace QEG.PaperVN.HistoryClosureN

/-- **Feshbach isospectrality on a finite block.** -/
theorem feshbach_retained {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ) [Invertible D]
    [Invertible (A - B * ⅟D * C)] [Invertible (fromBlocks A B C D)] :
    (⅟(fromBlocks A B C D)).toBlocks₁₁ = ⅟(A - B * ⅟D * C) := by
  rw [invOf_fromBlocks₂₂_eq]; rfl

/-- **The pencil coefficients are unique.** -/
theorem pencil_coefficients_unique {n : Type*} (H Z G K H' Z' G' K' : Matrix n n ℂ)
    (h : ∀ ω k : ℂ, H + k ^ 2 • Z - (Complex.I * ω) • G - ω ^ 2 • K =
      H' + k ^ 2 • Z' - (Complex.I * ω) • G' - ω ^ 2 • K') :
    H = H' ∧ Z = Z' ∧ G = G' ∧ K = K' := by
  have h0 := h 0 0
  have hk := h 0 1
  have h1 := h 1 0
  have h2 := h (-1) 0
  simp only [zero_pow two_ne_zero, zero_smul, add_zero, mul_zero, sub_zero, one_pow, one_smul,
    mul_one, mul_neg, neg_smul, sub_neg_eq_add, even_two, Even.neg_pow] at h0 hk h1 h2
  subst h0
  have hZ : Z = Z' := by simpa using hk
  have hK : K = K' := by
    have e : (2 : ℂ) • K = (2 : ℂ) • K' := by
      linear_combination (norm := module) -h1 - h2
    exact smul_right_injective _ (by norm_num) e
  subst hZ; subst hK
  refine ⟨rfl, rfl, ?_, rfl⟩
  have e : Complex.I • G = Complex.I • G' := by
    linear_combination (norm := module) (1 / 2 : ℂ) • (h2 - h1)
  exact smul_right_injective _ Complex.I_ne_zero e

/-- **First-order form of the memory pencil.** -/
theorem first_order_form {n : Type*} [Fintype n] [DecidableEq n] (K G H : Matrix n n ℝ) [Invertible K]
    (M dM ddM J : n → ℝ) :
    K *ᵥ ddM + G *ᵥ dM + H *ᵥ M = J ↔ ddM = -(⅟K * H) *ᵥ M + -(⅟K * G) *ᵥ dM + ⅟K *ᵥ J := by
  constructor
  · intro h
    have e : ddM = ⅟K *ᵥ (K *ᵥ ddM) := by rw [mulVec_mulVec, invOf_mul_self, one_mulVec]
    have e2 : K *ᵥ ddM = J - G *ᵥ dM - H *ᵥ M := by rw [← h]; abel
    rw [e, e2, mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, neg_mulVec, neg_mulVec]
    abel
  · intro h
    rw [h, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul_neg, mul_neg,
      ← mul_assoc, ← mul_assoc, mul_invOf_self, one_mul, one_mul, one_mulVec, neg_mulVec, neg_mulVec]
    abel

/-- **The zero mode of the source is nonnegative**: at `k = 0`, `−q·(0 − q) = |q|²`. -/
theorem source_zero_mode (q : Fin 3 → ℝ) : -(q ⬝ᵥ (0 - q)) = ∑ i, q i ^ 2 ∧ 0 ≤ ∑ i, q i ^ 2 := by
  refine ⟨?_, Finset.sum_nonneg fun i _ => sq_nonneg _⟩
  simp [dotProduct, sq]

/-- **Minimum energy of the normal modes** (Thm. 13.21). -/
theorem ground_energy {ι : Type*} [Fintype ι] (ω nA : ι → ℝ) (ħ : ℝ) (hħ : 0 < ħ)
    (hω : ∀ A, 0 < ω A) (hn : ∀ A, 0 ≤ nA A) :
    (∑ A, ħ * ω A * (nA A + 1 / 2)) - ħ / 2 * ∑ A, ω A = ∑ A, ħ * ω A * nA A ∧
      0 ≤ ∑ A, ħ * ω A * nA A ∧
      (∑ A, ħ * ω A * nA A = 0 ↔ ∀ A, nA A = 0) := by
  have hnn : ∀ A ∈ Finset.univ, 0 ≤ ħ * ω A * nA A := fun A _ =>
    mul_nonneg (mul_nonneg hħ.le (hω A).le) (hn A)
  refine ⟨?_, Finset.sum_nonneg hnn, ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun A _ => by ring
  · rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h A
      have := h A (Finset.mem_univ _)
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 (mul_pos hħ (hω A)).ne'
      · exact h1
    · intro h A _; rw [h A]; ring

end QEG.PaperVN.HistoryClosureN
