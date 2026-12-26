module

public import Mathlib

/-!
# Paper III, Lemma 7.10: one primitive relation per direction

* `endpoint_characters` (i): the endpoint exchange `T` of a relation fixes the even endpoint vector
  and reverses the odd one, so the endpoint fibre carries the trivial and the sign character of
  `⟨T⟩ ≅ ℤ₂`; these are distinct and one-dimensional, so the smallest real representation carrying
  both is their sum, of dimension two.
* `relation_blocking` (ii): for any finite network joining two endpoints through interior cells,
  with nonnegative incidence form `L` whose interior block is positive definite and which gives
  zero energy to constants, the exact boundary response (Schur complement) is `κ (I − T)` with
  `κ ≥ 0`. Series and parallel cases: `series_elimination`, `chain_elimination`,
  `parallel_relations` (`PaperIII/TraceShear`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

/-- the endpoint exchange -/
def endpointT : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- **Lemma 7.10(i)**: `T` fixes the even endpoint vector and reverses the odd one; the two
characters are distinct. -/
theorem endpoint_characters :
    endpointT *ᵥ ![1, 1] = ![1, 1] ∧ endpointT *ᵥ ![1, -1] = -![1, -1] ∧ endpointT * endpointT = 1 ∧
      (1 : ℝ) ≠ -1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · ext i; fin_cases i <;> simp [endpointT, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [endpointT, mulVec, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [endpointT, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Lemma 7.10(ii), exact blocking**: a network of relations joining two endpoints, with
nonnegative incidence form, positive definite interior block and zero energy on constants, has
boundary response `κ (I − T)` with `κ ≥ 0`, independently of the network. -/
theorem relation_blocking {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) ι ℝ) (D : Matrix ι ι ℝ) (hD : D.PosDef) (hL : (fromBlocks A B Bᴴ D).PosSemidef)
    (hc : fromBlocks A B Bᴴ D *ᵥ (fun _ => 1) = 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ A - B * D⁻¹ * Bᴴ = κ • (1 - endpointT) := by
  haveI : Invertible D := hD.isUnit.invertible
  have hK : (A - B * D⁻¹ * Bᴴ).PosSemidef := (PosDef.fromBlocks₂₂ A B hD).1 hL
  have h1 : A *ᵥ (fun _ => 1) + B *ᵥ (fun _ => 1) = 0 := by
    have := congrArg (fun v => v ∘ Sum.inl) hc
    rw [fromBlocks_mulVec] at this
    exact this
  have h2 : Bᴴ *ᵥ (fun _ => 1) + D *ᵥ (fun _ => 1) = 0 := by
    have := congrArg (fun v => v ∘ Sum.inr) hc
    rw [fromBlocks_mulVec] at this
    exact this
  have h3 : D⁻¹ *ᵥ (Bᴴ *ᵥ (fun _ => 1)) = -(fun _ => 1) := by
    have e : Bᴴ *ᵥ (fun _ => (1 : ℝ)) = -(D *ᵥ fun _ => 1) := eq_neg_of_add_eq_zero_left h2
    rw [e, mulVec_neg, mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  set K := A - B * D⁻¹ * Bᴴ with hKdef
  have hK1 : K *ᵥ (fun _ => 1) = 0 := by
    rw [hKdef, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h3, mulVec_neg, sub_neg_eq_add, h1]
  have hs : Kᵀ = K := hK.1.isSymm
  have r0 : K 0 0 + K 0 1 = 0 := by
    have := congrFun hK1 0; simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have r1 : K 1 0 + K 1 1 = 0 := by
    have := congrFun hK1 1; simpa [mulVec, dotProduct, Fin.sum_univ_two] using this
  have s01 : K 0 1 = K 1 0 := by have := congrFun (congrFun hs 1) 0; simpa using this
  refine ⟨K 0 0, hK.diag_nonneg, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [endpointT] <;> linarith

end QEG.PaperIII
