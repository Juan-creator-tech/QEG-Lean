module

public import QEG.PaperIII.LabelsChain
public import QEG.PaperI.Reciprocity

/-!
# Paper III, Lemma 8.16: the torsional coupling vector

`V_μ = w₁₁₁ ⊗ (a e_dir ⊗ P + a' e_ret ⊗ P²)` has two legs, the direct source contraction and the returned adjoint
contraction (labels: `labels_chain`, Lemma 8.14).
* `source_weight`: the source leg enters through the canonical cotangent pairing with no separate coupling metric
  (Paper I, `source_pairing`): a source functional `L` whose derivative is `c L` has `c = 1`, so `a = 1`.
* `leg_weights`: the reversal exchanges the two legs and `P² = P`, so the legs are read as one quantity
  (`factorWorld`, Paper I Prop. 3.4, Cor. 3.5): `a' = a`.
* `coupling_norm`: in the orthonormal label basis, with `P = I − k̂k̂ᵀ`, `‖V_μ‖² = tr(PᵀP) + tr((P²)ᵀP²) = 4`.
-/

@[expose] public section

open Matrix QEG.PaperI QEG.Unification.Chain

namespace QEG.PaperIII

theorem source_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ)
    (h : HasFDerivAt (fun G => L G) (c • L) 0) : c = 1 := by
  have h0 := QEG.PaperI.source_pairing L 0 0
  simp only [sub_zero] at h0
  have e := h.unique h0
  by_contra hc
  apply hL
  have : (c - 1) • L = 0 := by rw [sub_smul, e, one_smul, sub_self]
  exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc)

theorem leg_weights {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (a a' : ℝ)
    (hread : (factorWorld 𝒲.B fun b : Bool => if b then a' else a).Part 𝒲) : a' = a := by
  have h := one_factor (hread.single h𝒲) true false
  simpa using h

theorem coupling_norm (k : Fin 3 → ℝ) (hk : k ⬝ᵥ k = 1) :
    let P : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec k k
    P * P = P ∧ trace (Pᵀ * P) + trace ((P * P)ᵀ * (P * P)) = 4 := by
  intro P
  have hPP : P * P = P := by
    simp only [P, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec, hk,
      one_smul]
    abel
  have hPt : Pᵀ = P := by simp [P, transpose_sub, transpose_vecMulVec]
  have htr : trace P = 2 := by
    simp only [P, trace_sub, trace_one, trace_vecMulVec, Fintype.card_fin, hk]; norm_num
  refine ⟨hPP, ?_⟩
  rw [hPP, hPt, hPP, htr]; norm_num

end QEG.PaperIII
