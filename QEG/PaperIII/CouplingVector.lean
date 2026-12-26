module

public import QEG.PaperIII.LabelsChain
public import QEG.PaperI.Reciprocity
public import QEG.PaperIII.DualResponse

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

/-- **The returned contraction is the adjoint composite** (Lemma 8.14 (ii)): the determination is the adjoint leg of the
same source/determination pair (canonical duality, Paper I row 2054), so a source contraction by an orthogonal projector
`Π` is read on the outgoing amplitude as `Πᵀ Π`, which is `Π² = Π`. -/
theorem adjoint_composite {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hs : Qᵀ = Q)
    (hi : Q * Q = Q) : Qᵀ * Q = Q * Q ∧ Q * Q = Q := ⟨by rw [hs], hi⟩

/-- **The torsional coupling of the world** (Lemma 8.16): the transverse projector `P = I − k̂k̂ᵀ`, the source leg of
weight `a` (the derivative of the source functional `L` of the leg is `a L`) on the label `e_dir`, and the returned leg,
the adjoint composite `PᵀP` (`adjoint_composite`), of weight `a'` on the label `e_ret`. The reversal exchanges the two
labels (`labels_chain`, `directed_labels`) and `P² = P`, so the two legs are primitively congruent: no recorded datum
distinguishes their weights (Paper I, Prop. 3.4, Cor. 3.5). -/
structure TorsionalCoupling (𝒲 : World) where
  k : Fin 3 → ℝ
  unit : k ⬝ᵥ k = 1
  a : ℝ
  a' : ℝ
  L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ
  L_ne : L ≠ 0
  sourceLeg : HasFDerivAt (fun G => L G) (a • L) 0
  /-- the two legs, exchanged by the reversal, read as one quantity -/
  legs : (factorWorld 𝒲.B fun b : Bool => if b then a' else a).Part 𝒲

namespace TorsionalCoupling
variable {𝒲 : World} (C : TorsionalCoupling 𝒲)

/-- the transverse projector -/
def P : Matrix (Fin 3) (Fin 3) ℝ := 1 - vecMulVec C.k C.k

/-- the coupling vector in the orthonormal label basis `(e_dir, e_ret)`: the coordinates of its two legs -/
noncomputable def V : (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) → ℝ :=
  Sum.elim (fun ij => (C.a • C.P) ij.1 ij.2) fun ij => (C.a' • (C.Pᵀ * C.P)) ij.1 ij.2

/-- **The weights are one** -/
theorem weights (h𝒲 : 𝒲.SingleSubstrate) : C.a = 1 ∧ C.a' = 1 := by
  have h1 := source_weight C.L C.L_ne C.a C.sourceLeg
  exact ⟨h1, (leg_weights h𝒲 C.a C.a' C.legs).trans h1⟩

theorem trace_sq (M : Matrix (Fin 3) (Fin 3) ℝ) : ∑ ij : Fin 3 × Fin 3, M ij.1 ij.2 * M ij.1 ij.2 = trace (Mᵀ * M) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **The Gram norm of the coupling vector is `4`** -/
theorem coupling_vector_norm (h𝒲 : 𝒲.SingleSubstrate) : C.V ⬝ᵥ C.V = 4 := by
  obtain ⟨ha, ha'⟩ := C.weights h𝒲
  obtain ⟨hPP, hn⟩ := coupling_norm C.k C.unit
  have hPt : C.Pᵀ = C.P := by simp [P, transpose_sub, transpose_vecMulVec]
  simp only [V, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ha, ha', one_smul]
  rw [trace_sq, trace_sq]
  simpa [P, hPt] using hn

/-- **The torsional modulus factor on the chain** (Theorem 8.21): the Gram norm `4` of `V_μ` discharges the hypothesis of
`torsional_modulus_factor`. -/
theorem torsional_factor (h𝒲 : 𝒲.SingleSubstrate) (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1) :
    (1 - α * (C.V ⬝ᵥ ((1 + α • (3 : ℝ) • (1 : Matrix _ _ ℝ))⁻¹ *ᵥ C.V)))⁻¹ = Fmu α :=
  torsional_modulus_factor α hα hα1 C.V (C.coupling_vector_norm h𝒲)

end TorsionalCoupling

/-- the hypotheses of `TorsionalCoupling` are met: a world made of the reading of the legs, with unit weights -/
theorem torsional_coupling_nonvacuous : ∃ (𝒲 : World) (_ : 𝒲.SingleSubstrate), Nonempty (TorsionalCoupling 𝒲) := by
  let 𝒲 := factorWorld Unit fun b : Bool => if b then (1 : ℝ) else 1
  have h𝒲 : 𝒲.SingleSubstrate := World.singleSubstrate_iff.2 ⟨⟨(), fun _ => rfl⟩, fun _ x y _ => by
    cases x <;> cases y <;> rfl⟩
  let L0 : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun M => ∑ i, M i i, map_add' := fun M N => by simp [Finset.sum_add_distrib],
      map_smul' := fun c M => by simp [Finset.mul_sum] }
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] ℝ := L0.toContinuousLinearMap
  have hL : L ≠ 0 := fun h => by
    have := congrArg (fun f => f (fun i j => if i = j then 1 else 0)) h
    simp [L, L0] at this
  refine ⟨𝒲, h𝒲, ⟨⟨Pi.single 0 1, by simp, 1, 1, L, hL, by simpa using L.hasFDerivAt, ?_⟩⟩⟩
  exact ⟨Equiv.refl _, id, fun _ => id, fun _ _ _ h => h, fun _ _ => rfl⟩

end QEG.PaperIII
