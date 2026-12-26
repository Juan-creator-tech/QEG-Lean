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

/-! ### A finite network of relations -/

section Network

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the incidence vector of a relation joining two cells -/
def edgeVec (p : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)) : (Fin 2 ⊕ ι) → ℝ := Pi.single p.1 1 - Pi.single p.2 1

/-- the quadratic incidence form of a network of relations `E` with coefficients `κ`:
`Σ_e κ_e (u_a − u_b)²` -/
noncomputable def netL (E : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))) (κ : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι) → ℝ) :
    Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ :=
  ∑ e ∈ E, κ e • vecMulVec (edgeVec e) (edgeVec e)

theorem edgeVec_dot (e : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι)) (x : (Fin 2 ⊕ ι) → ℝ) :
    edgeVec e ⬝ᵥ x = x e.1 - x e.2 := by
  rw [edgeVec, sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]

theorem netL_quad (E : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))) (κ : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι) → ℝ)
    (x : (Fin 2 ⊕ ι) → ℝ) : x ⬝ᵥ (netL E κ *ᵥ x) = ∑ e ∈ E, κ e * (x e.1 - x e.2) ^ 2 := by
  simp only [netL, Matrix.sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm x, edgeVec_dot]
  ring

theorem netL_symm (E : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))) (κ : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι) → ℝ) :
    (netL E κ)ᵀ = netL E κ := by
  simp [netL, transpose_sum, transpose_smul, transpose_vecMulVec]

theorem netL_const (E : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))) (κ : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι) → ℝ) :
    netL E κ *ᵥ (fun _ => 1) = 0 := by
  simp only [netL, Matrix.sum_mulVec, smul_mulVec, vecMulVec_mulVec]
  refine Finset.sum_eq_zero fun e _ => ?_
  have : edgeVec e ⬝ᵥ (fun _ => (1 : ℝ)) = 0 := by rw [edgeVec_dot]; ring
  simp [this]

theorem netL_psd (E : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))) (κ : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι) → ℝ)
    (hκ : ∀ e ∈ E, 0 < κ e) : (netL E κ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simpa using congrFun (congrFun (netL_symm E κ) i) j
  · simp only [star_trivial]
    rw [netL_quad]
    exact Finset.sum_nonneg fun e he => mul_nonneg (hκ e he).le (sq_nonneg _)

/-- **Lemma 7.10(ii) for a network of relations**: two cells joined, possibly through interior
cells, by a finite connected network of relations of positive coefficient. With the interior block
definite (a zero interior mode would be a further zero of the reduced static Hessian, carrying an
independent history datum: declared exclusion, Paper I rows 2141, 2176), the exact boundary
response is `κ_eff (I − T)` with `κ_eff > 0`. -/
theorem network_blocking (E : Finset ((Fin 2 ⊕ ι) × (Fin 2 ⊕ ι))) (κ : (Fin 2 ⊕ ι) × (Fin 2 ⊕ ι) → ℝ)
    (hκ : ∀ e ∈ E, 0 < κ e) (hD : (netL E κ).toBlocks₂₂.PosDef)
    (hconn : Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (Sum.inl 0) (Sum.inl 1)) :
    ∃ κeff : ℝ, 0 < κeff ∧ (netL E κ).toBlocks₁₁ - (netL E κ).toBlocks₁₂ * (netL E κ).toBlocks₂₂⁻¹ *
      ((netL E κ).toBlocks₁₂)ᴴ = κeff • (1 - endpointT) := by
  set L := netL E κ with hLdef
  have hs := netL_symm E κ
  have h21 : L.toBlocks₂₁ = (L.toBlocks₁₂)ᴴ := by
    ext i j
    have := congrFun (congrFun hs (Sum.inl j)) (Sum.inr i)
    simp only [transpose_apply] at this
    simp only [toBlocks₂₁, toBlocks₁₂, conjTranspose_apply, star_trivial, of_apply]
    exact this
  have hF : fromBlocks L.toBlocks₁₁ L.toBlocks₁₂ (L.toBlocks₁₂)ᴴ L.toBlocks₂₂ = L := by
    rw [← h21, fromBlocks_toBlocks]
  obtain ⟨κeff, hk0, hK⟩ := relation_blocking L.toBlocks₁₁ L.toBlocks₁₂ L.toBlocks₂₂ hD
    (by rw [hF]; exact netL_psd E κ hκ) (by rw [hF]; exact netL_const E κ)
  refine ⟨κeff, lt_of_le_of_ne hk0 fun h0 => ?_, hK⟩
  -- κ_eff = 0: the boundary vector (1, 0) extends with zero energy, against connectivity
  haveI : Invertible L.toBlocks₂₂ := hD.isUnit.invertible
  set xB : Fin 2 → ℝ := Pi.single 0 1
  set y : ι → ℝ := -((L.toBlocks₂₂⁻¹ * (L.toBlocks₁₂)ᴴ) *ᵥ xB)
  have hid := schur_complement_eq₂₂ L.toBlocks₁₁ L.toBlocks₁₂ xB y hD.1
  rw [hF, hK, ← h0, zero_smul] at hid
  have hy0 : (L.toBlocks₂₂⁻¹ * (L.toBlocks₁₂)ᴴ) *ᵥ xB + y = 0 := by simp [y]
  rw [hy0] at hid
  simp only [star_trivial, zero_vecMul, zero_dotProduct, add_zero, vecMul_zero] at hid
  set x : (Fin 2 ⊕ ι) → ℝ := Sum.elim xB y
  have hE : ∑ e ∈ E, κ e * (x e.1 - x e.2) ^ 2 = 0 := by
    rw [← netL_quad, ← hLdef, dotProduct_mulVec]
    simpa [x] using hid
  have hterm : ∀ e ∈ E, x e.1 = x e.2 := fun e he => by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun e he => mul_nonneg (hκ e he).le (sq_nonneg _)).1 hE e he
    have := (mul_eq_zero.1 h).resolve_left (hκ e he).ne'
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith
  have hgen : ∀ b, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) (Sum.inl 0) b →
      x (Sum.inl 0) = x b := fun b hb => by
    induction hb with
    | refl => rfl
    | tail _ hab ih =>
      rcases hab with h | h
      · rw [ih, hterm _ h]
      · rw [ih, hterm _ h]
  have hpath : x (Sum.inl 0) = x (Sum.inl 1) := hgen _ hconn
  simp [x, xB] at hpath

end Network

end QEG.PaperIII
