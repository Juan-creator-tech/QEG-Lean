module

public import QEG.PaperI.PhysicalQuotient
public import QEG.PaperI.ReturnPlane

@[expose] public section

/-!
# Paper I, Proposition «The primitive return acts on the retained TT datum»

* `helicity_two_once`: under the rotations of the transverse plane, the helicity-two part of
  `Sym²(T*M)` is exactly the traceless symmetric block `W_k`; `intertwiner_range`: every
  equivariant map `W_k → Sym²(T*M)` has its range in `W_k`. The representation occurs once.
* `doubled_flow`: the evolution `1 ⊗ r(ωs)` of all Cauchy data is of the form `g ⊗ 1` only where
  `sin ωs = 0`: the Hamiltonian flow on `T*W_k` is not the return of a datum of `W_k`.
* `history_split`: every history is the sum `e^{sA}w₊ + e^{−sA}w₋` of two returns of opposite
  orientation, uniquely; `returned_iff`: it is one return exactly when `q̇(0) = A q(0)`;
  `return_ne_zero`: a return carries no nonzero datum to `0`.
* `no_adjoined_copy`: «a copy of the polarization space not contained in the carrier block is a second bearer of
  the datum, excluded by single-carrier completeness» (l. 3028-3031);
* `block_ne_iff`: the TT block is nonzero exactly when there are two transverse directions (l. 3131-3133), so the
  choice of `A ≠ B` in the realizations is the premise «nonzero primitive tensor block»;
* `JointRealization.tt_history_split`: the splitting for the return generator of the realization.
-/

namespace QEG.PaperI.Datum

open Matrix

/-! ### The block occurs once -/

/-- The quarter turn of the transverse plane. -/
def Jq : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The generator of the transverse rotations on tensors `h ↦ Q h Qᵀ`, `Q = 1 ⊕ e^{θJ}`. -/
def dRot (H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  fromBlocks 0 0 0 Jq * H - H * fromBlocks 0 0 0 Jq

/-- The block `W_k`: traceless symmetric tensors of the transverse plane. -/
def IsW (H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Prop :=
  ∃ D : Matrix (Fin 2) (Fin 2) ℝ, Dᵀ = D ∧ D.trace = 0 ∧ H = fromBlocks 0 0 0 D

/-- **`W_k` occurs exactly once**: a symmetric tensor has helicity two (`dRot² H = −4H`) exactly
when it lies in `W_k`. -/
theorem helicity_two_once (H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (hH : Hᵀ = H) :
    dRot (dRot H) = -(4 : ℝ) • H ↔ IsW H := by
  constructor
  · intro h
    have e : ∀ i j, dRot (dRot H) i j = -(4 : ℝ) * H i j := fun i j => by rw [h]; rfl
    have s : ∀ i j, H j i = H i j := fun i j => congrFun (congrFun hH i) j
    simp only [dRot, Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Jq] at e
    have hP : ∀ a b, H (.inl a) (.inl b) = 0 := fun a b => by
      have := e (.inl a) (.inl b); simp at this; linarith
    have hB : ∀ a b, H (.inl a) (.inr b) = 0 := fun a b => by
      have := e (.inl a) (.inr b)
      fin_cases b <;> simp at this ⊢ <;> linarith
    have hD : H (.inr 0) (.inr 0) + H (.inr 1) (.inr 1) = 0 := by
      have := e (.inr 0) (.inr 0)
      have h1 := s (.inr 0) (.inr 1)
      simp at this; linarith
    refine ⟨H.toBlocks₂₂, ?_, ?_, ?_⟩
    · ext i j; exact s (.inr i) (.inr j)
    · simpa [trace, Fin.sum_univ_two, toBlocks₂₂] using hD
    · ext i j
      rcases i with i | i <;> rcases j with j | j
      · simpa using hP i j
      · simpa using hB i j
      · simpa using (s (.inl j) (.inr i)).trans (hB j i)
      · simp [toBlocks₂₂]
  · rintro ⟨D, hs, ht, rfl⟩
    have h10 : D 1 0 = D 0 1 := congrFun (congrFun hs 0) 1
    have h11 : D 1 1 = -D 0 0 := by simp [trace, Fin.sum_univ_two] at ht; linarith
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [dRot, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Jq, h10, h11] <;> ring

theorem isW_dRot (H) (hH : IsW H) : IsW (dRot H) := by
  obtain ⟨D, hs, ht, rfl⟩ := hH
  have h10 : D 1 0 = D 0 1 := congrFun (congrFun hs 0) 1
  have h11 : D 1 1 = -D 0 0 := by simp [trace, Fin.sum_univ_two] at ht; linarith
  refine ⟨Jq * D - D * Jq, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Jq, h10, h11, vecMul, dotProduct] <;> ring
  · simp [trace, Matrix.mul_apply, Fin.sum_univ_two, Jq, h10, h11, vecMul, dotProduct]
  · simp [dRot, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]

/-- **No carrier block at a point contains a second copy of `W_k`**: a linear map into `Sym²(T*M)`
that intertwines the transverse rotations on `W_k` has its values in `W_k`. -/
theorem intertwiner_range (T : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →ₗ[ℝ]
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hT : ∀ H, IsW H → (T H)ᵀ = T H) (hc : ∀ H, IsW H → T (dRot H) = dRot (T H))
    (H) (hH : IsW H) : IsW (T H) := by
  have hsym : Hᵀ = H := by
    obtain ⟨D, hs, -, rfl⟩ := hH; simp [fromBlocks_transpose, hs]
  rw [← helicity_two_once _ (hT H hH), ← hc H hH, ← hc _ (isW_dRot H hH),
    (helicity_two_once H hsym).mpr hH, map_smul]

/-! ### Returned histories versus arbitrary Cauchy data -/

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **The doubled Cauchy space is not returned.** If the evolution `(q, v) ↦ (cos θ q + sin θ v,
−sin θ q + cos θ v)` of all Cauchy data is `(q, v) ↦ (g q, g v)` for a linear `g`, then
`sin θ = 0`. -/
theorem doubled_flow [Nontrivial W] (θ : ℝ) (g : W →ₗ[ℝ] W)
    (h : ∀ q v : W, (Real.cos θ • q + Real.sin θ • v, -Real.sin θ • q + Real.cos θ • v) =
      (g q, g v)) : Real.sin θ = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have := congrArg Prod.fst (h 0 v)
  simp only [smul_zero, zero_add, map_zero] at this
  exact (smul_eq_zero.mp this).resolve_right hv

/-- The return `e^{sA} = cos(ωs) + (sin(ωs)/ω) A` for `A² = −ω²` (`return_exp_rotation`). -/
noncomputable def ret (A : W →ₗ[ℝ] W) (ω s : ℝ) (w : W) : W :=
  Real.cos (ω * s) • w + (Real.sin (ω * s) / ω) • A w

/-- The history with Cauchy data `(q, v)`. -/
noncomputable def hst (ω : ℝ) (q v : W) (s : ℝ) : W :=
  Real.cos (ω * s) • q + (Real.sin (ω * s) / ω) • v

variable (A : W →ₗ[ℝ] W) {ω : ℝ}

/-- **Every history is the sum of the returns of two data of opposite orientation, uniquely.** -/
theorem history_split (hω : ω ≠ 0) (hA : ∀ w, A (A w) = -(ω ^ 2) • w) (q v : W) :
    ∃! p : W × W, ∀ s, hst ω q v s = ret A ω s p.1 + ret A ω (-s) p.2 := by
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
  refine ⟨((1 / 2 : ℝ) • (q - (ω ^ 2)⁻¹ • A v), (1 / 2 : ℝ) • (q + (ω ^ 2)⁻¹ • A v)), ?_, ?_⟩
  · intro s
    simp only [hst, ret, map_smul, map_sub, map_add, hA, mul_neg, Real.cos_neg, Real.sin_neg]
    match_scalars <;> field_simp <;> ring
  · rintro ⟨a, b⟩ h
    have h0 := h 0
    have h1 := h (Real.pi / 2 / ω)
    have e1 : ω * (Real.pi / 2 / ω) = Real.pi / 2 := by field_simp
    simp only [hst, ret, mul_zero, neg_zero, Real.cos_zero, Real.sin_zero, zero_div, zero_smul,
      one_smul, add_zero] at h0
    simp only [hst, ret, mul_neg, e1, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, zero_add] at h1
    have h2 : v = A a - A b := by
      have := congrArg (fun x => ω • x) h1
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hω, mul_one] at this
      rw [← one_smul ℝ v, this]; module
    have h3 : (ω ^ 2)⁻¹ • A v = b - a := by
      rw [h2, map_sub, hA, hA, smul_sub, smul_smul, smul_smul]
      rw [mul_neg, inv_mul_cancel₀ hω2]; module
    refine Prod.ext ?_ ?_
    · simp only [h3, h0]; module
    · simp only [h3, h0]; module

/-- **One return exactly when the velocity is `A q`.** -/
theorem returned_iff (hω : ω ≠ 0) (q v : W) : (∃ w, ∀ s, hst ω q v s = ret A ω s w) ↔ v = A q := by
  constructor
  · rintro ⟨w, h⟩
    have h0 := h 0
    simp only [hst, ret, mul_zero, Real.cos_zero, Real.sin_zero, zero_div, zero_smul, one_smul,
      add_zero] at h0
    have h1 := h (Real.pi / 2 / ω)
    have e1 : ω * (Real.pi / 2 / ω) = Real.pi / 2 := by field_simp
    simp only [hst, ret, e1, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add] at h1
    rw [h0]
    exact smul_right_injective _ (one_div_ne_zero hω) h1
  · rintro rfl; exact ⟨q, fun _ => rfl⟩

/-- **A return carries no nonzero datum to zero.** -/
theorem return_ne_zero (hω : ω ≠ 0) (hA : ∀ w, A (A w) = -(ω ^ 2) • w) (s : ℝ) {w : W}
    (h : ret A ω s w = 0) : w = 0 := by
  have hback : ret A ω (-s) (ret A ω s w) = w := by
    simp only [ret, map_add, map_smul, hA, mul_neg, Real.cos_neg, Real.sin_neg]
    have hcs := Real.sin_sq_add_cos_sq (ω * s)
    match_scalars
    · field_simp
      linear_combination hcs
    · ring
  rw [← hback, h]; simp [ret]

end QEG.PaperI.Datum

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Datum

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **Adjoined copy.** Copies of a datum borne by different bearers are one: the postulate leaves one bearer. That a copy
not contained in the carrier block is borne by another bearer (l. 3028-3031) is the hypothesis `hcopy`. -/
theorem no_adjoined_copy {k : ℕ} (bearer : Fin k → M.Bearer) (hcopy : Function.Injective bearer) : k ≤ 1 := by
  by_contra h
  have h2 : 1 < k := not_le.1 h
  have e : (⟨0, by omega⟩ : Fin k) = ⟨1, h2⟩ := hcopy (World.bearer_unique M.single _ _)
  simp at e

/-- **The transverse traceless block is nonzero exactly when there are two transverse directions** («for `d − 1 ≤ 1`,
`Sym²₀(ℝ^{d−1}) = 0`, so the block vanishes and carries no return»). -/
theorem block_ne_iff : (∃ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h ∧ h.trace = 0 ∧ h ≠ 0) ↔ ∃ A B : Fin n, A ≠ B := by
  constructor
  · rintro ⟨h, -, ht, hne⟩
    by_contra hno
    push Not at hno
    apply hne
    ext i j
    have hs : h.trace = h i i := by
      rw [Matrix.trace, Finset.sum_eq_single i (fun b _ hb => absurd (hno b i) hb) (by simp)]; rfl
    rw [hno j i, Matrix.zero_apply, ← hs, ht]
  · rintro ⟨A, B, hAB⟩
    refine ⟨single A A 1 - single B B 1, by simp [transpose_sub], by simp [trace_sub], fun h0 => ?_⟩
    have := congrFun (congrFun h0 A) A
    simp [single_apply, hAB.symm] at this

/-- **Returned histories versus arbitrary Cauchy data, on the realization.** On the transverse
traceless block of the joint realization, with the return generator `A`, `A² = −ω²`, every history is
uniquely a sum of two returns of opposite orientation, whose data lie in the block; and it is one
return exactly when `q̇(0) = A q(0)`. -/
theorem JointRealization.tt_history_split (R : JointRealization hODE M n)
    (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ (W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (A : W →ₗ[ℝ] W) (ω : ℝ),
      (∀ h, h ∈ W ↔ hᵀ = h ∧ h.trace = 0) ∧ (∀ w, (A w : Matrix (Fin n) (Fin n) ℝ) = R.tt.Ag w) ∧
      ω ≠ 0 ∧ ω ^ 2 = -(R.toPrimitiveRealization.Gb R.ξ₀ R.ξ₀ /
        R.toPrimitiveRealization.Gb R.ds R.ds) ∧
      (∀ q v : W, ∃! p : W × W, ∀ s, hst ω q v s = ret A ω s p.1 + ret A ω (-s) p.2) ∧
      ∀ q v : W, (∃ w, ∀ s, hst ω q v s = ret A ω s w) ↔ v = A q := by
  obtain ⟨ω, hω, hω2, hsq⟩ := R.tt_gen_sq hSF hSO hFFT hU
  let W : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    { carrier := {h | hᵀ = h ∧ h.trace = 0}
      add_mem' := by
        rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
        exact ⟨by rw [transpose_add, h1, h3], by rw [trace_add, h2, h4, add_zero]⟩
      zero_mem' := ⟨transpose_zero, trace_zero _ _⟩
      smul_mem' := by
        rintro c a ⟨h1, h2⟩
        exact ⟨by rw [transpose_smul, h1], by rw [trace_smul, h2, smul_zero]⟩ }
  have hpres : ∀ h ∈ W, (R.tt.Ag : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _) h ∈ W := fun h hh =>
    let t := R.tt.Apres h ⟨hh.1, hh.2⟩; ⟨t.1, t.2⟩
  let A : W →ₗ[ℝ] W := (R.tt.Ag : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] _).restrict hpres
  have hA : ∀ w, A (A w) = -(ω ^ 2) • w := fun w => Subtype.ext (hsq w.1 w.2.1 w.2.2)
  exact ⟨W, A, ω, fun h => Iff.rfl, fun w => rfl, hω, hω2, history_split A hω hA,
    returned_iff A hω⟩

end QEG.PaperI
