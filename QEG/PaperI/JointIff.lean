module

public import QEG.PaperI.PaperIChain
public import QEG.PaperI.FieldClauseWitness

/-!
# Paper I, Theorem «Joint selection of signature, history direction and dimension» (l. 3047), as one equivalence

`joint_selection_iff`: on a primitive tensor realization and a history covector `ds` of nonzero norm, the history clause holds on the transverse blocks
(`HistoryClause`: a return of the field block that satisfies the two sentences of the text) if and only if `D = 4`, the inertia is `(1, 3)` up to overall sign and
`ds` is timelike.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Block Density Hist FieldBlock FieldBlock.RetWitness

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- **The history clause on the transverse blocks of a primitive tensor realization**: there is a return of the field block with the two sentences of the text
(`FieldClause`), on blocks that are unmarked (for `n = 2`). -/
def HistoryClause (P : PrimitiveRealization hODE M n) (ds : Idx n → ℝ) : Prop :=
  (∃ R : FieldReturn M.Bearer P.G ds, FieldClause P R) ∧
    (n = 2 → ∀ ξ, Transverse P.G ds ξ → ∀ (f : FieldBlock.Frame P.G ds ξ) (A B : Fin n), A ≠ B →
      PrimitiveRealization.UnmarkedBlock hODE !![f.σ (.inr A), 0; 0, f.σ (.inr B)])

/-- **`D = 4`, inertia `(1, 3)` up to overall sign, `ds` timelike**: every nonzero covector orthogonal to `ds` has the sign opposite to that of `ds`. -/
def JointSelection (P : PrimitiveRealization hODE M n) (ds : Idx n → ℝ) : Prop :=
  n + 2 = 4 ∧ ∀ ξ, P.Gb ds ξ = 0 → ξ ≠ 0 → P.Gb ξ ξ / P.Gb ds ds < 0

/-- there is a transverse covector of nonzero norm -/
theorem exists_transverse (P : PrimitiveRealization hODE M n) {ds : Idx n → ℝ} (hds : P.Gb ds ds ≠ 0) : ∃ ξ, Transverse P.G ds ξ := by
  by_contra hno
  push Not at hno
  -- every covector orthogonal to `ds` would be null, hence orthogonal to all the others and to `ds`
  have hsym : ∀ x y : Idx n → ℝ, x ⬝ᵥ (P.G⁻¹ *ᵥ y) = y ⬝ᵥ (P.G⁻¹ *ᵥ x) := fun x y => by
    have hGi : (P.G⁻¹)ᵀ = P.G⁻¹ := by rw [transpose_nonsing_inv, P.G_symm]
    rw [dotProduct_mulVec, ← mulVec_transpose, hGi, dotProduct_comm]
  have hnull : ∀ x, ds ⬝ᵥ (P.G⁻¹ *ᵥ x) = 0 → x ⬝ᵥ (P.G⁻¹ *ᵥ x) = 0 := fun x hx => by
    by_contra h; exact hno x ⟨hx, h⟩
  have hq : ds ⬝ᵥ (P.G⁻¹ *ᵥ ds) ≠ 0 := fun h => hds ((P.Gb_apply _ _).trans h)
  have hbil : ∀ x y, ds ⬝ᵥ (P.G⁻¹ *ᵥ x) = 0 → ds ⬝ᵥ (P.G⁻¹ *ᵥ y) = 0 → x ⬝ᵥ (P.G⁻¹ *ᵥ y) = 0 := fun x y hx hy => by
    have h1 := hnull (x + y) (by rw [mulVec_add, dotProduct_add, hx, hy, add_zero])
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hnull x hx, hnull y hy, hsym y x] at h1
    linarith
  -- so every `x ⊥ ds` is in the radical
  have hrad : ∀ x, ds ⬝ᵥ (P.G⁻¹ *ᵥ x) = 0 → x = 0 := fun x hx => by
    have h1 : ∀ y, y ⬝ᵥ (P.G⁻¹ *ᵥ x) = 0 := fun y => by
      set c := (ds ⬝ᵥ (P.G⁻¹ *ᵥ y)) / (ds ⬝ᵥ (P.G⁻¹ *ᵥ ds))
      have h2 : ds ⬝ᵥ (P.G⁻¹ *ᵥ (y - c • ds)) = 0 := by
        rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hq, sub_self]
      have h3 := hbil _ x h2 hx
      rw [sub_dotProduct, smul_dotProduct, hx, smul_zero, sub_zero] at h3
      exact h3
    have h4 : P.G⁻¹ *ᵥ x = 0 := dotProduct_eq_zero _ fun y => by rw [dotProduct_comm]; exact h1 y
    have := congrArg (fun z => P.G *ᵥ z) h4
    simpa [mulVec_mulVec, mul_nonsing_inv _ P.G_unit] using this
  -- but `ds^⊥` is not zero
  let φ : (Idx n → ℝ) →ₗ[ℝ] ℝ := { toFun := fun x => ds ⬝ᵥ (P.G⁻¹ *ᵥ x), map_add' := fun x y => by rw [mulVec_add, dotProduct_add], map_smul' := fun c x => by rw [mulVec_smul, dotProduct_smul]; rfl }
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 hrad
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Idx] at this
  omega

/-- the data of the joint realization, from the history clause -/
theorem HistoryClause.selection {P : PrimitiveRealization hODE M n} {ds : Idx n → ℝ} (hds : P.Gb ds ds ≠ 0) (H : HistoryClause P ds)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hOT : Cited.FiniteDimOneParameter (ttS n))
    (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected) (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    JointSelection P ds := by
  obtain ⟨⟨R, C⟩, hun⟩ := H
  have hq : ds ⬝ᵥ (P.G⁻¹ *ᵥ ds) ≠ 0 := fun h => hds ((P.Gb_apply _ _).trans h)
  have hP := fun ξ (h : Transverse P.G ds ξ) => C.exists_plane hq h fun hn => hun hn ξ h
  have tr : ∀ {ξ}, P.Gb ds ξ = 0 → P.Gb ξ ξ ≠ 0 → Transverse P.G ds ξ := fun h1 h2 =>
    ⟨(P.Gb_apply _ _).symm.trans h1, fun h => h2 ((P.Gb_apply _ _).trans h)⟩
  let RR : ReturnRealization hODE M n :=
    { toPrimitiveRealization := P, ds := ds, ds_nc := hds, ret := fun ξ h1 h2 => (hP ξ (tr h1 h2)).some.toReturn }
  obtain ⟨ξ₀, h0⟩ := exists_transverse P hds
  have h01 : P.Gb ds ξ₀ = 0 := (P.Gb_apply _ _).trans h0.1
  have h02 : P.Gb ξ₀ ξ₀ ≠ 0 := fun h => h0.2 ((P.Gb_apply _ _).symm.trans h)
  let d := (hP ξ₀ h0).some
  have hsg := fun i => transverse_signs (RR.toHistory hH hO) hSF hFFT hU d.f i d.A
  have hs2 : d.f.σ (.inr d.A) ^ 2 = 1 := by rcases d.f.σ_sign (.inr d.A) with h | h <;> rw [h] <;> norm_num
  have kv0 : (kv 0 0 : Idx n → ℝ) = 0 := by funext i; rcases i with i | i <;> [fin_cases i <;> simp [kv]; simp [kv]]
  have hs0 : d.f.s0 ≠ 0 := fun h => hds (by
    have h1 : ds = 0 := d.f.hds.trans (by rw [h, kv0, mulVec_zero])
    rw [h1]; simp)
  have ht0 : d.f.t0 ≠ 0 := fun h => h02 (by
    have h1 : ξ₀ = 0 := d.f.hξ.trans (by rw [h, kv0, mulVec_zero])
    rw [h1]; simp)
  obtain ⟨rd, -⟩ := d.exists_tt hFFT hU _ hs2 hsg hs0 ht0
  let J : ReturnJoint hODE M n := { toReturnRealization := RR, ξ₀ := ξ₀, ξ₀_perp := h01, ξ₀_nc := h02, tt := rd }
  exact ⟨((J.toJoint hH hO hOT).dimension_four hSF hSO hFFT hU).2, ((RR.toHistory hH hO).lorentzian hSF hFFT hU).1⟩

/-- **Theorem «Joint selection», l. 3047-3055**: the history clause holds on a nonzero primitive tensor block if and only if `D = 4`, the inertia of `G` is
`(1, 3)` up to overall sign, and `ds` is timelike. -/
theorem joint_selection_iff (P : PrimitiveRealization hODE M n) {ds : Idx n → ℝ} (hds : P.Gb ds ds ≠ 0)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2))) (hOT : Cited.FiniteDimOneParameter (ttS n))
    (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected) (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    HistoryClause P ds ↔ JointSelection P ds := by
  refine ⟨fun H => H.selection hds hH hO hOT hSF hSO hFFT hU, fun ⟨hD, hsig⟩ => ?_⟩
  obtain rfl : n = 2 := by omega
  -- the postulate leaves exactly one bearer
  obtain ⟨b, hb⟩ := (World.singleSubstrate_iff.1 M.single).1
  haveI : Unique M.Bearer := ⟨⟨b⟩, fun x => hb x⟩
  have hq : ds ⬝ᵥ (P.G⁻¹ *ᵥ ds) ≠ 0 := fun h => hds ((P.Gb_apply _ _).trans h)
  obtain ⟨ξ₀, h0⟩ := exists_transverse P hds
  obtain ⟨g⟩ := exists_frame P.G_symm P.G_unit.ne_zero hq h0
  have hdot := fun x y => frame_dot P.G g.F g.Finv g.F_inv g.σ g.σ_sign g.frame x y
  have hds' : P.Gb ds ds = g.σ (.inl 0) * g.s0 ^ 2 := by
    rw [P.Gb_apply]
    have e : ds ⬝ᵥ (P.G⁻¹ *ᵥ ds) = (g.Finvᵀ *ᵥ kv g.s0 0) ⬝ᵥ (P.G⁻¹ *ᵥ (g.Finvᵀ *ᵥ kv g.s0 0)) := congrArg (fun x => x ⬝ᵥ (P.G⁻¹ *ᵥ x)) g.hds
    rw [e, hdot]; simp [mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv]; ring
  have hs0 : g.s0 ≠ 0 := fun h => hds (by rw [hds', h]; ring)
  -- the signs of the other directions
  have hsgn : ∀ μ, μ ≠ .inl 0 → g.σ μ = -g.σ (.inl 0) := fun μ hμ => by
    let v : Idx 2 → ℝ := g.Finvᵀ *ᵥ Pi.single μ 1
    have h1 : P.Gb ds v = 0 := by
      rw [P.Gb_apply]
      have e : ds ⬝ᵥ (P.G⁻¹ *ᵥ v) = (g.Finvᵀ *ᵥ kv g.s0 0) ⬝ᵥ (P.G⁻¹ *ᵥ v) := congrArg (fun x => x ⬝ᵥ (P.G⁻¹ *ᵥ v)) g.hds
      rw [e, hdot]
      rcases μ with μ | μ <;> fin_cases μ <;> simp [mulVec_diagonal, dotProduct, Pi.single_apply, kv] at hμ ⊢
    have h2 : P.Gb v v = g.σ μ := by rw [P.Gb_apply, hdot]; simp [mulVec_diagonal, dotProduct, Pi.single_apply]
    have hv : v ≠ 0 := fun h => by
      rw [h] at h2; simp at h2
      rcases g.σ_sign μ with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2
    have h3 := hsig v h1 hv
    rw [h2, hds'] at h3
    have hp : 0 < g.s0 ^ 2 := by positivity
    rcases g.σ_sign μ with h4 | h4 <;> rcases g.σ_sign (.inl 0) with h5 | h5 <;> rw [h4, h5] at h3 ⊢
    · exact absurd h3 (not_lt.2 (by positivity))
    · norm_num
    · exact absurd h3 (not_lt.2 (by rw [neg_one_mul, div_neg, neg_div, neg_neg]; positivity))
  let f : Fr P.G ds :=
    { F := g.F, Finv := g.Finv, inv := g.F_inv, s := g.σ (.inl 0), hs := g.σ_sign _
      frame := g.frame.trans (congrArg diagonal (funext fun μ => by
        by_cases h : μ = .inl 0
        · subst h; simp [sg]
        · rw [hsgn μ h]; simp [sg, h]))
      d0 := g.s0, d0_ne := hs0
      hds := by
        have h1 : g.Fᵀ *ᵥ ds = kv g.s0 0 := by
          have : g.Fᵀ *ᵥ (g.Finvᵀ *ᵥ kv g.s0 0) = kv g.s0 0 := by rw [mulVec_mulVec, ← transpose_mul, g.F_inv, transpose_one, one_mulVec]
          exact (congrArg (fun x => g.Fᵀ *ᵥ x) g.hds).trans this
        rw [h1]; funext i; rcases i with i | i <;> fin_cases i <;> simp [kv, Pi.single_apply] }
  exact ⟨⟨_, f.clause P hFFT hU⟩, fun _ ξ _ g' A B _ => f.unmarked hODE g' A B⟩

end QEG.PaperI
