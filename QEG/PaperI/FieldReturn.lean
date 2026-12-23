module

public import QEG.PaperI.ReturnRealization

/-!
# Paper I, Theorem «Lorentzian signature …», step «Natural action on transverse modes» (l. 2658-2674)

«The return `R(s)` of the block is a strongly continuous group of linear automorphisms of its regular
configuration chart, natural under the unmarked automorphisms of the stage. […] Its translations along the
slices `s = const` are automorphisms […], so by naturality `R(s)` commutes with them. A homogeneous mode of
transverse covector `ξ` is a joint eigenvector of these translations, with eigenvalue `e^{iξ(y)}`; `R(s)`
carries it to a joint eigenvector with the same eigenvalues, so it preserves the mode block `W_ξ` […] and
restricts there to the return of that retained block.»

* `FieldReturn`: the return of the field block on its configuration chart (Prop. «Formal content of the
  reflexive clause», history clause for a field block);
* `FieldReturn.commT`: it commutes with the translations of the slice;
* `FieldReturn.mode_ret`: it carries a mode of covector `ξ` to a mode of covector `ξ`;
* `FieldReturn.retBlock`, `retBlock_nat`: its restriction to `W_ξ`, natural under the isometries that fix the
  marking covectors;
* `FieldReturn.plane`, `FieldReturn.ttBlock`: the same return read in an adapted sign frame, on the helicity
  plane of two transverse directions and on the whole transverse traceless block.
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open Matrix QEG.TT QEG.PaperI

variable {n : ℕ}

theorem transport {Bearer E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (BR : BlockReturn Bearer E) (e : E' ≃L[ℝ] E) :
    ∃ B' : BlockReturn Bearer E', ∀ a b w, B'.hist a w b = e.symm (BR.hist a (e w) b) := by
  let hi : ℝ → E' → ℝ → E' := fun a w b => e.symm (BR.hist a (e w) b)
  have h1 : ∀ a w, hi a w a = w := fun a w => by simp [hi, BR.start]
  have h2 : ∀ a b w, hi b (hi a w b) = hi a w := fun a b w => funext fun c => by
    simp only [hi, e.apply_symm_apply, BR.junction]
  have h3 : ∀ w, Continuous fun p : ℝ × ℝ => hi p.1 w p.2 := fun w => e.symm.continuous.comp (BR.cont (e w))
  refine ⟨⟨hi, h1, h2, h3, fun a b => ?_, ?_⟩, fun _ _ _ => rfl⟩
  · obtain ⟨L, hL⟩ := BR.lin a b
    exact ⟨(e.symm : E →L[ℝ] E').comp (L.comp (e : E' →L[ℝ] E)), fun w => by simp [hi, hL]⟩
  · have htr : ∀ r p : ℝ, ∃ σ ∈ (HistoryReturn.ofHistories hi h1 h2 h3).preserving, σ r = p := fun r p => by
      obtain ⟨σ, hσ, e'⟩ := positions_transitive BR.single r p
      refine ⟨σ, fun a b => ?_, e'⟩
      ext w
      exact congrArg e.symm (congrArg (fun q : Equiv.Perm E => q (e w)) (hσ a b))
    refine World.singleSubstrate_iff.2 ⟨(World.singleSubstrate_iff.1 BR.single).1, fun r p q _ => ?_⟩
    simp only [positionWorld]
    rw [if_pos (htr r p), if_pos (htr r q)]

theorem restrict {Bearer E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (BR : BlockReturn Bearer E)
    (U : Submodule ℝ E) (hU : ∀ a b, ∀ w ∈ U, BR.hist a w b ∈ U) :
    ∃ BU : BlockReturn Bearer U, ∀ a b (w : U), (BU.hist a w b : E) = BR.hist a w b := by
  let hi : ℝ → U → ℝ → U := fun a w b => ⟨BR.hist a w b, hU a b w w.2⟩
  have h1 : ∀ a w, hi a w a = w := fun a w => Subtype.ext (BR.start a w)
  have h2 : ∀ a b w, hi b (hi a w b) = hi a w := fun a b w => funext fun c =>
    Subtype.ext (congrFun (BR.junction a b (w : E)) c)
  have h3 : ∀ w, Continuous fun p : ℝ × ℝ => hi p.1 w p.2 := fun w => (BR.cont (w : E)).subtype_mk _
  refine ⟨⟨hi, h1, h2, h3, fun a b => ?_, ?_⟩, fun _ _ _ => rfl⟩
  · obtain ⟨L, hL⟩ := BR.lin a b
    refine ⟨(L.comp U.subtypeL).codRestrict U fun w => ?_, fun w => Subtype.ext (hL w)⟩
    have := hU a b w w.2; rw [hL] at this; exact this
  · have htr : ∀ r p : ℝ, ∃ σ ∈ (HistoryReturn.ofHistories hi h1 h2 h3).preserving, σ r = p := fun r p => by
      obtain ⟨σ, hσ, e⟩ := positions_transitive BR.single r p
      refine ⟨σ, fun a b => ?_, e⟩
      ext w
      exact congrArg (fun q : Equiv.Perm E => q (w : E)) (hσ a b)
    refine World.singleSubstrate_iff.2 ⟨(World.singleSubstrate_iff.1 BR.single).1, fun r p q _ => ?_⟩
    simp only [positionWorld]
    rw [if_pos (htr r p), if_pos (htr r q)]

/-- an injective linear map of a finite-dimensional block with invariant range carries the return to the block -/
theorem pullback {Bearer E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (BR : BlockReturn Bearer E) (j : V →ₗ[ℝ] E)
    (hj : Function.Injective j) (hU : ∀ a b w, ∃ w', BR.hist a (j w) b = j w') :
    ∃ B' : BlockReturn Bearer V, ∀ a b w, j (B'.hist a w b) = BR.hist a (j w) b := by
  obtain ⟨BU, hBU⟩ := restrict BR (LinearMap.range j) (by
    rintro a b _ ⟨w, rfl⟩; obtain ⟨w', h⟩ := hU a b w; exact ⟨w', h.symm⟩)
  let e : V ≃L[ℝ] LinearMap.range j := (LinearEquiv.ofInjective j hj).toContinuousLinearEquiv
  obtain ⟨B', hB'⟩ := transport BU e
  refine ⟨B', fun a b w => ?_⟩
  have h1 : ∀ v, ((e v : LinearMap.range j) : E) = j v := fun v => rfl
  rw [← h1, hB', e.apply_symm_apply, hBU, h1]

/-- **The return carries a relation with what it relates** (clause (e), l. 465-466; l. 600-603). A presentation is
the return of a related datum `c • u + v` or the same relation among the returns of `u` and `v`; nothing recorded
distinguishes them, since the relation is recorded and is carried with what it relates. What is read is a continuous
functional of the block. -/
noncomputable def relationWorld (Bearer : Type) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hist : ℝ → E → ℝ → E) : World where
  B := Bearer
  ι := (ℝ × ℝ) × (E × E × ℝ) × (E →L[ℝ] ℝ)
  X _ := Bool
  D _ := Unit
  desc _ _ := ()
  O i r := if r then i.2.2 (hist i.1.1 (i.2.1.2.2 • i.2.1.1 + i.2.1.2.1) i.1.2)
    else i.2.2 (i.2.1.2.2 • hist i.1.1 i.2.1.1 i.1.2 + hist i.1.1 i.2.1.2.1 i.1.2)

/-- **The return is linear**, from the postulate on `relationWorld` and the separating dual. -/
theorem relation_linear {Bearer E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {hist : ℝ → E → ℝ → E}
    (h : (relationWorld Bearer hist).SingleSubstrate) (a b : ℝ) : IsLinearMap ℝ fun u => hist a u b := by
  have key : ∀ (c : ℝ) u v, hist a (c • u + v) b = c • hist a u b + hist a v b := fun c u v =>
    (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g => by
      simpa [relationWorld] using
        World.no_uncaused_difference h ((a, b), (u, v, c), g) (x := true) (y := false) rfl
  have h0 : hist a 0 b = 0 := by
    have := key 1 0 0
    simp only [one_smul, add_zero] at this
    have h2 : hist a 0 b + hist a 0 b = hist a 0 b + 0 := by rw [add_zero]; exact this.symm
    exact add_left_cancel h2
  refine ⟨fun u v => by simpa using key 1 u v, fun c u => by simpa [h0] using key c u 0⟩

open Classical in
/-- The positions along the unmarked history of the field block, read from its histories: no clock, source or
boundary mark distinguishes one from another (as `positionWorld`, with the automorphisms of the history data read on
the histories themselves). -/
noncomputable def histPositionWorld (Bearer : Type) {E : Type} (hist : ℝ → E → ℝ → E) : World where
  B := Bearer
  ι := ℝ
  X _ := ℝ
  D _ := Unit
  desc _ _ := ()
  O r p := if ∃ σ : ℝ ≃o ℝ, (∀ a b w, hist (σ a) w (σ b) = hist a w b) ∧ σ r = p then 1 else 0

theorem hist_positions_transitive {Bearer E : Type} {hist : ℝ → E → ℝ → E}
    (h : (histPositionWorld Bearer hist).SingleSubstrate) (r p : ℝ) :
    ∃ σ : ℝ ≃o ℝ, (∀ a b w, hist (σ a) w (σ b) = hist a w b) ∧ σ r = p := by
  classical
  have h1 := World.no_uncaused_difference h r (x := r) (y := p) rfl
  by_contra hno
  have h0 : ∃ σ : ℝ ≃o ℝ, (∀ a b w, hist (σ a) w (σ b) = hist a w b) ∧ σ r = r := ⟨1, fun _ _ _ => rfl, rfl⟩
  simp only [histPositionWorld, if_pos h0, if_neg hno] at h1
  exact one_ne_zero h1

theorem hist_positions_single {Bearer E : Type} {hist : ℝ → E → ℝ → E} (hB : ∃ b : Bearer, ∀ a, a = b)
    (h : ∀ r p : ℝ, ∃ σ : ℝ ≃o ℝ, (∀ a b w, hist (σ a) w (σ b) = hist a w b) ∧ σ r = p) :
    (histPositionWorld Bearer hist).SingleSubstrate := by
  classical
  refine World.singleSubstrate_iff.2 ⟨hB, fun r p q _ => ?_⟩
  simp only [histPositionWorld]
  rw [if_pos (h r p), if_pos (h r q)]

/-- **The history return of the field block.** The fields of `BlockReturn`, read on the infinite-dimensional chart
through what is recorded of it: linearity (`relationWorld`) in place of a continuous linear map, continuity of the
histories read through the continuous functionals of the block (`progressiveWorld`), and the positions read on the
histories. On each finite-dimensional block these give a `BlockReturn` (`pullbackAlg`). -/
structure FieldBR (Bearer : Type) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  hist : ℝ → E → ℝ → E
  start : ∀ a w, hist a w a = w
  junction : ∀ a b w, hist b (hist a w b) = hist a w
  cont : ∀ w (ℓ : E →L[ℝ] ℝ), Continuous fun p : ℝ × ℝ => ℓ (hist p.1 w p.2)
  linA : ∀ a b, IsLinearMap ℝ fun w => hist a w b
  single : (histPositionWorld Bearer hist).SingleSubstrate

/-- a block return is a field return -/
def _root_.QEG.PaperI.BlockReturn.toFieldBR {Bearer E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (BR : BlockReturn Bearer E) :
    FieldBR Bearer E where
  hist := BR.hist
  start := BR.start
  junction := BR.junction
  cont w ℓ := ℓ.continuous.comp (BR.cont w)
  linA a b := by
    obtain ⟨L, hL⟩ := BR.lin a b
    exact ⟨fun u v => by simp [hL], fun c u => by simp [hL]⟩
  single := hist_positions_single (World.singleSubstrate_iff.1 BR.single).1 fun r p => by
    obtain ⟨σ, hσ, e⟩ := positions_transitive BR.single r p
    exact ⟨σ, fun a b w => congrArg (fun q : Equiv.Perm E => q w) (hσ a b), e⟩

/-- a map into a finite-dimensional space through an injective linear map is continuous when every continuous
functional of the target reads it continuously -/
theorem continuous_of_functionals {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [TopologicalSpace X] (j : V →ₗ[ℝ] E) (hj : Function.Injective j)
    (f : X → V) (hf : ∀ ℓ : E →L[ℝ] ℝ, Continuous fun x => ℓ (j (f x))) : Continuous f := by
  let e : V ≃L[ℝ] LinearMap.range j := (LinearEquiv.ofInjective j hj).toContinuousLinearEquiv
  let b := Module.finBasis ℝ V
  have hc : ∀ i, Continuous fun x => b.coord i (f x) := fun i => by
    let g : StrongDual ℝ (LinearMap.range j) := (LinearMap.toContinuousLinearMap (b.coord i)).comp (e.symm : _ →L[ℝ] V)
    obtain ⟨ℓ, hℓ, -⟩ := exists_extension_norm_eq (LinearMap.range j) g
    have : ∀ x, b.coord i (f x) = ℓ (j (f x)) := fun x => by
      have h1 : (j (f x) : E) = ((e (f x) : LinearMap.range j) : E) := rfl
      rw [h1, hℓ]; simp [g]
    simp only [this]; exact hf ℓ
  have : f = fun x => b.equivFunL.symm (fun i => b.coord i (f x)) := funext fun x => by
    conv_lhs => rw [← b.equivFunL.symm_apply_apply (f x)]
    rfl
  rw [this]
  exact b.equivFunL.symm.continuous.comp (continuous_pi hc)

/-- an injective linear map of a finite-dimensional block with invariant range carries the field return to a block
return; the maps there are continuous because the block is finite-dimensional -/
theorem pullbackAlg {Bearer E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (BR : FieldBR Bearer E) (j : V →ₗ[ℝ] E)
    (hj : Function.Injective j) (hU : ∀ a b w, ∃ w', BR.hist a (j w) b = j w') :
    ∃ B' : BlockReturn Bearer V, ∀ a b w, j (B'.hist a w b) = BR.hist a (j w) b := by
  let e : V ≃L[ℝ] LinearMap.range j := (LinearEquiv.ofInjective j hj).toContinuousLinearEquiv
  have he : ∀ v, ((e v : LinearMap.range j) : E) = j v := fun v => rfl
  have hmem : ∀ a b w, BR.hist a (j w) b ∈ LinearMap.range j := fun a b w => by
    obtain ⟨w', h⟩ := hU a b w; exact ⟨w', h.symm⟩
  let hi : ℝ → V → ℝ → V := fun a w b => e.symm ⟨BR.hist a (j w) b, hmem a b w⟩
  have hji : ∀ a w b, j (hi a w b) = BR.hist a (j w) b := fun a w b => by
    rw [← he, e.apply_symm_apply]
  have inj : ∀ x y, j x = j y → x = y := fun x y h => hj h
  have h1 : ∀ a w, hi a w a = w := fun a w => inj _ _ (by rw [hji, BR.start])
  have h2 : ∀ a b w, hi b (hi a w b) = hi a w := fun a b w => funext fun c => inj _ _ (by
    rw [hji, hji, hji, BR.junction])
  have h3 : ∀ w, Continuous fun p : ℝ × ℝ => hi p.1 w p.2 := fun w =>
    continuous_of_functionals j hj _ fun ℓ => by simp only [hji]; exact BR.cont (j w) ℓ
  have hl : ∀ a b, IsLinearMap ℝ fun w => hi a w b := fun a b =>
    ⟨fun u v => inj _ _ (by rw [hji, map_add, map_add, hji, hji, (BR.linA a b).map_add]),
     fun c u => inj _ _ (by rw [hji, map_smul, map_smul, hji, (BR.linA a b).map_smul])⟩
  refine ⟨⟨hi, h1, h2, h3, fun a b => ⟨LinearMap.toContinuousLinearMap (hl a b).mk', fun w => rfl⟩, ?_⟩,
    fun a b w => hji a w b⟩
  have htr : ∀ r p : ℝ, ∃ σ ∈ (HistoryReturn.ofHistories hi h1 h2 h3).preserving, σ r = p := fun r p => by
    obtain ⟨σ, hσ, e'⟩ := hist_positions_transitive BR.single r p
    refine ⟨σ, fun a b => ?_, e'⟩
    ext w
    refine inj _ _ ?_
    simp only [HistoryReturn.ofHistories, Equiv.coe_fn_mk]
    rw [hji, hji, hσ]
  refine World.singleSubstrate_iff.2 ⟨(World.singleSubstrate_iff.1 BR.single).1, fun r p q _ => ?_⟩
  simp only [positionWorld]
  rw [if_pos (htr r p), if_pos (htr r q)]

/-- «A recorded datum either evolves along the primitive history or does not, so there is no third kind» (l. 543-545). -/
theorem static_or_history {E : Type} (hist : ℝ → E → ℝ → E) (u : E) :
    (∀ a b, hist a u b = u) ∨ ∃ a b, hist a u b ≠ u := by
  by_cases h : ∀ a b, hist a u b = u
  · exact Or.inl h
  · push_neg at h; exact Or.inr h

/-! ### the field block -/

/-- the slice `ds = 0` -/
def slice (ds : Idx n → ℝ) : Submodule ℝ (Idx n → ℝ) where
  carrier := {y | ds ⬝ᵥ y = 0}
  add_mem' := by intro a b ha hb; simp only [Set.mem_setOf_eq] at *; rw [dotProduct_add, ha, hb, add_zero]
  zero_mem' := dotProduct_zero _
  smul_mem' := by intro c a ha; simp only [Set.mem_setOf_eq] at *; rw [dotProduct_smul, ha, smul_zero]

abbrev TI (n : ℕ) := EuclideanSpace ℝ (Idx n × Idx n)
def mI (w : TI n) : Matrix (Idx n) (Idx n) ℝ := Matrix.of fun i j => w (i, j)

/-- `W_ξ`: symmetric tensors transverse to `ds` and `ξ`, traceless for `Gi = G⁻¹` -/
def polT (Gi : Matrix (Idx n) (Idx n) ℝ) (ds ξ : Idx n → ℝ) : Submodule ℝ (TI n) where
  carrier := {w | (mI w)ᵀ = mI w ∧ mI w *ᵥ (Gi *ᵥ ds) = 0 ∧ mI w *ᵥ (Gi *ᵥ ξ) = 0 ∧ trace (Gi * mI w) = 0}
  add_mem' := by
    rintro a b ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩
    have e : mI (a + b) = mI a + mI b := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · rw [transpose_add, a1, b1]
    · rw [add_mulVec, a2, b2, add_zero]
    · rw [add_mulVec, a3, b3, add_zero]
    · rw [Matrix.mul_add, trace_add, a4, b4, add_zero]
  zero_mem' := by
    have e : mI (0 : TI n) = 0 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e] <;> simp
  smul_mem' := by
    rintro c a ⟨a1, a2, a3, a4⟩
    have e : mI (c • a) = c • mI a := rfl
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e]
    · rw [transpose_smul, a1]
    · rw [smul_mulVec, a2, smul_zero]
    · rw [smul_mulVec, a3, smul_zero]
    · rw [Matrix.mul_smul, trace_smul, a4, smul_zero]

/-- A covector `ξ` transverse to `ds` that spans with it a `G`-nondegenerate plane, as in l. 2684-2685: `ξ` is
`G`-orthogonal to `ds` and `q_G(ξ) ≠ 0`. -/
def Transverse (G : Matrix (Idx n) (Idx n) ℝ) (ds ξ : Idx n → ℝ) : Prop :=
  ds ⬝ᵥ (G⁻¹ *ᵥ ξ) = 0 ∧ ξ ⬝ᵥ (G⁻¹ *ᵥ ξ) ≠ 0

/-- the character of the translations carried by the transverse covector `ξ` -/
noncomputable def chr (ξ y : Idx n → ℝ) : ℂ := Complex.exp (Complex.I * ((ξ ⬝ᵥ y : ℝ) : ℂ))

/-- `u` is the homogeneous mode `e^{iξ} ⊗ w` -/
def IsMode {ds : Idx n → ℝ} (ξ : Idx n → ℝ) (w : TI n) (u : slice ds → Idx n × Idx n → ℂ) : Prop :=
  ∀ x p, u x p = chr ξ x * ((w p : ℝ) : ℂ)

/-- the pullback of a tensor by a linear map -/
noncomputable def act (Λ : Matrix (Idx n) (Idx n) ℝ) (w : TI n) : TI n :=
  WithLp.toLp 2 fun p => (Λᵀ * mI w * Λ) p.1 p.2

/-- **The return of the field block** (Prop. «Formal content of the reflexive clause», l. 560-574; l. 2658-2674).
Definitions: `E`, `ev`, `T` are the configuration chart, its fields on the slice (complex, since the modes are
the joint eigenvectors `e^{iξ}` of the translations) and the translations; `mode` and `tt` say that the block is the
retained transverse traceless one (the text obtains it in Theorem l. 2916). Sentences of the text: `BR`, `linC`
(the return is a strongly continuous group of linear homeomorphisms of the chart, l. 571-574), `nat_T`, `nat_rot`
(naturality under the unmarked automorphisms of the stage, up to the orientation of the history, l. 683-686,
2587-2592), `real` (l. 2990-3023). -/
structure FieldReturn (Bearer : Type) (G : Matrix (Idx n) (Idx n) ℝ) (ds : Idx n → ℝ) where
  E : Type
  [ng : NormedAddCommGroup E]
  [ns : NormedSpace ℂ E]
  /-- configurations are tensor fields on the slice -/
  ev : E →ₗ[ℂ] (slice ds → Idx n × Idx n → ℂ)
  ev_inj : Function.Injective ev
  /-- translations along the slice -/
  T : slice ds → E → E
  ev_T : ∀ y u x, ev (T y u) x = ev u (x + y)
  /-- the block contains its homogeneous modes -/
  mode : ∀ ξ, Transverse G ds ξ → ∀ w ∈ polT G⁻¹ ds ξ, ∃ u, IsMode ξ w (ev u)
  /-- and nothing else at each covector: the amplitude of a mode of the block is transverse and traceless -/
  tt : ∀ ξ, Transverse G ds ξ → ∀ (w : TI n) u, IsMode ξ w (ev u) → w ∈ polT G⁻¹ ds ξ
  /-- the history return of the block as a whole -/
  BR : FieldBR Bearer E
  linC : ∀ a b (c : ℂ) u, BR.hist a (c • u) b = c • BR.hist a u b
  /-- natural under the translations, up to orientation -/
  nat_T : ∀ y, (∀ a b u, BR.hist a (T y u) b = T y (BR.hist a u b)) ∨
    ∀ a b u, BR.hist a (T y u) b = T y (BR.hist b u a)
  /-- The return acts on the real polarization block `W_ξ`. Complex amplitudes are `W_ξ ⊗ ℝ²`, which «contains
  `W_ξ` twice, whereas the carrier block contains it once», and a phase `e^{iωs}` «moves the configuration by no
  automorphism of `W_ξ`» (l. 3014-3023). Without this sentence a phase would be a return in every dimension. -/
  real : ∀ ξ, Transverse G ds ξ → ∀ (w : TI n) u, IsMode ξ w (ev u) → ∀ a b p,
    (ev (BR.hist a u b) 0 p).im = 0
  /-- natural on `W_ξ` under the isometries that fix `ds` and `ξ`, up to orientation -/
  nat_rot : ∀ ξ, Transverse G ds ξ → ∀ Λ : Matrix (Idx n) (Idx n) ℝ, Λᵀ * G * Λ = G → Λᵀ *ᵥ ds = ds →
    Λᵀ *ᵥ ξ = ξ →
    (∀ a b w u w₁ u', IsMode ξ w (ev u) → IsMode ξ (act Λ w) (ev u') → IsMode ξ w₁ (ev (BR.hist a u b)) →
      IsMode ξ (act Λ w₁) (ev (BR.hist a u' b))) ∨
    ∀ a b w u w₁ u', IsMode ξ w (ev u) → IsMode ξ (act Λ w) (ev u') → IsMode ξ w₁ (ev (BR.hist b u a)) →
      IsMode ξ (act Λ w₁) (ev (BR.hist a u' b))

attribute [local instance] FieldReturn.ng FieldReturn.ns
namespace FieldReturn
variable {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ} (R : FieldReturn Bearer G ds)

theorem commT (y : slice ds) (a b : ℝ) (u : R.E) : R.BR.hist a (R.T y u) b = R.T y (R.BR.hist a u b) := by
  let h : slice ds := (1 / 2 : ℝ) • y
  have hh : h + h = y := by simp only [h, ← add_smul]; norm_num
  have e : ∀ v, R.T y v = R.T h (R.T h v) := fun v => R.ev_inj (funext fun x => by
    rw [R.ev_T, R.ev_T, R.ev_T, add_assoc, hh])
  rw [e, e]
  rcases R.nat_T h with h1 | h1 <;> rw [h1, h1]

/-- **l. 2671-2674**: the return carries a mode of covector `ξ` to a mode of covector `ξ` -/
theorem mode_ret (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ) (w : TI n) (u : R.E) (hu : IsMode ξ w (R.ev u))
    (a b : ℝ) : ∃ w' ∈ polT G⁻¹ ds ξ, IsMode ξ w' (R.ev (R.BR.hist a u b)) := by
  have hT : ∀ y : slice ds, R.T y u = chr ξ y • u := fun y => R.ev_inj (funext fun x => funext fun p => by
    rw [R.ev_T, map_smul, Pi.smul_apply, Pi.smul_apply, hu, hu, smul_eq_mul, ← mul_assoc]
    congr 1
    simp only [chr, ← Complex.exp_add, Submodule.coe_add, dotProduct_add]
    congr 1; push_cast; ring)
  have hm : IsMode ξ (WithLp.toLp 2 fun p => (R.ev (R.BR.hist a u b) 0 p).re) (R.ev (R.BR.hist a u b)) := by
    intro y p
    have h1 := R.commT y a b u
    rw [hT, R.linC] at h1
    have h2 := congrFun (congrFun (congrArg R.ev h1) 0) p
    rw [R.ev_T, map_smul, Pi.smul_apply, Pi.smul_apply, zero_add, smul_eq_mul] at h2
    rw [← h2]; congr 1
    exact Complex.ext (by simp) (by simpa using R.real ξ hξ w u hu a b p)
  exact ⟨_, R.tt ξ hξ _ _ hm, hm⟩

/-- **The return of `W_ξ`**, obtained from that of the field block -/
theorem block (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ) :
    ∃ B : BlockReturn Bearer (polT G⁻¹ ds ξ), ∀ a b (w : polT G⁻¹ ds ξ) u, IsMode ξ w (R.ev u) →
      IsMode ξ (B.hist a w b) (R.ev (R.BR.hist a u b)) := by
  choose m hm using fun w : polT G⁻¹ ds ξ => R.mode ξ hξ w w.2
  have huniq : ∀ {u v : R.E} {w : TI n}, IsMode ξ w (R.ev u) → IsMode ξ w (R.ev v) → u = v := fun h1 h2 =>
    R.ev_inj (funext fun x => funext fun p => by rw [h1, h2])
  let j : polT G⁻¹ ds ξ →ₗ[ℝ] R.E :=
    { toFun := m
      map_add' := fun a b => huniq (hm _) fun x p => by
        rw [map_add, Pi.add_apply, Pi.add_apply, hm, hm]; simp [mul_add]
      map_smul' := fun c a => huniq (hm _) fun x p => by
        rw [show (RingHom.id ℝ) c • m a = (c : ℂ) • m a from (Complex.coe_smul c (m a)).symm, map_smul,
          Pi.smul_apply, Pi.smul_apply, hm]
        simp; ring }
  have hj : Function.Injective j := fun a b hab => by
    refine Subtype.ext (PiLp.ext fun p => ?_)
    have h1 := hm a 0 p
    have h2 := hm b 0 p
    rw [show m a = m b from hab, h2] at h1
    simpa [chr] using h1.symm
  obtain ⟨B, hB⟩ := pullbackAlg R.BR j hj fun a b w => by
    obtain ⟨w', hw', h⟩ := R.mode_ret ξ hξ w (m w) (hm w) a b
    exact ⟨⟨w', hw'⟩, huniq h (hm ⟨w', hw'⟩)⟩
  refine ⟨B, fun a b w u hu => ?_⟩
  rw [huniq hu (hm w), show R.BR.hist a (m w) b = m (B.hist a w b) from (hB a b w).symm]
  exact hm _
end FieldReturn

theorem mode_uniq {ds ξ : Idx n → ℝ} {w w' : TI n} {u : slice ds → Idx n × Idx n → ℂ} (h : IsMode ξ w u)
    (h' : IsMode ξ w' u) : w = w' := by
  ext p
  have := h 0 p
  rw [h' 0 p] at this
  simpa [chr] using this.symm

/-- the return of `W_ξ`, with its naturality -/
theorem FieldReturn.block_nat {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ}
    (R : FieldReturn Bearer G ds) (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ) :
    ∃ B : BlockReturn Bearer (polT G⁻¹ ds ξ), (∀ a b (w : polT G⁻¹ ds ξ) u, IsMode ξ w (R.ev u) →
      IsMode ξ (B.hist a w b) (R.ev (R.BR.hist a u b))) ∧
      ∀ Λ : Matrix (Idx n) (Idx n) ℝ, Λᵀ * G * Λ = G → Λᵀ *ᵥ ds = ds →
      Λᵀ *ᵥ ξ = ξ →
      (∀ a b (w w' : polT G⁻¹ ds ξ), (w' : TI n) = act Λ w → (B.hist a w' b : TI n) = act Λ (B.hist a w b)) ∨
      ∀ a b (w w' : polT G⁻¹ ds ξ), (w' : TI n) = act Λ w → (B.hist a w' b : TI n) = act Λ (B.hist b w a) := by
  obtain ⟨B, hB⟩ := R.block ξ hξ
  refine ⟨B, hB, fun Λ h1 h2 h3 => ?_⟩
  rcases R.nat_rot ξ hξ Λ h1 h2 h3 with h | h
  · left; intro a b w w' hw
    obtain ⟨u, hu⟩ := R.mode ξ hξ w w.2
    obtain ⟨u', hu'⟩ := R.mode ξ hξ w' w'.2
    exact mode_uniq (hB a b w' u' hu') (h a b w u _ u' hu (hw ▸ hu') (hB a b w u hu))
  · right; intro a b w w' hw
    obtain ⟨u, hu⟩ := R.mode ξ hξ w w.2
    obtain ⟨u', hu'⟩ := R.mode ξ hξ w' w'.2
    exact mode_uniq (hB a b w' u' hu') (h a b w u _ u' hu (hw ▸ hu') (hB b a w u hu))

namespace FieldReturn
variable {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ} (R : FieldReturn Bearer G ds)

/-- **The return of the mode block `W_ξ`** (l. 2671-2674): the restriction of the return of the field block. -/
noncomputable def retBlock (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ) : BlockReturn Bearer (polT G⁻¹ ds ξ) :=
  (R.block_nat ξ hξ).choose

theorem retBlock_nat (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ) :
    ∀ Λ : Matrix (Idx n) (Idx n) ℝ, Λᵀ * G * Λ = G → Λᵀ *ᵥ ds = ds →
      Λᵀ *ᵥ ξ = ξ →
      (∀ a b (w w' : polT G⁻¹ ds ξ), (w' : TI n) = act Λ w → ((R.retBlock ξ hξ).hist a w' b : TI n) = act Λ ((R.retBlock ξ hξ).hist a w b)) ∨
      ∀ a b (w w' : polT G⁻¹ ds ξ), (w' : TI n) = act Λ w → ((R.retBlock ξ hξ).hist a w' b : TI n) = act Λ ((R.retBlock ξ hξ).hist b w a) :=
  (R.block_nat ξ hξ).choose_spec.2

/-- `retBlock` is the restriction of the return of the field block to the modes of covector `ξ`. -/
theorem retBlock_mode (ξ : Idx n → ℝ) (hξ : Transverse G ds ξ) : ∀ a b (w : polT G⁻¹ ds ξ) u, IsMode ξ w (R.ev u) →
    IsMode ξ ((R.retBlock ξ hξ).hist a w b) (R.ev (R.BR.hist a u b)) :=
  (R.block_nat ξ hξ).choose_spec.1

/-- `BR` is the return `D` of `W_ξ` read through the parametrization `j` of a subspace of tensors. -/
def ReadsIn {G : Matrix (Idx n) (Idx n) ℝ} {ds ξ : Idx n → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D : BlockReturn Bearer (polT G⁻¹ ds ξ)) (j : V → TI n) (BR : BlockReturn Bearer V) : Prop :=
  ∀ a b v (p : polT G⁻¹ ds ξ), (p : TI n) = j v → (D.hist a p b : TI n) = j (BR.hist a v b)

end FieldReturn

/-! ### frames -/
open Hist Block PrimitiveRealization FieldReturn

section gen
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- the rotation of the plane `a, b` -/
noncomputable def rot (a b : ι) (θ : ℝ) : Matrix ι ι ℝ :=
  1 + (Real.cos θ - 1) • (single a a 1 + single b b 1) + Real.sin θ • (single b a 1 - single a b 1)

theorem mul_rot (a b : ι) (hab : a ≠ b) (θ : ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    (M * rot a b θ) i j = if j = a then Real.cos θ * M i a + Real.sin θ * M i b else
      if j = b then -Real.sin θ * M i a + Real.cos θ * M i b else M i j := by
  have hba := hab.symm
  have e : ∀ c d, (M * single c d (1 : ℝ)) i j = if j = d then M i c else 0 := fun c d => by
    simp only [Matrix.mul_apply, single_apply]
    by_cases h : j = d
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [rot, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, e, smul_eq_mul]
  by_cases h1 : j = a
  · subst h1; simp [hab]; ring
  · by_cases h2 : j = b
    · subst h2; simp [h1]; ring
    · simp [h1, h2]

theorem rotT_mul (a b : ι) (hab : a ≠ b) (θ : ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    ((rot a b θ)ᵀ * M) i j = if i = a then Real.cos θ * M a j + Real.sin θ * M b j else
      if i = b then -Real.sin θ * M a j + Real.cos θ * M b j else M i j := by
  have := mul_rot a b hab θ Mᵀ j i
  rw [← transpose_apply (Mᵀ * _), transpose_mul, transpose_transpose] at this
  simpa using this

theorem rot_add (a b : ι) (hab : a ≠ b) (θ φ : ℝ) : rot a b θ * rot a b φ = rot a b (θ + φ) := by
  have hba := hab.symm
  ext i j
  have e := mul_rot a b hab (θ + φ) 1 i j
  rw [Matrix.one_mul] at e
  have f := fun j => mul_rot a b hab θ 1 i j
  simp only [Matrix.one_mul] at f
  rw [e, mul_rot a b hab, f, f, f, Real.cos_add, Real.sin_add]
  simp only [hba, if_true, if_false]
  split_ifs <;> ring

theorem rot_iso (a b : ι) (hab : a ≠ b) (θ : ℝ) (σ : ι → ℝ) (h : σ a = σ b) :
    (rot a b θ)ᵀ * diagonal σ * rot a b θ = diagonal σ := by
  have hba := hab.symm
  have hc := Real.sin_sq_add_cos_sq θ
  ext i j
  rw [Matrix.mul_assoc, rotT_mul a b hab, mul_rot a b hab, mul_rot a b hab, mul_rot a b hab]
  simp only [diagonal_apply]
  by_cases i1 : i = a
  · subst i1
    by_cases j1 : j = i
    · subst j1; simp [hab, hba]; rw [← h]; linear_combination (σ j) * hc
    · by_cases j2 : j = b
      · subst j2; simp [hab, hba, h]; ring
      · simp [j1, j2, Ne.symm j1, Ne.symm j2]
  · by_cases i2 : i = b
    · subst i2
      by_cases j1 : j = a
      · subst j1; simp [hab, hba, h]; ring
      · by_cases j2 : j = i
        · subst j2; simp [hab, hba, h]; linear_combination (σ j) * hc
        · simp [i1, j1, j2, Ne.symm j1, Ne.symm j2]
    · by_cases j1 : j = a
      · subst j1; simp [i1, i2]
      · by_cases j2 : j = b
        · subst j2; simp [i1, i2, j1]
        · simp [i1, i2, j1, j2]

theorem quarter (a b : ι) (hab : a ≠ b) (P : Matrix ι ι ℝ) (hs : Pᵀ = P)
    (h : (rot a b (Real.pi / 2))ᵀ * P * rot a b (Real.pi / 2) = -P) :
    (∀ i j, i ≠ a → i ≠ b → j ≠ a → j ≠ b → P i j = 0) ∧ (∀ i, i ≠ a → i ≠ b → P i a = 0 ∧ P i b = 0) ∧
      P b b = -P a a ∧ ∀ i j, P j i = P i j := by
  have hba := hab.symm
  have sy : ∀ i j, P j i = P i j := fun i j => congrFun (congrFun hs i) j
  have e : ∀ i j, _ = -P i j := fun i j => congrFun (congrFun h i) j
  simp only [Matrix.mul_assoc, rotT_mul _ _ hab, mul_rot _ _ hab, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
    one_mul, zero_add, add_zero, neg_mul] at e
  refine ⟨fun i j a1 a2 a3 a4 => ?_, fun i a1 a2 => ?_, ?_, sy⟩
  · have := e i j; simp only [a1, a2, a3, a4, if_false] at this; linarith
  · have h1 := e i a; have h2 := e i b
    simp only [a1, a2, hba, if_false, if_true] at h1 h2; constructor <;> linarith
  · have := e a a; simpa using this
end gen

theorem rot_kv (A B : Fin n) (hAB : A ≠ B) (θ x y : ℝ) :
    (rot (.inr A) (.inr B) θ : Matrix (Idx n) (Idx n) ℝ)ᵀ *ᵥ kv x y = kv x y := by
  have hab : (Sum.inr A : Idx n) ≠ .inr B := fun h => hAB (Sum.inr_injective h)
  simp only [rot, transpose_add, transpose_smul, transpose_sub, transpose_one, transpose_single, add_mulVec,
    sub_mulVec, smul_mulVec, one_mulVec]
  funext i
  simp [mulVec, dotProduct, single_apply, kv]

theorem rot_polM (A B : Fin n) (hAB : A ≠ B) (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rot (.inr A) (.inr B) (-(θ / 2)) : Matrix (Idx n) (Idx n) ℝ)ᵀ * polM A B (v 0) (v 1) * rot (.inr A) (.inr B) (-(θ / 2)) =
      polM A B (rotW θ v 0) (rotW θ v 1) := by
  have hab : (Sum.inr A : Idx n) ≠ .inr B := fun h => hAB (Sum.inr_injective h)
  have hba := hab.symm
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul']; congr 1; ring
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  rw [(rotW_apply θ v).1, (rotW_apply θ v).2, hc, hs]
  ext i j
  rw [Matrix.mul_assoc, rotT_mul _ _ hab, mul_rot _ _ hab, mul_rot _ _ hab, mul_rot _ _ hab, Real.cos_neg, Real.sin_neg]
  simp only [polM, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
  by_cases i1 : i = .inr A <;> by_cases i2 : i = .inr B <;> by_cases j1 : j = .inr A <;> by_cases j2 : j = .inr B <;>
    simp_all [eq_comm] <;> ring

/-- a symmetric tensor reversed by the quarter turn of `A, B` lies in the helicity plane -/
theorem plane_eq (A B : Fin n) (hAB : A ≠ B) (P : Matrix (Idx n) (Idx n) ℝ) (hs : Pᵀ = P)
    (h : (rot (.inr A) (.inr B) (Real.pi / 2) : Matrix (Idx n) (Idx n) ℝ)ᵀ * P * rot (.inr A) (.inr B) (Real.pi / 2) = -P) :
    P = polM A B (P (.inr A) (.inr A)) (P (.inr A) (.inr B)) := by
  have hab : (Sum.inr A : Idx n) ≠ .inr B := fun h => hAB (Sum.inr_injective h)
  have hba := hab.symm
  obtain ⟨z, zA, hBB, sy⟩ := quarter _ _ hab P hs h
  have key : ∀ i j, P i j = P (.inr A) (.inr A) * ((if Sum.inr A = i ∧ Sum.inr A = j then 1 else 0) - if Sum.inr B = i ∧ Sum.inr B = j then 1 else 0) +
      P (.inr A) (.inr B) * ((if Sum.inr A = i ∧ Sum.inr B = j then 1 else 0) + if Sum.inr B = i ∧ Sum.inr A = j then 1 else 0) := by
    clear h hs
    generalize (Sum.inr A : Idx n) = a at *
    generalize (Sum.inr B : Idx n) = b at *
    intro i j
    by_cases i1 : i = a
    · subst i1
      by_cases j1 : j = i
      · subst j1; simp [hab, hba]
      · by_cases j2 : j = b
        · subst j2; simp [hab, hba]
        · rw [sy j i, (zA j j1 j2).1]; simp [hba, Ne.symm j1, Ne.symm j2]
    · by_cases i2 : i = b
      · subst i2
        by_cases j1 : j = a
        · subst j1; simp [hab, hba, sy j i]
        · by_cases j2 : j = i
          · subst j2; simp [hab, hba, hBB]
          · rw [sy j i, (zA j j1 j2).2]; simp [hab, Ne.symm j1, Ne.symm j2]
      · by_cases j1 : j = a
        · subst j1; rw [(zA i i1 i2).1]; simp [Ne.symm i1, Ne.symm i2]
        · by_cases j2 : j = b
          · subst j2; rw [(zA i i1 i2).2]; simp [Ne.symm i1, Ne.symm i2]
          · rw [z i j i1 i2 j1 j2]; simp [Ne.symm i1, Ne.symm i2]
  ext i j
  rw [key i j]
  simp only [polM, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]

/-- an adapted sign frame, the fields `F … hξ` of `ReturnData` and `TTReturnData` -/
structure Frame (G : Matrix (Idx n) (Idx n) ℝ) (ds ξ : Idx n → ℝ) where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * G * F = diagonal σ
  s0 : ℝ
  t0 : ℝ
  hds : ds = Finvᵀ *ᵥ kv s0 0
  hξ : ξ = Finvᵀ *ᵥ kv 0 t0

namespace Frame
variable {G : Matrix (Idx n) (Idx n) ℝ} {ds ξ : Idx n → ℝ} (f : Frame G ds ξ)

theorem inv' : f.F * f.Finv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 f.F_inv

/-- a tensor of the frame -/
noncomputable def lift : Matrix (Idx n) (Idx n) ℝ →ₗ[ℝ] TI n where
  toFun P := WithLp.toLp 2 fun p => (f.Finvᵀ * P * f.Finv) p.1 p.2
  map_add' P Q := by ext p; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c P := by ext p; simp

theorem mI_lift (P : Matrix (Idx n) (Idx n) ℝ) : mI (f.lift P) = f.Finvᵀ * P * f.Finv := rfl

theorem back (P : Matrix (Idx n) (Idx n) ℝ) : f.Fᵀ * mI (f.lift P) * f.F = P := by
  rw [mI_lift]
  calc f.Fᵀ * (f.Finvᵀ * P * f.Finv) * f.F = (f.Finv * f.F)ᵀ * P * (f.Finv * f.F) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = P := by rw [f.F_inv]; simp

theorem lift_back (w : TI n) : f.lift (f.Fᵀ * mI w * f.F) = w := by
  have : mI (f.lift (f.Fᵀ * mI w * f.F)) = mI w := by
    rw [mI_lift]
    calc f.Finvᵀ * (f.Fᵀ * mI w * f.F) * f.Finv = (f.F * f.Finv)ᵀ * mI w * (f.F * f.Finv) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = mI w := by rw [f.inv']; simp
  ext p; exact congrFun (congrFun this p.1) p.2

theorem lift_inj : Function.Injective f.lift := fun P Q h => by rw [← f.back P, h, f.back]

/-- a linear map of the frame, in the chart -/
noncomputable def con (Q : Matrix (Idx n) (Idx n) ℝ) := f.F * Q * f.Finv

theorem act_lift (Q P : Matrix (Idx n) (Idx n) ℝ) : act (f.con Q) (f.lift P) = f.lift (Qᵀ * P * Q) := by
  have : (f.con Q)ᵀ * mI (f.lift P) * f.con Q = f.Finvᵀ * (Qᵀ * P * Q) * f.Finv := by
    rw [mI_lift, con, transpose_mul, transpose_mul]
    calc f.Finvᵀ * (Qᵀ * f.Fᵀ) * (f.Finvᵀ * P * f.Finv) * (f.F * Q * f.Finv) =
        f.Finvᵀ * Qᵀ * (f.Finv * f.F)ᵀ * P * (f.Finv * f.F) * Q * f.Finv := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [f.F_inv]; simp [Matrix.mul_assoc]
  ext p; exact congrFun (congrFun this p.1) p.2

theorem G_eq : G = f.Finvᵀ * diagonal f.σ * f.Finv := by
  rw [← f.frame]
  calc G = (f.F * f.Finv)ᵀ * G * (f.F * f.Finv) := by rw [f.inv']; simp
    _ = _ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]

theorem con_iso (Q : Matrix (Idx n) (Idx n) ℝ) (hQ : Qᵀ * diagonal f.σ * Q = diagonal f.σ) :
    (f.con Q)ᵀ * G * f.con Q = G := by
  calc (f.con Q)ᵀ * G * f.con Q = f.Finvᵀ * (Qᵀ * (f.Fᵀ * G * f.F) * Q) * f.Finv := by
        rw [con, transpose_mul, transpose_mul]; simp only [Matrix.mul_assoc]
    _ = G := by rw [f.frame, hQ]; exact f.G_eq.symm

theorem con_fix (Q : Matrix (Idx n) (Idx n) ℝ) (x : Idx n → ℝ) (hQ : Qᵀ *ᵥ x = x) :
    (f.con Q)ᵀ *ᵥ (f.Finvᵀ *ᵥ x) = f.Finvᵀ *ᵥ x := by
  rw [mulVec_mulVec, con, transpose_mul, transpose_mul]
  calc (f.Finvᵀ * (Qᵀ * f.Fᵀ) * f.Finvᵀ) *ᵥ x = (f.Finvᵀ * Qᵀ * (f.Finv * f.F)ᵀ) *ᵥ x := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = f.Finvᵀ *ᵥ (Qᵀ *ᵥ x) := by rw [f.F_inv]; simp [mulVec_mulVec]
    _ = _ := by rw [hQ]

theorem Ginv_kv (x : Idx n → ℝ) : G⁻¹ *ᵥ (f.Finvᵀ *ᵥ x) = f.F *ᵥ (diagonal f.σ *ᵥ x) := by
  rw [frame_inv G f.F f.Finv f.F_inv f.σ f.σ_sign f.frame, mulVec_mulVec, mulVec_mulVec]
  congr 1
  calc f.F * diagonal f.σ * f.Fᵀ * f.Finvᵀ = f.F * diagonal f.σ * (f.Finv * f.F)ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [f.F_inv]; simp

theorem lift_mulVec (P : Matrix (Idx n) (Idx n) ℝ) (x : Idx n → ℝ) :
    mI (f.lift P) *ᵥ (f.F *ᵥ x) = f.Finvᵀ *ᵥ (P *ᵥ x) := by
  rw [mI_lift, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, f.F_inv, Matrix.mul_one]

/-- `W_ξ` in the frame -/
theorem lift_mem (P : Matrix (Idx n) (Idx n) ℝ) : f.lift P ∈ polT G⁻¹ ds ξ ↔ Pᵀ = P ∧
    P *ᵥ (diagonal f.σ *ᵥ kv f.s0 0) = 0 ∧ P *ᵥ (diagonal f.σ *ᵥ kv 0 f.t0) = 0 ∧ trace (diagonal f.σ * P) = 0 := by
  have hz : ∀ x : Idx n → ℝ, f.Finvᵀ *ᵥ x = 0 ↔ x = 0 := fun x => by
    refine ⟨fun h => ?_, fun h => by rw [h, mulVec_zero]⟩
    have := congrArg (fun z => f.Fᵀ *ᵥ z) h
    simpa [mulVec_mulVec, ← transpose_mul, f.F_inv] using this
  have h1 : mI (f.lift P) *ᵥ (G⁻¹ *ᵥ ds) = f.Finvᵀ *ᵥ (P *ᵥ (diagonal f.σ *ᵥ kv f.s0 0)) := by
    rw [← f.lift_mulVec, ← f.Ginv_kv]; exact congrArg (fun x => mI (f.lift P) *ᵥ (G⁻¹ *ᵥ x)) f.hds
  have h2 : mI (f.lift P) *ᵥ (G⁻¹ *ᵥ ξ) = f.Finvᵀ *ᵥ (P *ᵥ (diagonal f.σ *ᵥ kv 0 f.t0)) := by
    rw [← f.lift_mulVec, ← f.Ginv_kv]; exact congrArg (fun x => mI (f.lift P) *ᵥ (G⁻¹ *ᵥ x)) f.hξ
  have h3 : trace (G⁻¹ * mI (f.lift P)) = trace (diagonal f.σ * P) := by
    rw [frame_inv G f.F f.Finv f.F_inv f.σ f.σ_sign f.frame, mI_lift, Matrix.mul_assoc f.F, Matrix.mul_assoc f.F, trace_mul_comm]
    congr 1
    calc diagonal f.σ * f.Fᵀ * (f.Finvᵀ * P * f.Finv) * f.F = diagonal f.σ * (f.Finv * f.F)ᵀ * P * (f.Finv * f.F) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [f.F_inv]; simp
  have h4 : (mI (f.lift P))ᵀ = mI (f.lift P) ↔ Pᵀ = P := by
    have ht : (mI (f.lift P))ᵀ = mI (f.lift Pᵀ) := by
      rw [mI_lift, mI_lift, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [ht]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    rw [← f.back Pᵀ, h, f.back]
  show ((mI (f.lift P))ᵀ = _ ∧ _ ∧ _ ∧ _) ↔ _
  rw [h1, h2, h3, h4, hz, hz]
end Frame

noncomputable def polL (A B : Fin n) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Matrix (Idx n) (Idx n) ℝ where
  toFun v := polM A B (v 0) (v 1)
  map_add' v w := by simp only [polM, PiLp.add_apply, add_smul]; abel
  map_smul' c v := by simp only [polM, PiLp.smul_apply, smul_add, smul_smul, smul_eq_mul, RingHom.id_apply]
noncomputable def ttL (n : ℕ) : ttS n →ₗ[ℝ] Matrix (Idx n) (Idx n) ℝ where
  toFun v := polH (toM (v : TE n))
  map_add' v w := polH_add _ _
  map_smul' c v := by
    show polH (c • toM (v : TE n)) = c • polH (toM (v : TE n))
    simp [polH, fromBlocks_smul]

set_option maxHeartbeats 1600000 in
/-- **The return of the helicity plane `A, B`**, the fields `BR` and `nat_R` of `ReturnData`. -/
theorem FieldReturn.plane {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ}
    (R : FieldReturn Bearer G ds) {ξ : Idx n → ℝ} (hξ : Transverse G ds ξ) (f : Frame G ds ξ)
    (A B : Fin n) (hAB : A ≠ B) (hσ : f.σ (.inr A) = f.σ (.inr B)) :
    ∃ BR : BlockReturn Bearer (EuclideanSpace ℝ (Fin 2)),
      (∀ θ, (∀ a b w, BR.hist a (rotW θ w) b = rotW θ (BR.hist a w b)) ∨
        ∀ a b w, BR.hist a (rotW θ w) b = rotW θ (BR.hist b w a)) ∧
      ReadsIn (R.retBlock ξ hξ) (fun v => f.lift (polL A B v)) BR := by
  have hD := R.retBlock_nat ξ hξ
  generalize R.retBlock ξ hξ = D at hD ⊢
  have hab : (Sum.inr A : Idx n) ≠ .inr B := fun h => hAB (Sum.inr_injective h)
  have hsq : (f.σ (.inr B)) ^ 2 = 1 := by rcases f.σ_sign (.inr B) with h | h <;> rw [h] <;> norm_num
  have hmem : ∀ p q, f.lift (polM A B p q) ∈ polT G⁻¹ ds ξ := fun p q => (f.lift_mem _).2
    ⟨polM_symm A B p q, polM_kills A B f.σ p q _ _, polM_kills A B f.σ p q _ _,
      (polM_traces A B hAB f.σ _ hσ rfl hsq p q).2⟩
  let j : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] polT G⁻¹ ds ξ :=
    (f.lift ∘ₗ polL A B).codRestrict _ fun v => hmem _ _
  have hj : Function.Injective j := fun v w h => by
    have h1 := f.lift_inj (congrArg Subtype.val h)
    change polM A B (v 0) (v 1) = polM A B (w 0) (w 1) at h1
    have a1 := congrFun (congrFun h1 (.inr A)) (.inr A)
    have a2 := congrFun (congrFun h1 (.inr A)) (.inr B)
    simp [polM, hab, hab.symm] at a1 a2
    ext i; fin_cases i <;> assumption
  have stab := fun θ => hD (f.con (rot (.inr A) (.inr B) θ)) (f.con_iso _ (rot_iso _ _ hab θ f.σ hσ))
    ((congrArg (fun x => (f.con (rot (.inr A) (.inr B) θ))ᵀ *ᵥ x) f.hds).trans
      ((f.con_fix _ _ (rot_kv A B hAB θ _ _)).trans f.hds.symm))
    ((congrArg (fun x => (f.con (rot (.inr A) (.inr B) θ))ᵀ *ᵥ x) f.hξ).trans
      ((f.con_fix _ _ (rot_kv A B hAB θ _ _)).trans f.hξ.symm))
  have hrj : ∀ θ v, (j (rotW θ v) : TI n) = act (f.con (rot (.inr A) (.inr B) (-(θ / 2)))) (j v) := fun θ v => by
    show f.lift (polM A B (rotW θ v 0) (rotW θ v 1)) = act _ (f.lift (polM A B (v 0) (v 1)))
    rw [f.act_lift, rot_polM A B hAB]
  have hpm : ∀ v, rotW Real.pi v = -v := fun v => by
    ext i; fin_cases i <;> simp [(rotW_apply _ v).1, (rotW_apply _ v).2]
  have hhalf : ∀ v, rotW (Real.pi / 2) (rotW (Real.pi / 2) v) = rotW Real.pi v := fun v => by
    rw [hpm]; ext i; fin_cases i <;> simp [(rotW_apply _ _).1, (rotW_apply _ _).2]
  let q : ℝ := -(Real.pi / 2 / 2)
  have hqq : rot (.inr A) (.inr B) q * rot (.inr A) (.inr B) q = (rot (.inr A) (.inr B) (-(Real.pi / 2)) : Matrix (Idx n) (Idx n) ℝ) := by
    rw [rot_add _ _ hab]; congr 1; simp only [q]; ring
  have hcc : ∀ w, act (f.con (rot (.inr A) (.inr B) q)) (act (f.con (rot (.inr A) (.inr B) q)) w) =
      act (f.con (rot (.inr A) (.inr B) (-(Real.pi / 2)))) w := fun w => by
    rw [← f.lift_back w, f.act_lift, f.act_lift, f.act_lift, ← hqq, transpose_mul]; simp only [Matrix.mul_assoc]
  have key : ∀ a b v, ∃ v', D.hist a (j v) b = j v' := by
    intro a b v
    have hcomm : (D.hist a (j (rotW Real.pi v)) b : TI n) =
        act (f.con (rot (.inr A) (.inr B) (-(Real.pi / 2)))) (D.hist a (j v) b) := by
      rw [← hhalf, ← hcc]
      rcases stab q with h | h
      · rw [h a b _ _ (hrj (Real.pi / 2) _), h a b _ _ (hrj (Real.pi / 2) _)]
      · rw [h a b _ _ (hrj (Real.pi / 2) _), h b a _ _ (hrj (Real.pi / 2) _)]
    obtain ⟨L, hL⟩ := D.lin a b
    rw [hpm, map_neg, hL, map_neg, ← hL] at hcomm
    set w := D.hist a (j v) b
    set P := f.Fᵀ * mI (w : TI n) * f.F with hP
    have hw : f.lift P = w := f.lift_back w
    have hsym : Pᵀ = P := ((f.lift_mem P).1 (hw ▸ w.2)).1
    rw [← hw, f.act_lift] at hcomm
    have h1 : (rot (.inr A) (.inr B) (-(Real.pi / 2)) : Matrix (Idx n) (Idx n) ℝ)ᵀ * P * rot (.inr A) (.inr B) (-(Real.pi / 2)) = -P := by
      refine f.lift_inj ?_
      rw [← hcomm, map_neg, hw]; rfl
    have h2 : (rot (.inr A) (.inr B) (Real.pi / 2) : Matrix (Idx n) (Idx n) ℝ)ᵀ * P * rot (.inr A) (.inr B) (Real.pi / 2) = -P := by
      have hr0 : rot (.inr A) (.inr B) (-(Real.pi / 2)) * rot (.inr A) (.inr B) (Real.pi / 2) = (1 : Matrix (Idx n) (Idx n) ℝ) := by
        rw [rot_add _ _ hab, neg_add_cancel]; simp [rot]
      have h3 := congrArg (fun X => (rot (.inr A) (.inr B) (Real.pi / 2))ᵀ * X * rot (.inr A) (.inr B) (Real.pi / 2)) h1
      have h4 : (rot (.inr A) (.inr B) (Real.pi / 2) : Matrix (Idx n) (Idx n) ℝ)ᵀ * ((rot (.inr A) (.inr B) (-(Real.pi / 2)))ᵀ * P * rot (.inr A) (.inr B) (-(Real.pi / 2))) * rot (.inr A) (.inr B) (Real.pi / 2) = P := by
        calc _ = (rot (.inr A) (.inr B) (-(Real.pi / 2)) * rot (.inr A) (.inr B) (Real.pi / 2))ᵀ * P * (rot (.inr A) (.inr B) (-(Real.pi / 2)) * rot (.inr A) (.inr B) (Real.pi / 2)) := by
              rw [transpose_mul]; simp only [Matrix.mul_assoc]
          _ = P := by rw [hr0]; simp
      simp only [h4, Matrix.mul_neg, Matrix.neg_mul] at h3
      rw [← neg_eq_iff_eq_neg.mpr h3]
    refine ⟨WithLp.toLp 2 ![P (.inr A) (.inr A), P (.inr A) (.inr B)], Subtype.ext ?_⟩
    rw [← hw]; exact congrArg f.lift (plane_eq A B hAB P hsym h2)
  obtain ⟨BR, hBR⟩ := pullback D j hj key
  refine ⟨BR, fun θ => ?_, fun a b v p hp => by
    rw [show p = j v from Subtype.ext hp, ← hBR]; rfl⟩
  rcases stab (-(θ / 2)) with h | h
  · left; intro a b w
    refine hj (Subtype.ext ?_)
    rw [hBR, h a b _ _ (hrj θ w), hrj, hBR]
  · right; intro a b w
    refine hj (Subtype.ext ?_)
    rw [hBR, h a b _ _ (hrj θ w), hrj, hBR]

set_option maxHeartbeats 1600000 in
/-- **The return of the TT block**, the fields `BR` and `nat_R` of `TTReturnData`, once the transverse signs agree. -/
theorem FieldReturn.ttBlock {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ}
    (R : FieldReturn Bearer G ds) {ξ : Idx n → ℝ} (hξ : Transverse G ds ξ) (f : Frame G ds ξ)
    (s : ℝ) (hs : s ^ 2 = 1) (hσ : ∀ i, f.σ (.inr i) = s) (hs0 : f.s0 ≠ 0) (ht0 : f.t0 ≠ 0) :
    ∃ BR : BlockReturn Bearer (ttS n), (∀ Q (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ),
      (∀ a b (w : ttS n), (BR.hist a ⟨rotT Q w, rotT_mem hQ w.2⟩ b : TE n) = rotT Q (BR.hist a w b)) ∨
      ∀ a b (w : ttS n), (BR.hist a ⟨rotT Q w, rotT_mem hQ w.2⟩ b : TE n) = rotT Q (BR.hist b w a)) ∧
      ReadsIn (R.retBlock ξ hξ) (fun v => f.lift (ttL n v)) BR := by
  have hD := R.retBlock_nat ξ hξ
  generalize R.retBlock ξ hξ = D at hD ⊢
  have hs' : s ≠ 0 := by rintro rfl; norm_num at hs
  have hmem : ∀ h : TE n, h ∈ ttS n → f.lift (polH (toM h)) ∈ polT G⁻¹ ds ξ := fun h hh => (f.lift_mem _).2
    ⟨polH_symm _ hh.1, polH_kills _ f.σ _ _, polH_kills _ f.σ _ _,
      by rw [(polH_traces _ f.σ s hσ hs).2, hh.2, mul_zero]⟩
  let j : ttS n →ₗ[ℝ] polT G⁻¹ ds ξ := (f.lift ∘ₗ ttL n).codRestrict _ fun v => hmem v v.2
  have hj : Function.Injective j := fun v w h => by
    have h1 := f.lift_inj (congrArg Subtype.val h)
    refine Subtype.ext (toM.injective ?_)
    ext a b; exact congrFun (congrFun h1 (.inr a)) (.inr b)
  have key : ∀ w : polT G⁻¹ ds ξ, ∃ v, w = j v := by
    intro w
    set P := f.Fᵀ * mI (w : TI n) * f.F with hP
    have hw : f.lift P = w := f.lift_back w
    obtain ⟨p1, p2, p3, p4⟩ := (f.lift_mem P).1 (hw ▸ w.2)
    have sy : ∀ i j, P j i = P i j := fun i j => congrFun (congrFun p1 i) j
    have hsg : ∀ μ, f.σ μ ≠ 0 := fun μ => by rcases f.σ_sign μ with h | h <;> rw [h] <;> norm_num
    have c0 : ∀ i, P i (.inl 0) = 0 := fun i => by
      have := congrFun p2 i
      simp [mulVec, dotProduct, kv, Fintype.sum_sum_type, diagonal_apply] at this
      rcases this with h | h
      · exact h
      · exact absurd h (by simp [hs0, hsg])
    have c1 : ∀ i, P i (.inl 1) = 0 := fun i => by
      have := congrFun p3 i
      simp [mulVec, dotProduct, kv, Fintype.sum_sum_type, diagonal_apply] at this
      rcases this with h | h
      · exact h
      · exact absurd h (by simp [ht0, hsg])
    have hPH : P = polH (P.toBlocks₂₂) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · fin_cases j <;> simp [polH, c0, c1]
      · rw [sy]; fin_cases i <;> simp [polH, c0, c1]
      · fin_cases j <;> simp [polH, c0, c1]
      · simp [polH, toBlocks₂₂]
    have htr : P.toBlocks₂₂.trace = 0 := by
      rw [hPH, (polH_traces _ f.σ s hσ hs).2] at p4
      exact (mul_eq_zero.1 p4).resolve_left hs'
    refine ⟨⟨toM.symm P.toBlocks₂₂, ?_, ?_⟩, Subtype.ext ?_⟩
    · rw [toM.apply_symm_apply]; ext a b; exact sy _ _
    · rw [toM.apply_symm_apply]; exact htr
    · rw [← hw]
      show f.lift P = f.lift (polH (toM (toM.symm P.toBlocks₂₂)))
      rw [toM.apply_symm_apply, ← hPH]
  obtain ⟨BR, hBR⟩ := pullback D j hj fun a b w => key _
  refine ⟨BR, fun Q hQ => ?_, fun a b v p hp => by
    rw [show p = j v from Subtype.ext hp, ← hBR]; rfl⟩
  have hQ1 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).mp (mem_specialOrthogonalGroup_iff.mp hQ).1
  let q : Matrix (Idx n) (Idx n) ℝ := fromBlocks 1 0 0 Qᵀ
  have hqT : qᵀ = fromBlocks 1 0 0 Q := by simp [q, fromBlocks_transpose]
  have hq1 : qᵀ * diagonal f.σ * q = diagonal f.σ := by
    have hd : diagonal f.σ = fromBlocks (diagonal (f.σ ∘ Sum.inl)) 0 0 (s • 1) := by
      rw [Block.diag_split]; congr 1; ext i j; simp [diagonal, hσ, Matrix.one_apply]
    rw [hqT, hd]; simp [q, fromBlocks_multiply, hQ1]
  have hq2 : ∀ x y, qᵀ *ᵥ kv x y = kv x y := fun x y => by
    rw [hqT]; funext i
    rcases i with i | i <;> simp [mulVec, dotProduct, fromBlocks, Fintype.sum_sum_type, kv, Matrix.one_apply] <;>
      fin_cases i <;> simp
  have hrj : ∀ w : ttS n, (j ⟨rotT Q w, rotT_mem hQ w.2⟩ : TI n) = act (f.con q) (j w) := fun w => by
    show f.lift (polH (toM (rotT Q w))) = act (f.con q) (f.lift (polH (toM w)))
    rw [f.act_lift, hqT, toM_rotT]; congr 1; simp [polH, q, fromBlocks_multiply]
  have hrj' : ∀ w : ttS n, act (f.con q) (j w) = (j ⟨rotT Q w, rotT_mem hQ w.2⟩ : TI n) := fun w => (hrj w).symm
  rcases hD (f.con q) (f.con_iso _ hq1)
    ((congrArg (fun x => (f.con q)ᵀ *ᵥ x) f.hds).trans ((f.con_fix _ _ (hq2 _ _)).trans f.hds.symm))
    ((congrArg (fun x => (f.con q)ᵀ *ᵥ x) f.hξ).trans ((f.con_fix _ _ (hq2 _ _)).trans f.hξ.symm)) with h | h
  · left; intro a b w
    have h1 := h a b _ _ (hrj w)
    rw [← hBR, ← hBR, hrj'] at h1
    exact congrArg Subtype.val (hj (Subtype.ext h1))
  · right; intro a b w
    have h1 := h a b _ _ (hrj w)
    rw [← hBR, ← hBR, hrj'] at h1
    exact congrArg Subtype.val (hj (Subtype.ext h1))

end QEG.PaperI.FieldBlock
