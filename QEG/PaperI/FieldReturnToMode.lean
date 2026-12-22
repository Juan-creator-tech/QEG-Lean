module

public import QEG.PaperI.FieldReturn

/-!
# Paper I: the returns of the mode blocks, read from the return of the field block

What remains to be read on a transverse block, once its return is the restriction of the return of the field
block (`FieldReturn.retBlock`), is `PlaneData`: an adapted frame, the unmarked character of the block, the
recorded inertia form and one returned datum whose orbit is a history (l. 2584-2593).

* `PlaneData.toReturn`: the data `ReturnData` of the block;
* `transverse_signs`: by the signature, the transverse directions of an adapted frame have one sign;
* `mode_generator`: the generator of a mode block is `β` times the quarter turn, `β² = −c(ξ)/a`;
* `PlaneData.exists_tt`: the data `TTReturnData` of the whole transverse traceless block. Its return is the same
  restriction, and its history clause is that of the plane (`history_planeTT`).
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Hist Block Density PrimitiveRealization FieldReturn

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- The two transverse signs agree: by the choice of the plane for `n ≥ 3`, and for `n = 2` because an unmarked
block with opposite signs would not be minimal (Theorem «Minimal spectral closure»). -/
theorem sign_eq {σ : Idx n → ℝ} (hsg : ∀ μ, σ μ = 1 ∨ σ μ = -1) {A B : Fin n} (hAB : A ≠ B)
    (pair : 3 ≤ n → σ (.inr A) = σ (.inr B))
    (unmarked : n = 2 → UnmarkedBlock hODE !![σ (.inr A), 0; 0, σ (.inr B)]) : σ (.inr A) = σ (.inr B) := by
  by_cases hn : 3 ≤ n
  · exact pair hn
  have hn2 : n = 2 := by
    have h1 := A.isLt
    have h2 := B.isLt
    have h3 : (A : ℕ) ≠ B := fun h => hAB (Fin.ext h)
    omega
  by_contra hne
  have hopp : σ (.inr B) = -σ (.inr A) := by
    rcases hsg (.inr A) with h1 | h1 <;> rcases hsg (.inr B) with h2 | h2 <;>
      rw [h1, h2] at hne ⊢ <;> first | exact absurd rfl hne | norm_num
  have hs : σ (.inr A) ≠ 0 := by
    rcases hsg (.inr A) with h1 | h1 <;> rw [h1] <;> norm_num
  have hred := indefinite_complete_reduction (σ (.inr A)) hs
  rw [← hopp] at hred
  have := PoleContent.block_minimal_closure hODE (unmarked hn2 2 two_pos _ hred)
  exact absurd this.1 (by decide)

/-- the return of the plane, chosen from the field return -/
noncomputable def planeBR {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ} {Bearer : Type}
    (R : FieldReturn Bearer G ds) {ξ : Idx n → ℝ} (hξ : Transverse G ds ξ) (f : Frame G ds ξ) {A B : Fin n}
    (hAB : A ≠ B) (hσ : f.σ (.inr A) = f.σ (.inr B)) : BlockReturn Bearer (EuclideanSpace ℝ (Fin 2)) :=
  (R.plane hξ f A B hAB hσ).choose

/-- **What is read on one transverse block, besides its return**: an adapted frame `f` and a plane `A, B` of transverse
directions, with equal signs for `n ≥ 3` (a choice, always possible: `exists_equal_sign_pair`); for `n = 2`, that the
block is unmarked (premise of Theorem «Minimal spectral closure»); the postulate for the recorded inertia form
(l. 686-688, 2592-2593); and one returned datum whose orbit is a history, in one normalization of the additive
coordinate (l. 2584-2585; for `n ≥ 3` it is taken in the plane `A, B`). The coordinate and its normalization are read
on each block. -/
structure PlaneData (P : PrimitiveRealization hODE M n) {ds : Idx n → ℝ} (R : FieldReturn M.Bearer P.G ds)
    (ξ : Idx n → ℝ) (hξ : Transverse P.G ds ξ) where
  f : Frame P.G ds ξ
  A : Fin n
  B : Fin n
  hAB : A ≠ B
  pair : 3 ≤ n → f.σ (.inr A) = f.σ (.inr B)
  unmarked : n = 2 → UnmarkedBlock hODE !![f.σ (.inr A), 0; 0, f.σ (.inr B)]
  single_form : (recordedFormWorld M.Bearer (fun v w => P.blockB f.Finv A B f.s0 0 v w)
    fun a b w => (planeBR R hξ f hAB (sign_eq f.σ_sign hAB pair unmarked)).H.Ret a b w).SingleSubstrate
  hhist : ∀ (t : ℝ ≃o ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    (∀ a b w, (planeBR R hξ f hAB (sign_eq f.σ_sign hAB pair unmarked)).H.Ret a b w =
      NormedSpace.exp ((t b - t a) • Gen) w) →
    ∃ κ : ℝ, 0 < κ ∧ ∃ u₀, u₀ ≠ 0 ∧
      P.IsBlockHistory f.Finv A B f.s0 f.t0 fun s => NormedSpace.exp (s • (κ • Gen)) u₀

/-- `ReturnData`, from the field return -/
noncomputable def PlaneData.toReturn {P : PrimitiveRealization hODE M n} {ds : Idx n → ℝ}
    {R : FieldReturn M.Bearer P.G ds} {ξ : Idx n → ℝ} {hξ : Transverse P.G ds ξ} (d : PlaneData P R ξ hξ) :
    P.ReturnData ds ξ where
  F := d.f.F
  Finv := d.f.Finv
  F_inv := d.f.F_inv
  σ := d.f.σ
  σ_sign := d.f.σ_sign
  frame := d.f.frame
  A := d.A
  B := d.B
  hAB := d.hAB
  pair := d.pair
  unmarked := d.unmarked
  s0 := d.f.s0
  t0 := d.f.t0
  hds := d.f.hds
  hξ := d.f.hξ
  BR := planeBR R hξ d.f d.hAB (sign_eq d.f.σ_sign d.hAB d.pair d.unmarked)
  nat_R := (R.plane hξ d.f d.A d.B d.hAB (sign_eq d.f.σ_sign d.hAB d.pair d.unmarked)).choose_spec.1
  single_form := d.single_form
  hhist := d.hhist

/-- The generator of a return, restricted to a subspace on which the return restricts. -/
theorem generator_restrict {Bearer E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (BT : BlockReturn Bearer E)
    (BP : BlockReturn Bearer V) (e : V →ₗ[ℝ] E) (he : Function.Injective e)
    (hcomp : ∀ a b v, BT.hist a (e v) b = e (BP.hist a v b)) (t : ℝ ≃o ℝ) (Gen : E →L[ℝ] E)
    (hrep : ∀ a b w, BT.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) :
    ∃ g : V →L[ℝ] V, (∀ a b v, BP.H.Ret a b v = NormedSpace.exp ((t b - t a) • g) v) ∧
      ∀ (κ r : ℝ) (v : V), NormedSpace.exp (r • (κ • Gen)) (e v) = e (NormedSpace.exp (r • (κ • g)) v) := by
  have hU' : ∀ r : ℝ, ∀ w ∈ LinearMap.range e, NormedSpace.exp (r • Gen) w ∈ LinearMap.range e := by
    rintro r _ ⟨v, rfl⟩
    have h1 := hrep (t.symm 0) (t.symm r) (e v)
    rw [t.apply_symm_apply, t.apply_symm_apply, sub_zero] at h1
    rw [← h1]
    exact ⟨_, (hcomp _ _ v).symm⟩
  have hG := generator_preserves Gen (LinearMap.range e) hU'
  choose g hg using fun v => hG (e v) ⟨v, rfl⟩
  let gL : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := g
      map_add' := fun a b => he (by rw [hg, map_add, map_add, map_add, hg, hg])
      map_smul' := fun c a => he (by rw [hg, map_smul, map_smul, RingHom.id_apply, map_smul, hg]) }
  let eL : V →L[ℝ] E := LinearMap.toContinuousLinearMap e
  have hint : ∀ v, Gen (eL v) = eL (gL v) := fun v => (hg v).symm
  refine ⟨gL, fun a b v => he ?_, fun κ r v => ?_⟩
  · exact (hcomp a b v).symm.trans ((hrep a b (e v)).trans (exp_intertwine eL gL Gen hint (t b - t a) v))
  · exact exp_intertwine eL (κ • gL) (κ • Gen) (fun v => by
      show κ • Gen (eL v) = eL (κ • gL v)
      rw [hint, map_smul]) r v

/-- The plane of `A, B` inside the transverse traceless block. -/
noncomputable def planeTT (A B : Fin n) (hAB : A ≠ B) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ttS n where
  toFun v := ⟨toM.symm (v 0 • (single A A 1 - single B B 1) + v 1 • (single A B 1 + single B A 1)), by
    refine ⟨?_, ?_⟩ <;> rw [toM.apply_symm_apply]
    · simp only [transpose_add, transpose_smul, transpose_sub, transpose_single]
      congr 2; abel
    · simp [trace_sub, trace_add, trace_smul, trace_single_eq_of_ne, hAB, hAB.symm]⟩
  map_add' v w := by
    refine Subtype.ext (toM.injective ?_)
    simp only [Submodule.coe_add, map_add, toM.apply_symm_apply, PiLp.add_apply, add_smul]
    abel
  map_smul' c v := by
    refine Subtype.ext (toM.injective ?_)
    simp only [Submodule.coe_smul, map_smul, map_add, toM.apply_symm_apply, PiLp.smul_apply, smul_add, smul_smul,
      smul_eq_mul, RingHom.id_apply]

theorem toM_planeTT (A B : Fin n) (hAB : A ≠ B) (v : EuclideanSpace ℝ (Fin 2)) :
    toM (planeTT A B hAB v : TE n) = v 0 • (single A A 1 - single B B 1) + v 1 • (single A B 1 + single B A 1) :=
  toM.apply_symm_apply _

theorem ttL_planeTT (A B : Fin n) (hAB : A ≠ B) (v : EuclideanSpace ℝ (Fin 2)) :
    ttL n (planeTT A B hAB v) = polL A B v := by
  show polH (toM (planeTT A B hAB v : TE n)) = polM A B (v 0) (v 1)
  rw [toM_planeTT]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [polH, polM, single_apply]

theorem ttL_inj : Function.Injective (ttL n) := fun v w h => by
  refine Subtype.ext (toM.injective ?_)
  ext a b; exact congrFun (congrFun h (.inr a)) (.inr b)

theorem polL_inj (A B : Fin n) (hAB : A ≠ B) : Function.Injective (polL A B) := fun v w h => by
  have hab : (Sum.inr A : Idx n) ≠ .inr B := fun h => hAB (Sum.inr_injective h)
  change polM A B (v 0) (v 1) = polM A B (w 0) (w 1) at h
  have a1 := congrFun (congrFun h (.inr A)) (.inr A)
  have a2 := congrFun (congrFun h (.inr A)) (.inr B)
  simp [polM, hab, hab.symm] at a1 a2
  ext i; fin_cases i <;> assumption

/-- The return of the TT block restricts to the return of the plane: both are the return of `W_ξ`. -/
theorem planeTT_ret {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds ξ : Idx n → ℝ} {f : Frame G ds ξ}
    {D : BlockReturn Bearer (polT G⁻¹ ds ξ)} {A B : Fin n} (hAB : A ≠ B)
    {BP : BlockReturn Bearer (EuclideanSpace ℝ (Fin 2))} (hP : ReadsIn D (fun v => f.lift (polL A B v)) BP)
    {BT : BlockReturn Bearer (ttS n)} (hT : ReadsIn D (fun v => f.lift (ttL n v)) BT)
    (hm : ∀ v, f.lift (polL A B v) ∈ polT G⁻¹ ds ξ) (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    BT.hist a (planeTT A B hAB v) b = planeTT A B hAB (BP.hist a v b) := by
  have h1 := hP a b v ⟨_, hm v⟩ rfl
  have h2 := hT a b (planeTT A B hAB v) ⟨_, hm v⟩ (congrArg f.lift (ttL_planeTT A B hAB v).symm)
  refine ttL_inj (f.lift_inj ?_)
  rw [ttL_planeTT]
  exact h2.symm.trans h1

set_option maxHeartbeats 800000 in
/-- **A history of the plane is a history of the TT block** when the transverse signs agree: both equations are
`c u = a ü` (the block symbol is `Φ(q_G)` times the identity). -/
theorem history_planeTT (P : PrimitiveRealization hODE M n) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {ds ξ : Idx n → ℝ} (f : Frame P.G ds ξ) (s : ℝ)
    (hσ : ∀ i, f.σ (.inr i) = s) {A B : Fin n} (hAB : A ≠ B) {u : ℝ → EuclideanSpace ℝ (Fin 2)}
    (h : P.IsBlockHistory f.Finv A B f.s0 f.t0 u) :
    P.IsTTHistory f.Finv f.s0 f.t0 fun r => toM (planeTT A B hAB (u r) : TE n) := by
  obtain ⟨cd, hcd, c, hc0, hc, -⟩ := P.tensor_pole_master hFFT hU
  obtain ⟨u', u'', h1, h2, h3⟩ := h
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] TE n :=
    LinearMap.toContinuousLinearMap ((ttS n).subtype ∘ₗ planeTT A B hAB)
  have hL : ∀ v, L v = (planeTT A B hAB v : TE n) := fun v => rfl
  refine ⟨fun r => toM (planeTT A B hAB (u' r) : TE n), fun r => toM (planeTT A B hAB (u'' r) : TE n),
    fun r => toM_deriv (L.hasFDerivAt.comp_hasDerivAt r (h1 r)),
    fun r => toM_deriv (L.hasFDerivAt.comp_hasDerivAt r (h2 r)), fun r h' hh' => ?_⟩
  have hAB' : f.σ (.inr A) = f.σ (.inr B) := (hσ A).trans (hσ B).symm
  have e : ∀ i, f.σ (.inl 1) * f.t0 ^ 2 * u r i = f.σ (.inl 0) * f.s0 ^ 2 * u'' r i := fun i => by
    have := h3 r (EuclideanSpace.single i 1)
    rw [P.blockB_eq cd hcd c hc f.F f.Finv f.F_inv f.σ f.σ_sign f.frame A B hAB hAB',
      P.blockB_eq cd hcd c hc f.F f.Finv f.F_inv f.σ f.σ_sign f.frame A B hAB hAB'] at this
    have h4 : c * (f.σ (.inl 1) * f.t0 ^ 2 * u r i - f.σ (.inl 0) * f.s0 ^ 2 * u'' r i) = 0 := by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.single_apply] at this ⊢ <;>
        norm_num at this <;> linear_combination (-1 / 2) * this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left hc0)
  have hE : (f.σ (.inl 1) * f.t0 ^ 2) • toM (planeTT A B hAB (u r) : TE n) =
      (f.σ (.inl 0) * f.s0 ^ 2) • toM (planeTT A B hAB (u'' r) : TE n) := by
    rw [toM_planeTT, toM_planeTT]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination (single A A (1 : ℝ) i j - single B B (1 : ℝ) i j) * e 0 +
      (single A B (1 : ℝ) i j + single B A (1 : ℝ) i j) * e 1
  have hTT : ∀ v, PrimitiveRealization.IsTT (toM (planeTT A B hAB v : TE n)) := fun v =>
    ⟨(planeTT A B hAB v).2.1, (planeTT A B hAB v).2.2⟩
  rw [P.ttB_eq cd hcd c hc f.F f.Finv f.F_inv f.σ f.σ_sign f.frame s hσ _ _ _ h' (hTT _) hh',
    P.ttB_eq cd hcd c hc f.F f.Finv f.F_inv f.σ f.σ_sign f.frame s hσ _ _ _ h' (hTT _) hh']
  have h5 := congrArg (fun X => trace (X * h')) hE
  simp only [Matrix.smul_mul, trace_smul, smul_eq_mul] at h5
  linear_combination (-c) * h5

/-- **The transverse directions of an adapted frame have one sign**, by the Lorentzian signature (master
theorem 5). -/
theorem transverse_signs (R : HistoryRealization hODE M n) (hSF : Cited.SchurFrobenius)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {ξ : Idx n → ℝ}
    (f : Frame R.G R.ds ξ) (i j : Fin n) : f.σ (.inr i) = f.σ (.inr j) := by
  have hsig := (R.lorentzian hSF hFFT hU).1
  set a := R.toPrimitiveRealization.Gb R.ds R.ds
  have ha : a ≠ 0 := R.ds_nc
  have hneg : ∀ i, f.σ (.inr i) / a < 0 := by
    intro i
    have hdot := fun x y => frame_dot R.G f.F f.Finv f.F_inv f.σ f.σ_sign f.frame x y
    have hperp : R.toPrimitiveRealization.Gb R.ds (f.Finvᵀ *ᵥ Pi.single (.inr i) 1) = 0 := by
      rw [PrimitiveRealization.Gb_apply]
      have e : R.ds ⬝ᵥ (R.G⁻¹ *ᵥ (f.Finvᵀ *ᵥ Pi.single (.inr i) 1)) =
          (f.Finvᵀ *ᵥ kv f.s0 0) ⬝ᵥ (R.G⁻¹ *ᵥ (f.Finvᵀ *ᵥ Pi.single (.inr i) 1)) :=
        congrArg (fun x => x ⬝ᵥ (R.G⁻¹ *ᵥ (f.Finvᵀ *ᵥ Pi.single (.inr i) 1))) f.hds
      rw [e, hdot]
      simp [mulVec_diagonal, dotProduct, Pi.single_apply, kv]
    have hq : R.toPrimitiveRealization.Gb (f.Finvᵀ *ᵥ Pi.single (.inr i) 1)
        (f.Finvᵀ *ᵥ Pi.single (.inr i) 1) = f.σ (.inr i) := by
      rw [PrimitiveRealization.Gb_apply, hdot]
      simp [mulVec_diagonal, dotProduct, Pi.single_apply]
    have hne : f.Finvᵀ *ᵥ Pi.single (.inr i) 1 ≠ 0 := by
      intro h0
      have := hq; rw [h0] at this; simp at this
      rcases f.σ_sign (.inr i) with h1 | h1 <;> rw [h1] at this <;> norm_num at this
    have := hsig _ hperp hne
    rwa [hq] at this
  have hp : 0 < f.σ (.inr i) * f.σ (.inr j) := by
    have h3 := mul_pos_of_neg_of_neg (hneg i) (hneg j)
    rw [div_mul_div_comm] at h3
    exact (div_pos_iff_of_pos_right (mul_self_pos.2 ha)).1 h3
  rcases f.σ_sign (.inr i) with e1 | e1 <;> rcases f.σ_sign (.inr j) with e2 | e2 <;>
    simp only [e1, e2] at hp ⊢ <;> norm_num at hp

set_option maxHeartbeats 1600000 in
/-- **`TTReturnData` from the same field return**, when the transverse signs agree (they do, by the signature).
The returned datum of the plane is a returned datum of the whole block, with the same history. -/
theorem PlaneData.exists_tt {P : PrimitiveRealization hODE M n} {ds : Idx n → ℝ}
    {R : FieldReturn M.Bearer P.G ds} {ξ : Idx n → ℝ} {hξ : Transverse P.G ds ξ} (d : PlaneData P R ξ hξ)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (s : ℝ) (hs : s ^ 2 = 1) (hσ : ∀ i, d.f.σ (.inr i) = s) (hs0 : d.f.s0 ≠ 0) (ht0 : d.f.t0 ≠ 0) :
    ∃ rd : P.TTReturnData ds ξ, ReadsIn (R.retBlock ξ hξ) (fun v => d.f.lift (ttL n v)) rd.BR := by
  obtain ⟨BT, hnat, hT⟩ := R.ttBlock hξ d.f s hs hσ hs0 ht0
  refine ⟨{
    F := d.f.F
    Finv := d.f.Finv
    F_inv := d.f.F_inv
    σ := d.f.σ
    σ_sign := d.f.σ_sign
    frame := d.f.frame
    s0 := d.f.s0
    t0 := d.f.t0
    hds := d.f.hds
    hξ := d.f.hξ
    BR := BT
    nat_R := hnat
    hhist := fun t Gen hrep => ?_ }, hT⟩
  have hσAB := sign_eq d.f.σ_sign d.hAB d.pair d.unmarked
  have hP := (R.plane hξ d.f d.A d.B d.hAB hσAB).choose_spec.2
  let e := planeTT d.A d.B d.hAB
  have he : Function.Injective e := fun v w h => polL_inj d.A d.B d.hAB (by
    rw [← ttL_planeTT _ _ d.hAB, ← ttL_planeTT _ _ d.hAB]; exact congrArg _ h)
  have hsq : (d.f.σ (.inr d.B)) ^ 2 = 1 := by rw [hσ]; exact hs
  have hcomp : ∀ a b v, BT.hist a (e v) b = e ((planeBR R hξ d.f d.hAB hσAB).hist a v b) :=
    planeTT_ret d.hAB hP hT fun v => (d.f.lift_mem _).2
      ⟨polM_symm _ _ _ _, polM_kills _ _ d.f.σ _ _ _ _, polM_kills _ _ d.f.σ _ _ _ _,
        (polM_traces _ _ d.hAB d.f.σ _ hσAB rfl hsq _ _).2⟩
  obtain ⟨gL, hg1, hg2⟩ := generator_restrict BT (planeBR R hξ d.f d.hAB hσAB) e he hcomp t Gen hrep
  obtain ⟨κ, hκ, u₀, hu₀, hh⟩ := d.hhist t gL hg1
  refine ⟨κ, hκ, e u₀, fun h => hu₀ (he (h.trans (map_zero e).symm)), ?_⟩
  exact (congrArg (P.IsTTHistory d.f.Finv d.f.s0 d.f.t0) (funext fun r =>
    congrArg (fun w : ttS n => toM (w : TE n)) (hg2 κ r u₀).symm)).mp
      (history_planeTT P hFFT hU d.f s hσ d.hAB hh)

/-- **The return generator of a mode block** is `β` times the quarter turn, with `β² = −c(ξ)/a`, once the signature
gives `c(ξ)/a < 0`. -/
theorem mode_generator {P : PrimitiveRealization hODE M n} {ds ξ : Idx n → ℝ} (md : P.ModeData ds ξ) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (ha : P.Gb ds ds ≠ 0) (hneg : P.Gb ξ ξ / P.Gb ds ds < 0) :
    ∃ β : ℝ, β ^ 2 = -(P.Gb ξ ξ / P.Gb ds ds) ∧ β ≠ 0 ∧ ∀ v, md.Bg v 0 = -β * v 1 ∧ md.Bg v 1 = β * v 0 := by
  obtain ⟨f', f'', h1, h2, h3⟩ := md.history hFFT hU
  have a1 : ∀ s, HasDerivAt (fun s => NormedSpace.exp (s • md.Bg) md.u₀) (NormedSpace.exp (s • md.Bg) (md.Bg md.u₀)) s :=
    fun s => exp_apply_deriv md.Bg md.u₀ s
  have b1 : f' = fun s => NormedSpace.exp (s • md.Bg) (md.Bg md.u₀) := funext fun s => (h1 s).unique (a1 s)
  rw [b1] at h2
  have b2 : f'' 0 = md.Bg (md.Bg md.u₀) := by
    have := (h2 0).unique (exp_apply_deriv md.Bg (md.Bg md.u₀) 0)
    simpa using this
  have h4 := h3 0
  rw [b2] at h4
  have hz : NormedSpace.exp ((0 : ℝ) • md.Bg) md.u₀ = md.u₀ :=
    (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => NormedSpace.exp T md.u₀) (zero_smul ℝ md.Bg)).trans
      (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => T md.u₀) NormedSpace.exp_zero)
  dsimp only at h4
  rw [hz] at h4
  simp only [ContinuousLinearMap.one_apply, ContinuousLinearMap.smul_apply] at h4
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hr : rotW (Real.pi / 2) e0 = e1 := by ext i; fin_cases i <;> simp [(rotW_apply _ _).1, (rotW_apply _ _).2, e0, e1]
  have hB1 : md.Bg e1 = rotW (Real.pi / 2) (md.Bg e0) := by
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ => T e0) (md.nat (Real.pi / 2))
    simp only [ContinuousLinearMap.mul_apply, hr] at this
    exact this.symm
  obtain ⟨x, hx⟩ : ∃ x, x = md.Bg e0 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = md.Bg e0 1 := ⟨_, rfl⟩
  have hv : ∀ v, md.Bg v 0 = x * v 0 - y * v 1 ∧ md.Bg v 1 = y * v 0 + x * v 1 := fun v => by
    have hd : v = v 0 • e0 + v 1 • e1 := by ext i; fin_cases i <;> simp [e0, e1]
    have : md.Bg v = v 0 • md.Bg e0 + v 1 • md.Bg e1 := by conv_lhs => rw [hd, map_add, map_smul, map_smul]
    rw [this, hB1]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, (rotW_apply _ _).1, (rotW_apply _ _).2, Real.cos_pi_div_two,
      Real.sin_pi_div_two, ← hx, ← hy]
    constructor <;> ring
  set a := P.Gb ds ds
  set c := P.Gb ξ ξ
  have q0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h4
  have q1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h4
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, (hv _).1, (hv _).2] at q0 q1
  have hN : md.u₀ 0 ^ 2 + md.u₀ 1 ^ 2 ≠ 0 := by
    intro h; apply md.u₀_ne
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (md.u₀ 0), sq_nonneg (md.u₀ 1)]
  have r1 : a * (x ^ 2 - y ^ 2) = c := by
    refine mul_right_cancel₀ hN ?_; linear_combination md.u₀ 0 * q0 + md.u₀ 1 * q1
  have r2 : a * (2 * x * y) = 0 := by
    refine (mul_eq_zero.1 (?_ : a * (2 * x * y) * (md.u₀ 0 ^ 2 + md.u₀ 1 ^ 2) = 0)).resolve_right hN
    linear_combination md.u₀ 0 * q1 - md.u₀ 1 * q0
  have r3 : x ^ 2 - y ^ 2 = c / a := by rw [← r1]; field_simp
  have hy0 : y ≠ 0 := fun h => by rw [h] at r3; nlinarith [sq_nonneg x]
  have hx0 : x = 0 := by
    rcases mul_eq_zero.1 ((mul_eq_zero.1 r2).resolve_left ha) with h | h
    · linarith
    · exact absurd h hy0
  refine ⟨y, by rw [← r3, hx0]; ring, hy0, fun v => ?_⟩
  rw [(hv v).1, (hv v).2, hx0]; constructor <;> ring

end QEG.PaperI.FieldBlock
