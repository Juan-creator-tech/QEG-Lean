module

public import QEG.PaperI.FieldReturnToMode
public import QEG.PaperI.AdaptedFrame

/-!
# Paper I: what the text says of the return of the field block, on the block as a whole

Two sentences of the text, stated once for the whole field block, with no frame and no plane (`FieldClause`):

* `form`: the return preserves the inertia form `M` of `W_ξ`, a recorded Hessian form (l. 2592-2593);
* `hist`: `R(s)` is a strongly continuous group in the history coordinate, and `s ↦ R(s)u` is a history of the block for every configuration `u`
  (l. 2660-2664).

From them, on every transverse block, `FieldClause.exists_plane`: the adapted frame exists (`exists_frame`), so do two transverse directions of equal sign,
and the inertia form and the history of the plane are restrictions. So the frame, the plane and their conditions are not data of the chain.
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open MeasureTheory Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Hist Block Density PrimitiveRealization FieldReturn

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- a tensor as a complex vector -/
noncomputable def vecT (w : TI n) : Fin (Fintype.card (Idx n × Idx n)) → ℂ := fun r => ((w (eP.symm r) : ℝ) : ℂ)
/-- the Hessian form at the covector `k`, on tensors -/
noncomputable def symQ (P : PrimitiveRealization hODE M n) (k : Idx n → ℝ) (w : TI n) : ℝ :=
  (pair (vecT w) (P.K (WithLp.toLp 2 k) *ᵥ vecT w)).re
noncomputable def symB (P : PrimitiveRealization hODE M n) (k : Idx n → ℝ) (w w' : TI n) : ℝ :=
  (symQ P k (w + w') - symQ P k w - symQ P k w') / 2

theorem vecT_lift {G : Matrix (Idx n) (Idx n) ℝ} {ds ξ : Idx n → ℝ} (f : Frame G ds ξ) (X : Matrix (Idx n) (Idx n) ℝ) :
    vecT (f.lift X) = Pt f.Finv *ᵥ fun r => ((X (eP.symm r).1 (eP.symm r).2 : ℝ) : ℂ) := (Hann.Pt_vec f.Finv X).symm

theorem lin_ky (Finv : Matrix (Idx n) (Idx n) ℝ) (a b : ℝ) :
    lin Finvᵀ (ky a b) = WithLp.toLp 2 (Finvᵀ *ᵥ kv a b) := by
  simp [lin, ky, Matrix.toEuclideanLin]

theorem blockB_symB (P : PrimitiveRealization hODE M n) {ds ξ : Idx n → ℝ} (f : Frame P.G ds ξ) (A B : Fin n)
    (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    P.blockB f.Finv A B a b v w = symB P (f.Finvᵀ *ᵥ kv a b) (f.lift (polL A B v)) (f.lift (polL A B w)) := by
  have h : ∀ v, P.blockQ f.Finv A B a b v = symQ P (f.Finvᵀ *ᵥ kv a b) (f.lift (polL A B v)) := fun v => by
    unfold PrimitiveRealization.blockQ symQ
    rw [vecT_lift, lin_ky]; rfl
  unfold PrimitiveRealization.blockB symB
  rw [h, h, h, map_add, map_add]

/-- **A history of `W_ξ`**: a twice differentiable curve in `W_ξ` that solves the equation of the block, `K(ξ)u − K(ds)ü = 0` on `W_ξ`. -/
def IsHist (P : PrimitiveRealization hODE M n) (ds ξ : Idx n → ℝ) (g : ℝ → TI n) : Prop :=
  ∃ g' g'' : ℝ → TI n, (∀ s, HasDerivAt g (g' s) s) ∧ (∀ s, HasDerivAt g' (g'' s) s) ∧
    ∀ s, ∀ w' ∈ polT P.G⁻¹ ds ξ, symB P ξ (g s) w' - symB P ds (g'' s) w' = 0

/-- **The two sentences of the text on the return of the field block.** -/
structure FieldClause (P : PrimitiveRealization hODE M n) {ds : Idx n → ℝ} (R : FieldReturn M.Bearer P.G ds) : Prop where
  /-- «The inertia form `M` is a recorded Hessian form of the block, so `R(s)ᵀMR(s) = M`» (l. 2592-2593) -/
  form : ∀ ξ hξ, (recordedFormWorld M.Bearer (fun v w : polT P.G⁻¹ ds ξ => symB P ds v w)
    fun a b w => (R.retBlock ξ hξ).H.Ret a b w).SingleSubstrate
  /-- «the return `R(s)` of the block is a strongly continuous group … and `s ↦ R(s)u` is a history of the block for every configuration `u`»
  (l. 2659-2664): in one coordinate `t` of the history the return between two positions depends only on their difference, and every orbit is a history.
  The generator is derived (`FieldClause.generator`). -/
  hist : ∀ ξ hξ, ∃ t : ℝ ≃o ℝ, (∀ a b c d w, t b - t a = t d - t c → (R.retBlock ξ hξ).H.Ret a b w = (R.retBlock ξ hξ).H.Ret c d w) ∧
    ∀ w, IsHist P ds ξ fun s => ((R.retBlock ξ hξ).H.Ret (t.symm 0) (t.symm s) w : TI n)

/-- **A one-parameter group with differentiable orbits is `e^{sA}`** (finite dimension). -/
theorem group_exp {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L : ℝ → V →L[ℝ] V)
    (h0 : ∀ w, L 0 w = w) (hadd : ∀ s u w, L (s + u) w = L u (L s w)) (hd : ∀ w, DifferentiableAt ℝ (fun s => L s w) 0) :
    ∃ A : V →L[ℝ] V, ∀ s w, L s w = NormedSpace.exp (s • A) w := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  choose D hD using fun w => (⟨_, (hd w).hasDerivAt⟩ : ∃ d, HasDerivAt (fun s => L s w) d 0)
  let A : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := D
      map_add' := fun v w => (hD (v + w)).unique (((hD v).add (hD w)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp))
      map_smul' := fun c w => (hD (c • w)).unique (((hD w).const_smul c).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)) }
  have h1 : ∀ w s, HasDerivAt (fun s => L s w) (A (L s w)) s := fun w s => by
    have h2 : HasDerivAt (fun u => L u (L s w)) (D (L s w)) (s - s) := by rw [sub_self]; exact hD (L s w)
    have h3 := h2.comp_sub_const s s
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    show L u w = L (u - s) (L s w)
    rw [← hadd, add_sub_cancel]
  have h4 : ∀ w s, HasDerivAt (fun s => NormedSpace.exp (s • A) w) (A (NormedSpace.exp (s • A) w)) s := fun w s => by
    refine (exp_apply_deriv A w s).congr_deriv ?_
    letI : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hc : Commute A (NormedSpace.exp (s • A)) := ((Commute.refl A).smul_right s).exp_right
    exact (congrArg (fun T : V →L[ℝ] V => T w) hc.eq).symm
  refine ⟨A, fun s w => ?_⟩
  have hz : NormedSpace.exp ((0 : ℝ) • A) w = w := by rw [zero_smul, NormedSpace.exp_zero]; rfl
  have := ODE_solution_unique_univ (v := fun _ x => A x) (s := fun _ => Set.univ) (K := ‖A‖₊) (t₀ := 0)
    (fun _ => A.lipschitz.lipschitzOnWith) (f := fun s => L s w) (g := fun s => NormedSpace.exp (s • A) w)
    (fun s => ⟨h1 w s, trivial⟩) (fun s => ⟨h4 w s, trivial⟩) ((h0 w).trans hz.symm)
  exact congrFun this s

variable {P : PrimitiveRealization hODE M n} {ds ξ : Idx n → ℝ} {R : FieldReturn M.Bearer P.G ds}

/-- the plane of `A, B` in `W_ξ` -/
noncomputable def pj (f : Frame P.G ds ξ) (A B : Fin n) (hAB : A ≠ B) (hσ : f.σ (.inr A) = f.σ (.inr B)) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] polT P.G⁻¹ ds ξ :=
  (f.lift ∘ₗ polL A B).codRestrict _ fun v => (f.lift_mem _).2
    ⟨polM_symm A B _ _, polM_kills A B f.σ _ _ _ _, polM_kills A B f.σ _ _ _ _,
      (polM_traces A B hAB f.σ _ hσ rfl (by rcases f.σ_sign (.inr B) with h | h <;> rw [h] <;> norm_num) _ _).2⟩

theorem pj_ret (hξ : Transverse P.G ds ξ) (f : Frame P.G ds ξ) (A B : Fin n) (hAB : A ≠ B)
    (hσ : f.σ (.inr A) = f.σ (.inr B)) (a b : ℝ) (v) :
    (R.retBlock ξ hξ).hist a (pj f A B hAB hσ v) b = pj f A B hAB hσ ((planeBR R hξ f hAB hσ).hist a v b) :=
  Subtype.ext ((R.plane hξ f A B hAB hσ).choose_spec.2 a b v _ rfl)

/-- `single_form` of `PlaneData` -/
theorem FieldClause.plane_form (C : FieldClause P R) (hξ : Transverse P.G ds ξ) (f : Frame P.G ds ξ) (A B : Fin n) (hAB : A ≠ B)
    (hσ : f.σ (.inr A) = f.σ (.inr B)) :
    (recordedFormWorld M.Bearer (fun v w => P.blockB f.Finv A B f.s0 0 v w)
      fun a b w => (planeBR R hξ f hAB hσ).H.Ret a b w).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨(World.singleSubstrate_iff.1 (C.form ξ hξ)).1, ?_⟩
  have key : ∀ a b v w, P.blockB f.Finv A B f.s0 0 ((planeBR R hξ f hAB hσ).H.Ret a b v) ((planeBR R hξ f hAB hσ).H.Ret a b w) =
      P.blockB f.Finv A B f.s0 0 v w := fun a b v w => by
    have h := recorded_form_preserved (C.form ξ hξ) a b (pj f A B hAB hσ v) (pj f A B hAB hσ w)
    have e1 : ∀ v, (R.retBlock ξ hξ).H.Ret a b (pj f A B hAB hσ v) = pj f A B hAB hσ ((planeBR R hξ f hAB hσ).H.Ret a b v) :=
      fun v => pj_ret hξ f A B hAB hσ a b v
    rw [e1, e1] at h
    rw [blockB_symB, blockB_symB]
    have hk : f.Finvᵀ *ᵥ kv f.s0 0 = ds := f.hds.symm
    exact (congrArg (fun k => symB P k _ _) hk).trans (h.trans (congrArg (fun k => symB P k _ _) hk).symm)
  rintro ⟨⟨a, b⟩, v, w⟩ x y -
  cases x <;> cases y <;> simp [recordedFormWorld, key]

/-- **The generator of the return of `W_ξ`, derived**: `R_{[a,b]} = e^{(t_b − t_a)B}` and `s ↦ e^{sB}u` is a history for every `u`. -/
theorem FieldClause.generator (C : FieldClause P R) (hξ : Transverse P.G ds ξ) :
    ∃ (t : ℝ ≃o ℝ) (Gen : polT P.G⁻¹ ds ξ →L[ℝ] polT P.G⁻¹ ds ξ),
      (∀ a b w, (R.retBlock ξ hξ).H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) ∧
        ∀ w, IsHist P ds ξ fun s => (NormedSpace.exp (s • Gen) w : TI n) := by
  obtain ⟨t, hdiff, hh⟩ := C.hist ξ hξ
  let BR := R.retBlock ξ hξ
  choose L hL using fun s => BR.lin (t.symm 0) (t.symm s)
  have hL' : ∀ s w, BR.H.Ret (t.symm 0) (t.symm s) w = L s w := hL
  obtain ⟨A, hA⟩ := group_exp L (fun w => (hL 0 w).symm.trans (BR.start _ w)) (fun s u w => by
      have h1 : BR.hist (t.symm 0) w (t.symm (s + u)) = BR.hist (t.symm s) (BR.hist (t.symm 0) w (t.symm s)) (t.symm (s + u)) :=
        (congrFun (BR.junction (t.symm 0) (t.symm s) w) _).symm
      have h2 := hdiff (t.symm s) (t.symm (s + u)) (t.symm 0) (t.symm u) (L s w) (by simp)
      rw [← hL, h1, hL s w]
      exact h2.trans (hL u _)) (fun w => by
      obtain ⟨g', -, hg, -, -⟩ := hh w
      -- the derivative of a curve of the subspace, read in the subspace
      let p := (polT P.G⁻¹ ds ξ).orthogonalProjection
      have h1 := (p.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hg 0)).differentiableAt
      refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      show L s w = p (BR.H.Ret (t.symm 0) (t.symm s) w : TI n)
      rw [hL' s w]
      exact (Submodule.orthogonalProjection_mem_subspace_eq_self _).symm)
  refine ⟨t, A, fun a b w => ?_, fun w => ?_⟩
  · rw [hdiff a b (t.symm 0) (t.symm (t b - t a)) w (by simp)]
    exact (hL' _ w).trans (hA _ w)
  · have h3 : (fun s => (NormedSpace.exp (s • A) w : TI n)) = fun s => (BR.H.Ret (t.symm 0) (t.symm s) w : TI n) :=
      funext fun s => by rw [hL' s w, hA]
    rw [h3]; exact hh w

/-- Two generators of one return, in two additive coordinates, differ by a positive factor. -/
theorem gen_scale {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (t t' : ℝ ≃o ℝ) (g g' : V →L[ℝ] V)
    (h : ∀ a b w, NormedSpace.exp ((t b - t a) • g) w = NormedSpace.exp ((t' b - t' a) • g') w) : ∃ κ : ℝ, 0 < κ ∧ κ • g' = g := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  letI : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  let ψ : ℝ → ℝ := fun r => t (t'.symm r) - t (t'.symm 0)
  have hψ : Monotone ψ := fun a b hab => sub_le_sub_right (t.monotone (t'.symm.monotone hab)) _
  have hE : ∀ r w, NormedSpace.exp (ψ r • g) w = NormedSpace.exp (r • g') w := fun r w => by
    have := h (t'.symm 0) (t'.symm r) w
    simpa using this
  obtain ⟨r, hr⟩ := hψ.ae_differentiableAt.exists
  have hd := hr.hasDerivAt
  set c := deriv ψ r
  have hc : 0 ≤ c := hψ.deriv_nonneg
  -- `g' = c g`
  have e1 : ∀ w, g' w = c • g w := fun w => by
    have d1 := exp_apply_deriv g' w r
    have d2 := (exp_apply_deriv g w (ψ r)).scomp r hd
    have d3 : HasDerivAt (fun s => NormedSpace.exp (s • g') w) (c • NormedSpace.exp (ψ r • g) (g w)) r := by
      refine d2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hE s w).symm)
    have e := d1.unique d3
    rw [← map_smul, hE] at e
    have hinv := congrArg (fun x => (NormedSpace.exp ((-r) • g') : V →L[ℝ] V) x) e
    beta_reduce at hinv
    have hid : ∀ x, NormedSpace.exp ((-r) • g') (NormedSpace.exp (r • g') x) = x := fun x => by
      have := NormedSpace.exp_add_of_commute (((Commute.refl g').smul_left (-r)).smul_right r)
      rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero] at this
      exact (congrArg (fun T : V →L[ℝ] V => T x) this).symm
    rwa [hid, hid] at hinv
  rcases hc.lt_or_eq with hc | hc
  · exact ⟨c⁻¹, inv_pos.2 hc, ContinuousLinearMap.ext fun w => by
      show c⁻¹ • g' w = g w
      rw [e1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
  · have hg' : g' = 0 := ContinuousLinearMap.ext fun w => by rw [e1, ← hc, zero_smul]; rfl
    have hg : g = 0 := ContinuousLinearMap.ext fun w => by
      have h1 : ∀ s : ℝ, NormedSpace.exp (s • g) w = w := fun s => by
        have := h (t.symm 0) (t.symm s) w
        rw [t.apply_symm_apply, t.apply_symm_apply, sub_zero, hg', smul_zero, NormedSpace.exp_zero] at this
        exact this
      have d1 := exp_apply_deriv g w 0
      have d2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • g) w) 0 0 := by simp only [h1]; exact hasDerivAt_const _ _
      have := d1.unique d2
      rwa [zero_smul, NormedSpace.exp_zero] at this
    exact ⟨1, one_pos, by rw [hg, hg', smul_zero]⟩

/-- **The history of the plane is a restriction of that of the block.** -/
theorem FieldClause.plane_hist (C : FieldClause P R) (hξ : Transverse P.G ds ξ) (f : Frame P.G ds ξ) (A B : Fin n) (hAB : A ≠ B)
    (hσ : f.σ (.inr A) = f.σ (.inr B)) (t : ℝ ≃o ℝ) (Gen : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hrep : ∀ a b w, (planeBR R hξ f hAB hσ).H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ u₀, u₀ ≠ 0 ∧ P.IsBlockHistory f.Finv A B f.s0 f.t0 fun s => NormedSpace.exp (s • (κ • Gen)) u₀ := by
  have hji : Function.Injective (pj f A B hAB hσ) := fun v w h => polL_inj A B hAB (f.lift_inj (congrArg Subtype.val h))
  obtain ⟨t₀, G₀, h1, hh⟩ := C.generator hξ
  obtain ⟨g, h2, h3⟩ := generator_restrict (R.retBlock ξ hξ) (planeBR R hξ f hAB hσ) (pj f A B hAB hσ) hji (pj_ret hξ f A B hAB hσ) t₀ G₀ h1
  obtain ⟨κ, hκ, hg⟩ := gen_scale t₀ t g Gen fun a b w => (h2 a b w).symm.trans (hrep a b w)
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨κ, hκ, u₀, fun h => by have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h; simp [u₀] at this, ?_⟩
  rw [hg]
  obtain ⟨g', g'', d1, d2, d3⟩ := hh (pj f A B hAB hσ u₀)
  have h4 : ∀ s : ℝ, NormedSpace.exp (s • G₀) (pj f A B hAB hσ u₀) = pj f A B hAB hσ (NormedSpace.exp (s • g) u₀) := fun s => by
    have := h3 1 s u₀; rwa [one_smul, one_smul] at this
  simp only [h4] at d1 d3
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] TI n := LinearMap.toContinuousLinearMap (f.lift ∘ₗ polL A B)
  have a1 : ∀ s, HasDerivAt (fun s => NormedSpace.exp (s • g) u₀) (NormedSpace.exp (s • g) (g u₀)) s := fun s => exp_apply_deriv g u₀ s
  have a2 : ∀ s, HasDerivAt (fun s => NormedSpace.exp (s • g) (g u₀)) (NormedSpace.exp (s • g) (g (g u₀))) s := fun s => exp_apply_deriv g _ s
  have b1 : g' = fun s => L (NormedSpace.exp (s • g) (g u₀)) := funext fun s => (d1 s).unique (L.hasFDerivAt.comp_hasDerivAt s (a1 s))
  rw [b1] at d2
  have b2 : ∀ s, g'' s = L (NormedSpace.exp (s • g) (g (g u₀))) := fun s => (d2 s).unique (L.hasFDerivAt.comp_hasDerivAt s (a2 s))
  refine ⟨_, _, a1, a2, fun s w' => ?_⟩
  have h5 := d3 s (pj f A B hAB hσ w') (pj f A B hAB hσ w').2
  rw [b2] at h5
  rw [blockB_symB, blockB_symB]
  have hk : f.Finvᵀ *ᵥ kv f.s0 0 = ds := f.hds.symm
  have hx : f.Finvᵀ *ᵥ kv 0 f.t0 = ξ := f.hξ.symm
  exact (congrArg₂ (fun k l => symB P k _ _ - symB P l _ _) hx hk).trans h5

/-- **What is read on a transverse block exists**: the frame, two transverse directions of equal sign, the recorded inertia form and the history. For `n = 2`
the premise that the block is unmarked (Theorem «Minimal spectral closure») gives the equal signs. -/
theorem FieldClause.exists_plane (C : FieldClause P R) (hq : ds ⬝ᵥ (P.G⁻¹ *ᵥ ds) ≠ 0) (hξ : Transverse P.G ds ξ)
    (hun : n = 2 → ∀ (f : Frame P.G ds ξ) (A B : Fin n), A ≠ B → UnmarkedBlock hODE !![f.σ (.inr A), 0; 0, f.σ (.inr B)]) :
    Nonempty (PlaneData P R ξ hξ) := by
  obtain ⟨f⟩ := exists_frame P.G_symm P.G_unit.ne_zero hq hξ
  obtain ⟨A, B, hAB, hp⟩ : ∃ A B : Fin n, A ≠ B ∧ (3 ≤ n → f.σ (.inr A) = f.σ (.inr B)) := by
    by_cases hn : 3 ≤ n
    · obtain ⟨A, B, h1, h2⟩ := exists_equal_sign_pair hn f.σ f.σ_sign
      exact ⟨A, B, h1, fun _ => h2⟩
    · exact ⟨P.A, P.B, P.hAB, fun h => absurd h hn⟩
  have hu := fun h => hun h f A B hAB
  exact ⟨{ f := f, A := A, B := B, hAB := hAB, pair := hp, unmarked := hu
           single_form := C.plane_form hξ f A B hAB (sign_eq f.σ_sign hAB hp hu)
           hhist := C.plane_hist hξ f A B hAB (sign_eq f.σ_sign hAB hp hu) }⟩

end QEG.PaperI.FieldBlock
