module

public import QEG.PaperI.ChartCarrier
public import QEG.PaperI.FramesWitness
public import QEG.PaperI.Witness

/-!
# Paper I: the realization on sections can be fulfilled

A `ChartSection` (`Witness.flatSection`), hence an `UnmarkedSection` and, with the cited theorems, a
`FlatRealization`: the flat carrier with a constant comparison `G₀`, on the configuration space of its values at
infinity, with the response `0`. The conditions of these structures are therefore consistent. The response of this
example is zero, so it is not an example of the structures that ask for a propagating block; that one is in `EHChain`.

* `metric_affine`: a diffeomorphism that carries a constant comparison to a constant comparison is affine.
-/

@[expose] public section

namespace QEG.PaperI.Witness

open Matrix QEG.TT QEG.PaperI.Symbol Hann QEG.FPGeneral

variable {n : ℕ}
local notation "W" n => EuclideanSpace ℝ (Idx n)
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The components of a tensor. -/
abbrev Comp (n : ℕ) := Fin (Fintype.card (Idx n × Idx n)) → ℂ

/-! ### Isometries of constant comparisons -/

/-- A smooth surjective-differential map that carries a constant nondegenerate symmetric form to a constant form has
zero second derivative. -/
theorem second_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g g₀ : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ a b, g a b = g b a) (hnd : ∀ a, (∀ b, g a b = 0) → a = 0) (f : E → E) (hf : ContDiff ℝ ∞' f)
    (hc : ∀ x v w, g (fderiv ℝ f x v) (fderiv ℝ f x w) = g₀ v w) (hsurj : ∀ x, Function.Surjective (fderiv ℝ f x)) (x : E) :
    fderiv ℝ (fderiv ℝ f) x = 0 := by
  have hd1 : ContDiff ℝ ∞' (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (hd1.differentiable (by simp) _).hasFDerivAt
  set S := fderiv ℝ (fderiv ℝ f) x
  have hsymm : ∀ u v, S u v = S v u := fun u v => (hf.contDiffAt.isSymmSndFDerivAt (by simp) : IsSymmSndFDerivAt ℝ f x) u v
  have key : ∀ u v w, g (S u v) (fderiv ℝ f x w) + g (fderiv ℝ f x v) (S u w) = 0 := by
    intro u v w
    have hv : HasFDerivAt (fun y => fderiv ℝ f y v) ((ContinuousLinearMap.apply ℝ E v).comp S) x :=
      (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x hD
    have hw : HasFDerivAt (fun y => fderiv ℝ f y w) ((ContinuousLinearMap.apply ℝ E w).comp S) x :=
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp x hD
    have h1 := (g.hasFDerivAt.comp x hv).clm_apply hw
    have h2 : (fun y => (g ∘ fun y => fderiv ℝ f y v) y (fderiv ℝ f y w)) = fun _ => g₀ v w := funext fun y => hc y v w
    rw [h2] at h1
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L u) (h1.unique (hasFDerivAt_const _ _))
    simp at h3
    linarith
  ext u v
  rw [ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply]
  refine hnd _ fun b => ?_
  obtain ⟨w, rfl⟩ := hsurj x b
  have a1 := key u v w
  have a2 := key v w u
  have a3 := key w u v
  rw [hs (fderiv ℝ f x v) (S u w)] at a1
  rw [hs (fderiv ℝ f x w) (S v u), hsymm v u] at a2
  rw [hs (fderiv ℝ f x u) (S w v), hsymm w v, hsymm w u] at a3
  linarith

theorem lin_jacW (φ : (W n) → (W n)) (x v : W n) : lin (jacW φ x) v = fderiv ℝ φ x v := by
  ext i
  have : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply, eq_comm]
  conv_rhs => rw [this, map_sum]
  simp only [map_smul]
  simp [lin, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, jacW_apply, mul_comm]

/-- **Isometries of constant comparisons are affine.** -/
theorem metric_affine {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) (G G₀ : Matrix (Idx n) (Idx n) ℝ) (hG : Gᵀ = G)
    (hG' : G.det ≠ 0) (h : ∀ x, (jacW φ x)ᵀ * G * jacW φ x = G₀) :
    ∃ (B Bi : Matrix (Idx n) (Idx n) ℝ) (c : W n), Bi * B = 1 ∧ φ = (fun x => lin B x + c) ∧ ψ = fun x => lin Bi (x - c) := by
  let bil : Matrix (Idx n) (Idx n) ℝ → (W n) →L[ℝ] (W n) →L[ℝ] ℝ := fun M => LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := W n) (F' := ℝ)).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun a b : W n => (a : Idx n → ℝ) ⬝ᵥ (M *ᵥ (b : Idx n → ℝ)))
        (fun a b c => by simp [add_dotProduct]) (fun r a b => by simp [smul_dotProduct])
        (fun a b c => by simp [mulVec_add, dotProduct_add]) (fun r a b => by simp [mulVec_smul, dotProduct_smul]))
  have hbil : ∀ M a b, bil M a b = (a : Idx n → ℝ) ⬝ᵥ (M *ᵥ (b : Idx n → ℝ)) := fun M a b => rfl
  have hdφ : Differentiable ℝ φ := hd.1.differentiable (by simp)
  have hdψ : Differentiable ℝ ψ := hd.2.1.differentiable (by simp)
  have hz := second_zero (bil G) (bil G₀) (fun a b => by
      rw [hbil, hbil, dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm])
    (fun a ha => by
      have h1 : a ᵥ* G = 0 := by
        funext j
        have := ha (EuclideanSpace.single j 1)
        rw [hbil, dotProduct_mulVec] at this
        simpa using this
      have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hG'
      have h2 : (a : Idx n → ℝ) = 0 := by
        have := congrArg (fun v => v ᵥ* G⁻¹) h1
        simpa [vecMul_vecMul, mul_nonsing_inv _ hu] using this
      ext i; exact congrFun h2 i)
    φ hd.1 (fun x v w => by
      rw [hbil, hbil, ← lin_jacW, ← lin_jacW, ← h x]
      have e : ∀ (M : Matrix (Idx n) (Idx n) ℝ) (v : W n), (lin M v : Idx n → ℝ) = M *ᵥ (v : Idx n → ℝ) := fun M v => rfl
      rw [e, e, mulVec_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_mulVec, ← vecMul_vecMul, ← vecMul_vecMul]
      simp only [Matrix.mul_assoc, vecMul_vecMul])
    (fun x v => by
      have h1 : fderiv ℝ (φ ∘ ψ) (φ x) = ContinuousLinearMap.id ℝ (W n) := by
        rw [show φ ∘ ψ = id from funext hd.2.2.1]; exact fderiv_id
      rw [fderiv_comp _ (hdφ _) (hdψ _), hd.2.2.2 x] at h1
      exact ⟨fderiv ℝ ψ (φ x) v, congrArg (fun L : (W n) →L[ℝ] (W n) => L v) h1⟩)
  have hconst : ∀ x, fderiv ℝ φ x = fderiv ℝ φ 0 := fun x =>
    is_const_of_fderiv_eq_zero ((hd.1.fderiv_right (m := ∞') (by simp)).differentiable (by simp)) hz x 0
  have hφ : ∀ x, φ x = lin (jacW φ 0) x + φ 0 := by
    intro x
    have h1 : ∀ y, fderiv ℝ (fun y => φ y - fderiv ℝ φ 0 y) y = 0 := fun y => by
      have : HasFDerivAt (fun y => φ y - fderiv ℝ φ 0 y) (fderiv ℝ φ y - fderiv ℝ φ 0) y :=
        (hdφ y).hasFDerivAt.sub (fderiv ℝ φ 0).hasFDerivAt
      rw [this.fderiv, hconst y, sub_self]
    have h2 : φ x - fderiv ℝ φ 0 x = φ 0 - fderiv ℝ φ 0 0 :=
      is_const_of_fderiv_eq_zero (hdφ.sub (fderiv ℝ φ 0).differentiable) h1 x 0
    rw [map_zero, sub_zero] at h2
    rw [lin_jacW, ← h2]; abel
  have hu : IsUnit (jacW φ 0).det := isUnit_iff_ne_zero.2 (jacW_det_ne hd 0)
  refine ⟨jacW φ 0, (jacW φ 0)⁻¹, φ 0, nonsing_inv_mul _ hu, funext hφ, funext fun x => ?_⟩
  have h3 : lin (jacW φ 0) (ψ x) = x - φ 0 := by
    have := hφ (ψ x); rw [hd.2.2.1] at this; exact eq_sub_of_add_eq this.symm
  rw [← h3, lin_comp, nonsing_inv_mul _ hu, lin_one]

/-! ### The configuration space of the values at infinity -/

noncomputable def TestS (n : ℕ) : Submodule ℝ (Fld n) where
  carrier := Test (W n) _
  add_mem' h k := ⟨h.1.add k.1, h.2.add k.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c h hh := ⟨contDiff_const.smul hh.1, hh.2.mono fun x hx h0 => hx (by simp [h0])⟩

noncomputable def cst (n : ℕ) : Comp n →ₗ[ℝ] Fld n where
  toFun v := fun _ => v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- a configuration space with the fields `constant + test` on which every affine relabelling acts continuously -/
theorem emb_exists : ∃ emb : Fld n →ₗ[ℝ] Comp n, (∀ v, emb (fun _ => v) = v) ∧ ∀ t ∈ Test (W n) _, emb t = 0 := by
  have hinj : LinearMap.ker ((TestS n).mkQ ∘ₗ cst n) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have h1 : cst n v ∈ TestS n := by simpa using hv
    by_contra hne
    have h2 : tsupport (cst n v) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => subset_tsupport _ ?_
      exact fun h => hne h
    have h3 : IsCompact (tsupport (cst n v)) := h1.2
    rw [h2] at h3
    exact noncompact_univ (W n) h3
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  refine ⟨L ∘ₗ (TestS n).mkQ, fun v => congrArg (fun T : Comp n →ₗ[ℝ] Comp n => T v) hL, fun t ht => ?_⟩
  have : (TestS n).mkQ t = 0 := by simpa using (show t ∈ TestS n from ht)
  rw [LinearMap.comp_apply, this, map_zero]

/-- The configurations of the example: the value at infinity of a regular section. -/
noncomputable def embW (n : ℕ) : Fld n →ₗ[ℝ] Comp n := (emb_exists (n := n)).choose

theorem embW_const (v : Comp n) : embW n (fun _ => v) = v := (emb_exists (n := n)).choose_spec.1 v

theorem embW_test {t : Fld n} (ht : t ∈ Test (W n) _) : embW n t = 0 := (emb_exists (n := n)).choose_spec.2 t ht

theorem smooth_ok (emb : Fld n →ₗ[ℝ] Comp n) (h2 : ∀ t ∈ Test (W n) _, emb t = 0) : SmoothFamilies emb := by
  intro H h' K hK hH hoff hder
  have hsl : ∀ t, ContDiff ℝ ∞' (H t) := fun t => hH.comp (contDiff_const.prodMk contDiff_id)
  have hc : ∀ t, emb (H t) = emb (H 0) := fun t => by
    rw [← sub_eq_zero, ← map_sub]
    refine h2 _ ⟨(hsl t).sub (hsl 0), HasCompactSupport.intro hK fun x hx => ?_⟩
    simp [hoff t x hx]
  have h0 : h' ∈ Test (W n) _ := by
    refine ⟨?_, HasCompactSupport.intro hK fun x hx => ?_⟩
    · have e : h' = fun x => fderiv ℝ (fun q : ℝ × (W n) => H q.1 q.2) (0, x) (1, 0) := by
        funext x
        have a1 : HasFDerivAt (fun q : ℝ × (W n) => H q.1 q.2) (fderiv ℝ (fun q : ℝ × (W n) => H q.1 q.2) (0, x)) (0, x) :=
          (hH.differentiable (by simp) _).hasFDerivAt
        have a2 : HasDerivAt (fun t : ℝ => (t, x)) ((1 : ℝ), (0 : W n)) 0 := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
        exact (hder x).unique (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × (W n) => H q.1 q.2) (f := fun t : ℝ => (t, x)) (0:ℝ) a1 a2)
      rw [e]
      exact ((hH.fderiv_right (m := ∞') (by simp)).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    · have : (fun t => H t x) = fun _ => H 0 x := funext fun t => hoff t x hx
      have h3 := hder x
      rw [this] at h3
      exact h3.unique (hasDerivAt_const _ _)
  rw [h2 _ h0, funext hc]
  exact hasDerivAt_const _ _

theorem contDiff_pullT {φ : (W n) → (W n)} (hφ : ContDiff ℝ ∞' φ) {t : Fld n} (ht : ContDiff ℝ ∞' t) :
    ContDiff ℝ ∞' (pullT φ t) := by
  have hJ : ∀ a b, ContDiff ℝ ∞' fun q : W n => jacW φ q a b := by
    intro a b
    simp only [jacW_apply]
    exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp ((hφ.fderiv_right (m := ∞') (by simp)).clm_apply contDiff_const)
  rw [contDiff_pi]
  intro i
  simp only [pullD, Matrix.mulVec, dotProduct, Pt, tmat]
  refine ContDiff.sum fun j _ => ContDiff.mul ?_ (contDiff_pi.1 (ht.comp hφ) j)
  exact Complex.ofRealCLM.contDiff.comp ((hJ _ _).mul (hJ _ _))

/-- A relabelling with compact support changes a constant tensor by a compactly supported variation. -/
theorem compact_const {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) {K : Set (W n)} (hK : IsCompact K)
    (hoff : ∀ x ∉ K, φ x = x) (v : Comp n) : (fun x => pullT φ (fun _ => v) x - v) ∈ Test (W n) _ := by
  refine ⟨(contDiff_pullT hd.1 contDiff_const).sub contDiff_const, HasCompactSupport.intro hK fun x hx => ?_⟩
  have h1 : φ =ᶠ[nhds x] fun y => y :=
    Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hoff y hy
  have h2 : jacW φ x = 1 := by
    rw [← jacW_id x]; unfold jacW; rw [h1.fderiv_eq]
  simp only [pullD, h2, Pt_one', Matrix.one_mulVec, sub_self]

theorem affine_const (B : Matrix (Idx n) (Idx n) ℝ) (c : W n) (v : Comp n) :
    pullT (fun x : W n => lin B x + c) (fun _ => v) = fun _ => Pt B *ᵥ v := by
  funext x; simp only [pullD, jacW_add_const (fun y => lin B y) c x, jacW_lin]

/-- A relabelling that carries constant tensors to regular sections preserves the regular sections. -/
theorem chartField_stable {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ)
    (h : ∀ v : Comp n, pullT φ (fun _ => v) ∈ ChartField n) : ∀ k ∈ ChartField n, pullT φ k ∈ ChartField n := by
  rintro k ⟨v, hv⟩
  have e : k = (fun _ => v) + fun x => k x - v := by funext x; simp
  rw [e, pullT_add]
  exact (ChartField n).add_mem (h v) (test_mem (test_pullT hd hv))

theorem emb_split {k : Fld n} {v : Comp n} (hv : (fun x => k x - v) ∈ Test (W n) _) : embW n k = v := by
  have e : k = (fun _ => v) + fun x => k x - v := by funext x; simp
  rw [e, map_add, embW_const, embW_test hv, add_zero]

/-- The action of an affine relabelling on the values at infinity. -/
noncomputable def ptE (B Bi : Matrix (Idx n) (Idx n) ℝ) (h : Bi * B = 1) : Comp n ≃L[ℝ] Comp n :=
  (LinearEquiv.ofLinear ((Matrix.mulVecLin (Pt B)).restrictScalars ℝ) ((Matrix.mulVecLin (Pt Bi)).restrictScalars ℝ)
    (LinearMap.ext fun v => by
      show Pt B *ᵥ (Pt Bi *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Pt_mul, h, Pt_one', Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      show Pt Bi *ᵥ (Pt B *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, ← Pt_mul, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 h, Pt_one',
        Matrix.one_mulVec])).toContinuousLinearEquiv

/-- An affine relabelling, with its inverse, preserves the regular sections and acts on the configurations. -/
theorem affine_ok {φ ψ : (W n) → (W n)} (hd : IsDiffeo φ ψ) (B Bi : Matrix (Idx n) (Idx n) ℝ) (c : W n)
    (hB : Bi * B = 1) (hφ : φ = fun x => lin B x + c) (hψ : ψ = fun x => lin Bi (x - c)) :
    (∀ h ∈ ChartField n, pullT φ h ∈ ChartField n ∧ pullT ψ h ∈ ChartField n) ∧
      ∃ T : Comp n ≃L[ℝ] Comp n, ∀ h ∈ ChartField n, T (embW n h) = embW n (pullT φ h) := by
  have hψ' : ψ = fun x => lin Bi x + -lin Bi c := by rw [hψ]; funext x; rw [map_sub, sub_eq_add_neg]
  have h1 := chartField_stable hd fun v => by rw [hφ, affine_const]; exact const_mem _
  have h2 := chartField_stable (⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩ : IsDiffeo ψ φ) fun v => by
    rw [hψ', affine_const]; exact const_mem _
  refine ⟨fun h hh => ⟨h1 h hh, h2 h hh⟩, ptE B Bi hB, ?_⟩
  rintro k ⟨v, hv⟩
  have e : k = (fun _ => v) + fun x => k x - v := by funext x; simp
  have e2 : embW n (pullT φ k) = Pt B *ᵥ v := by
    conv_lhs => rw [e, pullT_add, map_add, embW_test (test_pullT hd hv), add_zero, hφ, affine_const, embW_const]
  rw [emb_split hv, e2]; rfl

/-! ### The example -/

/-- The charts in which a constant comparison is constant are affine. -/
theorem chart_affine {G₀ : Matrix (Idx n) (Idx n) ℝ} (hs : G₀ᵀ = G₀) (hd : G₀.det ≠ 0) (C : GlobalFlatChart fun _ : W n => G₀) :
    ∃ (B Bi : Matrix (Idx n) (Idx n) ℝ) (c : W n), Bi * B = 1 ∧ C.ψ = (fun x => lin B x + c) ∧
      C.φ = fun x => lin Bi (x - c) := by
  refine metric_affine (⟨C.diffeo.2.1, C.diffeo.1, C.diffeo.2.2.2, C.diffeo.2.2.1⟩ : IsDiffeo C.ψ C.φ) G₀ C.G₀ hs hd fun x => ?_
  have h1 := C.flat
  rw [pullT_vecF, constField_eq_vecF] at h1
  exact congrFun (vecF_inj h1) x

theorem admissible_ok {G₀ : Matrix (Idx n) (Idx n) ℝ} (hs : G₀ᵀ = G₀) (hdet : G₀.det ≠ 0) {φ ψ : (W n) → (W n)}
    (hd : IsDiffeo φ ψ) (ha : Admissible (fun _ : W n => G₀) φ) :
    (∀ h ∈ ChartField n, pullT φ h ∈ ChartField n ∧ pullT ψ h ∈ ChartField n) ∧
      ∃ T : Comp n ≃L[ℝ] Comp n, ∀ h ∈ ChartField n, T (embW n h) = embW n (pullT φ h) := by
  rcases ha with ⟨K, hK, hoff⟩ | ⟨C, B, c, hB, hφ⟩
  · have hoff' : ∀ x ∉ K, ψ x = x := fun x hx => by
      have := hd.2.2.2 x; rwa [hoff x hx] at this
    have hd' : IsDiffeo ψ φ := ⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩
    refine ⟨fun h hh => ⟨chartField_stable hd (fun v => ⟨v, compact_const hd hK hoff v⟩) h hh,
      chartField_stable hd' (fun v => ⟨v, compact_const hd' hK hoff' v⟩) h hh⟩, ContinuousLinearEquiv.refl ℝ _, ?_⟩
    rintro k ⟨v, hv⟩
    have e : k = (fun _ => v) + fun x => k x - v := by funext x; simp
    have e2 : embW n (pullT φ k) = v := by
      conv_lhs => rw [e, pullT_add, map_add, embW_test (test_pullT hd hv), add_zero, emb_split (compact_const hd hK hoff v)]
    rw [emb_split hv, e2]; rfl
  · -- `φ` is an isometry up to a linear change, hence affine
    refine (fun h => ?_ : (∃ (B Bi : Matrix (Idx n) (Idx n) ℝ) (c : W n), Bi * B = 1 ∧ φ = (fun x => lin B x + c) ∧
      ψ = fun x => lin Bi (x - c)) → _) ?_
    · obtain ⟨B', Bi', c', h1, h2, h3⟩ := h
      exact affine_ok hd B' Bi' c' h1 h2 h3
    · obtain ⟨P, Pi, d, hP, h1, h2⟩ := chart_affine hs hdet C
      have hu : IsUnit B.det := isUnit_iff_ne_zero.2 hB
      have hφ' : φ = fun x => lin (P * (B * Pi)) x + (lin P (lin B (-lin Pi d) + c) + d) := by
        rw [hφ, h1, h2]; funext x
        simp only [Function.comp_apply, map_sub, map_add, map_neg, lin_comp, Matrix.mul_assoc]
        abel
      have hinv : (P * (B⁻¹ * Pi)) * (P * (B * Pi)) = 1 := by
        have hP' : P * Pi = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hP
        calc (P * (B⁻¹ * Pi)) * (P * (B * Pi)) = P * (B⁻¹ * ((Pi * P) * B)) * Pi := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hP, Matrix.one_mul, nonsing_inv_mul _ hu, Matrix.mul_one, hP']
      refine ⟨_, _, _, hinv, hφ', funext fun x => ?_⟩
      have h3 := hd.2.2.1 x
      rw [hφ'] at h3
      have h4 : lin (P * (B * Pi)) (ψ x) = x - (lin P (lin B (-lin Pi d) + c) + d) := by
        rw [eq_sub_iff_add_eq]; exact h3
      rw [← h4, lin_comp, hinv, lin_one]

theorem flat_sections {G₀ : Matrix (Idx n) (Idx n) ℝ} (hs : G₀ᵀ = G₀) (hdet : G₀.det ≠ 0) :
    RegularSections (fun _ : W n => G₀) (ChartField n) where
  carrier := by rw [← constField_eq_vecF]; exact constField_mem _
  test := fun _ ht => test_mem ht
  flat := fun C v => by
    obtain ⟨B, Bi, c, -, -, h2⟩ := chart_affine hs hdet C
    have : C.φ = fun x => lin Bi x + -lin Bi c := by rw [h2]; funext x; rw [map_sub, sub_eq_add_neg]
    rw [this, affine_const]; exact const_mem _

theorem zero_polyInt {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] : ∀ l : List C, polyInt (0 : C → C →L[ℝ] ℝ) l = 0
  | [] => rfl
  | [_] => rfl
  | p :: q :: l => by rw [polyInt, zero_polyInt (q :: l)]; simp [segInt]

theorem zero_single {C G : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [Group G] [MulAction G C] (Reg : Set C) :
    (carrierWorld Unit G (fun v : ℝ => v ^ 2) (0 : C → C →L[ℝ] ℝ) Reg).SingleSubstrate := by
  refine ratioWorld_single ?_ (fun _ s => s ^ 2) (fun _ s hs => pow_ne_zero 2 hs.ne') ?_
  · intro i
    fin_cases i
    · rintro (a : ℝ) (b : ℝ) (rfl : b = -a)
      exact neg_sq a
    · rintro a b -
      rfl
    · rintro ⟨l, hl⟩ ⟨m, hm⟩ -
      exact (zero_polyInt m).trans (zero_polyInt l).symm
  · intro i s
    fin_cases i
    · rintro (a : ℝ) (b : ℝ) _ (rfl : b = s • a)
      exact mul_pow s a 2
    · rintro a b _ -
      exact (mul_zero (s ^ 2)).symm
    · rintro ⟨l, hl⟩ ⟨m, hm⟩ _ -
      show polyInt (0 : C → C →L[ℝ] ℝ) m = s ^ 2 * polyInt (0 : C → C →L[ℝ] ℝ) l
      rw [zero_polyInt, zero_polyInt, mul_zero]

/-- **The carrier of the example.** -/
noncomputable def chartCarrier (n : ℕ) : ChartCarrier n where
  C := Comp n
  cg := inferInstance
  cs := inferInstance
  Sec := ChartField n
  emb := embW n
  Dist := Unit
  da := { smul := fun _ d => d, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  chg := fun _ => ()
  Bearer := Unit
  V := ℝ
  ng := inferInstance
  ns := inferInstance
  fd := inferInstance
  nt := inferInstance
  F v := v ^ 2
  F_cont := by fun_prop
  F_null := by simp
  F_ne := model.F_ne
  F_grade := model.F_grade
  resp := 0
  Reg := {0}ᶜ
  Reg_open := isOpen_compl_singleton
  Reg_cone := fun t ht G hG => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hG ⊢
    exact smul_ne_zero ht.ne' hG
  zero_not_reg := by simp
  resp_cont := continuousOn_const
  single := zero_single _

theorem zero_source {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] :
    (sourceWorld Unit (0 : C →L[ℝ] ℝ)).SingleSubstrate := by
  refine World.singleSubstrate_iff.2 ⟨⟨(), fun _ => rfl⟩, fun h x y _ => ?_⟩
  cases x <;> cases y <;> rfl

/-- **The flat section of the example.** -/
noncomputable def flatSection (G₀ : Matrix (Idx n) (Idx n) ℝ) (hs : G₀ᵀ = G₀) (hdet : G₀.det ≠ 0) :
    ChartSection (chartCarrier n) where
  Gbar := embW n (vecF fun _ => G₀)
  E' := 0
  resp_diff := hasFDerivAt_const _ _
  law := ⟨0, neg_zero.symm, zero_source⟩
  Gbar_reg := by
    show embW n (vecF fun _ => G₀) ≠ 0
    intro h0
    have h1 : (vecF fun _ : W n => G₀) = fun _ => vecF (fun _ : W n => G₀) 0 := rfl
    rw [h1, embW_const] at h0
    apply hdet
    have : G₀ = 0 := by
      ext a b
      have := congrFun h0 (eP (a, b))
      simpa [vecF] using this
    rw [this]; exact Matrix.det_zero
  Gf := fun _ => G₀
  Gf_smooth := fun _ _ => contDiff_const
  Gf_symm := fun _ => hs
  Gf_det := fun _ => hdet
  sec := rfl
  sections := flat_sections hs hdet
  stable := fun _ _ hd ha => (admissible_ok hs hdet hd ha).1
  cont := fun _ _ hd ha => (admissible_ok hs hdet hd ha).2
  smooth := smooth_ok (embW n) fun _ ht => embW_test ht
  single_frames := flat_frames_single G₀
  single_scale := by
    refine World.singleSubstrate_iff.2 ⟨⟨(), fun _ => rfl⟩, fun μ x y _ => ?_⟩
    have h1 : ∀ lam : {s : ℝ // 0 < s}, isometricNumber (fun _ : W n => G₀) μ lam = 1 := by
      intro lam
      unfold isometricNumber
      rw [if_pos]
      have hr : lam.1 / μ.1 ≠ 0 := (div_pos lam.2 μ.2).ne'
      have hB : ((lam.1 / μ.1)⁻¹ • (1 : Matrix (Idx n) (Idx n) ℝ)) * ((lam.1 / μ.1) • 1) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hr, one_smul]
      refine ⟨_, _, isDiffeo_affine _ _ hB 0, ?_⟩
      rw [pullT_vecF]
      congr 1; funext x
      rw [jacW_add_const, jacW_lin]
      have hμ : μ.1 ≠ 0 := μ.2.ne'
      simp only [Pi.smul_apply, transpose_smul, transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
        smul_smul]
      congr 1; field_simp
    exact (h1 x).trans (h1 y).symm

/-- **The realization on sections can be fulfilled.** -/
theorem section_nonempty (n : ℕ) : ∃ K : ChartCarrier n, Nonempty (ChartSection K) :=
  ⟨chartCarrier n, ⟨flatSection 1 (by simp) (by simp)⟩⟩

/-- **The flat realization can be fulfilled** (with the cited theorems from which it is derived). -/
theorem flat_nonempty (n : ℕ) (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow) :
    ∃ M : CarrierModel, Nonempty (FlatRealization M n) :=
  ⟨(chartCarrier n).model, ⟨(flatSection 1 (by simp) (by simp)).toUnmarked.toFlatRealization hI hCN hGF hCF⟩⟩

end QEG.PaperI.Witness
