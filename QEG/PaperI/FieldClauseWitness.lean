module

public import QEG.PaperI.FieldClause
public import QEG.PaperI.PlaneWitness

/-!
# Paper I: the return of the field block of the example satisfies the two sentences of the text

In `D = 4` with inertia `(1, 3)`: the return `Fr.ret` preserves the inertia form and its orbits are histories (`Fr.clause`), and every adapted frame has the two
transverse signs equal, so the transverse plane is an unmarked block (`Fr.unmarked`).
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock.RetWitness

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Symbol Hist Block PrimitiveRealization FieldReturn MeasureTheory

variable {ds : I4 → ℝ}

/-- `e^{sωJ} = cos(ωs) + sin(ωs)J` for `J² = −1` -/
theorem exp_quarter {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v)
    (ω s : ℝ) (v : V) : NormedSpace.exp (s • (ω • J)) v = Real.cos (s * ω) • v + Real.sin (s * ω) • J v := by
  let u : ℝ → V := fun s => Real.cos (s * ω) • v + Real.sin (s * ω) • J v
  have hu : ∀ s, HasDerivAt u ((ω • J) (u s)) s := fun s => by
    have h0 : HasDerivAt (fun s : ℝ => s * ω) ω s := by simpa using (hasDerivAt_id s).mul_const ω
    have h1 := (h0.cos.smul_const v).add (h0.sin.smul_const (J v))
    refine h1.congr_deriv ?_
    show _ = ω • J (Real.cos (s * ω) • v + Real.sin (s * ω) • J v)
    rw [map_add, map_smul, map_smul, hJ, smul_add, smul_smul, smul_smul, smul_neg, add_comm]
    congr 1
    · rw [mul_comm]
    · rw [← neg_smul]; congr 1; ring
  have hE := exp_apply_deriv (ω • J) v
  have hz : u 0 = v := by simp [u]
  have hz' : NormedSpace.exp ((0 : ℝ) • (ω • J)) v = v := by
    rw [zero_smul, NormedSpace.exp_zero]; rfl
  have hE' : ∀ s, HasDerivAt (fun s => NormedSpace.exp (s • (ω • J)) v) ((ω • J) (NormedSpace.exp (s • (ω • J)) v)) s := fun s => by
    refine (hE s).congr_deriv ?_
    have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
    have hc : Commute (ω • J) (NormedSpace.exp (s • (ω • J))) := ((Commute.refl (ω • J)).smul_right s).exp_right
    exact (congrArg (fun T : V →L[ℝ] V => T v) hc.eq).symm
  have := ODE_solution_unique_univ (v := fun _ x => (ω • J) x) (s := fun _ => Set.univ) (K := ‖ω • J‖₊) (t₀ := 0)
    (fun _ => ((ω • J).lipschitz).lipschitzOnWith) (fun s => ⟨hE' s, trivial⟩) (fun s => ⟨hu s, trivial⟩) (hz'.trans hz.symm)
  exact congrFun this s

/-- in `D = 4` the tensors of `W_ξ` are those of the helicity plane -/
theorem frame_plane {G : Matrix I4 I4 ℝ} {ξ : I4 → ℝ} (g : Frame G ds ξ) (hs0 : g.s0 ≠ 0) (ht0 : g.t0 ≠ 0) (hσ : g.σ (.inr 0) = g.σ (.inr 1))
    {w : TI 2} (hw : w ∈ polT G⁻¹ ds ξ) : ∃ v : EuclideanSpace ℝ (Fin 2), w = g.lift (polL 0 1 v) := by
  set P := g.Fᵀ * mI w * g.F with hP
  have hwP : w = g.lift P := (g.lift_back w).symm
  rw [hwP] at hw
  obtain ⟨h1, h2, h3, h4⟩ := (g.lift_mem P).1 hw
  have sg0 : ∀ μ, g.σ μ ≠ 0 := fun μ => by rcases g.σ_sign μ with h | h <;> rw [h] <;> norm_num
  have c0 : ∀ i, P i (.inl 0) = 0 := fun i => by
    have := congrFun h2 i
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, diagonal_apply] at this
    exact (this.resolve_right (not_or.2 ⟨sg0 _, hs0⟩))
  have c1 : ∀ i, P i (.inl 1) = 0 := fun i => by
    have := congrFun h3 i
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, diagonal_apply] at this
    exact (this.resolve_right (not_or.2 ⟨sg0 _, ht0⟩))
  have hsy : ∀ i j, P j i = P i j := fun i j => congrFun (congrFun h1 i) j
  have ht : P (.inr 1) (.inr 1) = -P (.inr 0) (.inr 0) := by
    simp [Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_two, c0, c1, Matrix.diagonal_mul] at h4
    rw [hσ, ← mul_add] at h4
    linarith [(mul_eq_zero.1 h4).resolve_left (sg0 _)]
  refine ⟨WithLp.toLp 2 ![P (.inr 0) (.inr 0), P (.inr 0) (.inr 1)], hwP.trans (congrArg g.lift ?_)⟩
  show P = polM 0 1 _ _
  ext i j
  have d0 := fun j => (hsy j (.inl 0)).trans (c0 j)
  have d1 := fun j => (hsy j (.inl 1)).trans (c1 j)
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;> simp [polM, single_apply, c0, c1, d0, d1, ht, hsy (.inr 0) (.inr 1)]

/-- the transverse signs of any adapted frame -/
theorem Fr.sign {G : Matrix I4 I4 ℝ} (f : Fr G ds) {ξ : I4 → ℝ} (g : Frame G ds ξ) (A : Fin 2) : g.σ (.inr A) = -f.s := by
  let v : I4 → ℝ := g.Finvᵀ *ᵥ Pi.single (.inr A) 1
  have hdot := fun x y => frame_dot G g.F g.Finv g.F_inv g.σ g.σ_sign g.frame x y
  have h1 : ds ⬝ᵥ (G⁻¹ *ᵥ v) = 0 := by
    have e : ds ⬝ᵥ (G⁻¹ *ᵥ v) = (g.Finvᵀ *ᵥ kv g.s0 0) ⬝ᵥ (G⁻¹ *ᵥ v) := congrArg (fun x => x ⬝ᵥ (G⁻¹ *ᵥ v)) g.hds
    rw [e, hdot]; simp [mulVec_diagonal, dotProduct, Pi.single_apply, kv]
  have h2 : v ⬝ᵥ (G⁻¹ *ᵥ v) = g.σ (.inr A) := by rw [hdot]; simp [mulVec_diagonal, dotProduct, Pi.single_apply]
  have hT : Transverse G ds v := ⟨h1, by rw [h2]; rcases g.σ_sign (.inr A) with h | h <;> rw [h] <;> norm_num⟩
  have h3 := f.k_sq hT
  have h4 := f.sq_pos hT
  rw [h2] at h3
  rcases f.hs with h5 | h5 <;> rcases g.σ_sign (.inr A) with h6 | h6 <;> rw [h5, h6] at h3 <;> rw [h5, h6] <;> first | (exfalso; linarith) | norm_num

theorem Fr.unmarked (hODE : Cited.ConstantCoefficientDimension) {G : Matrix I4 I4 ℝ} (f : Fr G ds) {ξ : I4 → ℝ} (g : Frame G ds ξ) (A B : Fin 2) :
    UnmarkedBlock hODE !![g.σ (.inr A), 0; 0, g.σ (.inr B)] := by
  rw [f.sign, f.sign]; exact definite_unmarked hODE (neg_ne_zero.2 f.s_ne)

set_option maxHeartbeats 1600000 in
/-- **The two sentences of the text hold for the return of the example.** -/
theorem Fr.clause {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel} [Unique M.Bearer]
    (P : PrimitiveRealization hODE M 2) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) (f : Fr P.G ds) : FieldClause P (f.ret M.Bearer) := by
  obtain ⟨cd, hcd, c, hc0, hc, -⟩ := P.tensor_pole_master hFFT hU
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- the quarter turn of `W_ξ`
  have hturn : ∀ ξ (hξ : Transverse P.G ds ξ), ∃ J : polT P.G⁻¹ ds ξ →L[ℝ] polT P.G⁻¹ ds ξ, (∀ w, (J w : TI 2) = lmR (f.J ⟨ξ, hξ⟩) w) ∧ ∀ w, J (J w) = -w := by
    intro ξ hξ
    let L : TI 2 →ₗ[ℝ] TI 2 :=
      { toFun := lmR (f.J ⟨ξ, hξ⟩)
        map_add' := fun a b => by ext p; simp [lmR, mI, Matrix.mul_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a b => by ext p; simp [lmR, mI, Matrix.mul_apply]; ring }
    refine ⟨LinearMap.toContinuousLinearMap (L.restrict (f.turn.mem ⟨ξ, hξ⟩)), fun w => rfl, fun w => Subtype.ext (f.turn.sq ⟨ξ, hξ⟩ w.1 w.2)⟩
  have hret : ∀ ξ (hξ : Transverse P.G ds ξ) (J : polT P.G⁻¹ ds ξ →L[ℝ] polT P.G⁻¹ ds ξ), (∀ w, (J w : TI 2) = lmR (f.J ⟨ξ, hξ⟩) w) →
      ∀ a b w, ((f.ret M.Bearer).retBlock ξ hξ).H.Ret a b w = Real.cos ((b - a) * f.freq ⟨ξ, hξ⟩) • w + Real.sin ((b - a) * f.freq ⟨ξ, hξ⟩) • J w := by
    intro ξ hξ J hJ a b w
    refine Subtype.ext ?_
    refine (fieldReturn_mode f.turn f.freq M.Bearer f.hq f.Gi_symm ξ hξ a b w).trans ?_
    show Real.cos ((b - a) * _) • (w : TI 2) + Real.sin ((b - a) * _) • lmR (f.J ⟨ξ, hξ⟩) w = Real.cos _ • (w : TI 2) + Real.sin _ • (J w : TI 2)
    rw [hJ]
  -- the forms on `W_ξ`
  have hform : ∀ ξ (hξ : Transverse P.G ds ξ), ∃ (m : ℝ) (N : polT P.G⁻¹ ds ξ → polT P.G⁻¹ ds ξ → ℝ),
      (∀ v w : polT P.G⁻¹ ds ξ, symB P ds v w = m * N v w) ∧ (∀ v w : polT P.G⁻¹ ds ξ, symB P ξ v w = -(m * f.freq ⟨ξ, hξ⟩ ^ 2) * N v w) ∧
      (∀ J : polT P.G⁻¹ ds ξ →L[ℝ] polT P.G⁻¹ ds ξ, (∀ w, (J w : TI 2) = lmR (f.J ⟨ξ, hξ⟩) w) → ∀ x y v w,
        N (x • v + y • J v) (x • w + y • J w) = (x ^ 2 + y ^ 2) * N v w) ∧ ∀ (x : ℝ) v w, N (x • v) w = x * N v w := by
    intro ξ hξ
    obtain ⟨g, g1, g2, g3, hJg⟩ := f.adapted ξ hξ
    have hσ : g.σ (.inr 0) = g.σ (.inr 1) := by rw [f.sign, f.sign]
    have ht0 : g.t0 ≠ 0 := by rw [g3]; exact (Real.sqrt_pos.2 (f.sq_pos hξ)).ne'
    have hs0 : g.s0 ≠ 0 := by rw [g2]; exact f.d0_ne
    choose V hV using fun w : polT P.G⁻¹ ds ξ => frame_plane g hs0 ht0 hσ w.2
    have hBf := fun a b w w' => P.blockB_eq cd hcd c hc g.F g.Finv g.F_inv g.σ g.σ_sign g.frame 0 1 h01 hσ a b w w'
    have hk : g.Finvᵀ *ᵥ kv g.s0 0 = ds := g.hds.symm
    have hx : g.Finvᵀ *ᵥ kv 0 g.t0 = ξ := g.hξ.symm
    have e0 : g.σ (.inl 0) = f.s := by rw [g1]; rfl
    have e1 : g.σ (.inl 1) = -f.s := by rw [g1]; rfl
    have hω2 : f.freq ⟨ξ, hξ⟩ ^ 2 * g.s0 ^ 2 = g.t0 ^ 2 := by
      rw [g2, g3, Fr.freq, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 f.d0_ne)]
    have lin : ∀ (J : polT P.G⁻¹ ds ξ →L[ℝ] polT P.G⁻¹ ds ξ), (∀ w, (J w : TI 2) = lmR (f.J ⟨ξ, hξ⟩) w) → ∀ (x y : ℝ) v,
        V (x • v + y • J v) = x • V v + y • WithLp.toLp 2 ![-V v 1, V v 0] := by
      intro J hJ x y v
      refine polL_inj 0 1 h01 (g.lift_inj ?_)
      rw [← hV]
      show x • (v : TI 2) + y • (J v : TI 2) = _
      rw [hJ, hV v, hJg (V v) (WithLp.toLp 2 ![-V v 1, V v 0]) rfl rfl, map_add, map_smul, map_smul, map_add, map_smul, map_smul, ← hV v]
    refine ⟨-(2 * c * (f.s * g.s0 ^ 2)), fun v w => V v 0 * V w 0 + V v 1 * V w 1, fun v w => ?_, fun v w => ?_, fun J hJ x y v w => ?_, fun x v w => ?_⟩
    · have h := blockB_symB P g 0 1 g.s0 0 (V v) (V w)
      rw [hBf, ← hV, ← hV, e0, e1] at h
      refine (congrArg (fun k => symB P k _ _) hk).symm.trans (h.symm.trans ?_)
      ring
    · have h := blockB_symB P g 0 1 0 g.t0 (V v) (V w)
      rw [hBf, ← hV, ← hV, e0, e1] at h
      refine (congrArg (fun k => symB P k _ _) hx).symm.trans (h.symm.trans ?_)
      linear_combination (-(2 * c * f.s) * (V v 0 * V w 0 + V v 1 * V w 1)) * hω2
    · beta_reduce; rw [lin J hJ, lin J hJ]
      simp
      ring
    · have h : V (x • v) = x • V v := by
        refine polL_inj 0 1 h01 (g.lift_inj ?_)
        rw [← hV, map_smul, map_smul, ← hV v]; rfl
      beta_reduce; rw [h]; simp; ring
  refine ⟨fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · obtain ⟨J, hJ, -⟩ := hturn ξ hξ
    obtain ⟨m, N, hN, -, hr, -⟩ := hform ξ hξ
    refine World.singleSubstrate_iff.2 ⟨⟨(default : M.Bearer), fun x : M.Bearer => Unique.eq_default x⟩, ?_⟩
    rintro ⟨⟨a, b⟩, v, w⟩ x y -
    have key : symB P ds (((f.ret M.Bearer).retBlock ξ hξ).H.Ret a b v) (((f.ret M.Bearer).retBlock ξ hξ).H.Ret a b w) = symB P ds v w := by
      rw [hN, hN, hret ξ hξ J hJ, hret ξ hξ J hJ, hr J hJ, Real.cos_sq_add_sin_sq, one_mul]
    cases x <;> cases y
    · rfl
    · exact key.symm
    · exact key
    · rfl
  · obtain ⟨J, hJ, hJ2⟩ := hturn ξ hξ
    obtain ⟨m, N, hN, hN', -, hNs⟩ := hform ξ hξ
    set ω := f.freq ⟨ξ, hξ⟩
    refine ⟨OrderIso.refl ℝ, fun a b c d w h => ?_, fun w => ?_⟩
    · have h' : b - a = d - c := h
      rw [hret ξ hξ J hJ, hret ξ hξ J hJ, h']
    · have he : (fun s => (((f.ret M.Bearer).retBlock ξ hξ).H.Ret ((OrderIso.refl ℝ).symm 0) ((OrderIso.refl ℝ).symm s) w : TI 2)) =
          fun s => (NormedSpace.exp (s • (ω • J)) w : TI 2) := funext fun s => by
        rw [exp_quarter J hJ2, hret ξ hξ J hJ]
        have h0 : ((OrderIso.refl ℝ).symm s : ℝ) - (OrderIso.refl ℝ).symm 0 = s := sub_zero s
        rw [h0]
      rw [he]
      let i : polT P.G⁻¹ ds ξ →L[ℝ] TI 2 := (polT P.G⁻¹ ds ξ).subtypeL
      refine ⟨fun s => i (NormedSpace.exp (s • (ω • J)) ((ω • J) w)), fun s => i (NormedSpace.exp (s • (ω • J)) ((ω • J) ((ω • J) w))),
        fun s => i.hasFDerivAt.comp_hasDerivAt s (exp_apply_deriv (ω • J) w s),
        fun s => i.hasFDerivAt.comp_hasDerivAt s (exp_apply_deriv (ω • J) _ s), fun s w' hw' => ?_⟩
      have h2 : (ω • J) ((ω • J) w) = (-(ω ^ 2)) • w := by
        show ω • J (ω • J w) = _
        rw [map_smul, hJ2, smul_smul, smul_neg, ← neg_smul]; congr 1; ring
      beta_reduce
      rw [h2, map_smul]
      change symB P ξ (NormedSpace.exp (s • (ω • J)) w : polT P.G⁻¹ ds ξ) (⟨w', hw'⟩ : polT P.G⁻¹ ds ξ) -
        symB P ds ((-(ω ^ 2)) • NormedSpace.exp (s • (ω • J)) w : polT P.G⁻¹ ds ξ) (⟨w', hw'⟩ : polT P.G⁻¹ ds ξ) = 0
      have e1 := hN' (NormedSpace.exp (s • (ω • J)) w) ⟨w', hw'⟩
      have e2 := hN ((-(ω ^ 2)) • NormedSpace.exp (s • (ω • J)) w) ⟨w', hw'⟩
      refine (congrArg₂ (· - ·) e1 e2).trans ?_
      rw [hNs]; ring

end QEG.PaperI.FieldBlock.RetWitness
