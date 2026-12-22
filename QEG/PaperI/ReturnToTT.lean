module

public import QEG.PaperI.ReturnToMode

@[expose] public section

/-!
# Paper I, Prop. «Formal content of the reflexive clause» ⇒ the data of the full TT block

The generator, the group `R(s) = exp(sA)`, the preservation of the block by `A` and the continuous
`±1` character of the rotations used by `TTModeData` are obtained from the history return of the block:

* the generator from `BlockReturn.exists_generator` (Hölder; one-parameter groups);
* `A` preserves the block because the returns do and subspaces are closed (`generator_preserves`);
* the return is natural under a rotation `Q ∈ SO(n)` up to the orientation of the history (reversal
  is unmarked, clause (e)); this gives `A(QhQᵀ) = χ(Q) Q(Ah)Qᵀ` with `χ(Q) = ±1` (`generator_sign`);
* the continuity of `χ` and `χ(1) = 1` are derived (`character_continuous`): where `A h ≠ 0`,
  `χ(Q) = ⟨A(QhQᵀ), Q(Ah)Qᵀ⟩ / |Ah|²`.
-/

namespace QEG.PaperI

open Matrix Block Density Hist QEG.TT

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

/-! ### Generators of one-parameter groups on a finite-dimensional space -/

section Generator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exp_apply_deriv (A : E →L[ℝ] E) (w : E) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) w) (NormedSpace.exp (s • A) (A w)) s := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s w)
  simpa using this

theorem exp_apply_deriv0 (A : E →L[ℝ] E) (w : E) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) w) (A w) 0 := by
  have := exp_apply_deriv A w 0
  simpa using this

/-- A generator preserves every subspace preserved by its group. -/
theorem generator_preserves (A : E →L[ℝ] E) (S : Submodule ℝ E)
    (h : ∀ (r : ℝ), ∀ w ∈ S, NormedSpace.exp (r • A) w ∈ S) : ∀ w ∈ S, A w ∈ S := by
  intro w hw
  have hcl : IsClosed (S : Set E) := S.isClosed_of_finiteDimensional
  refine hcl.mem_of_tendsto (exp_apply_deriv0 A w).tendsto_slope_zero
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [zero_add, zero_smul, NormedSpace.exp_zero]
  exact S.smul_mem _ (S.sub_mem (h t w hw) hw)

/-- **The sign of the generator under a map natural up to orientation.** -/
theorem generator_sign (A L : E →L[ℝ] E) (S : Submodule ℝ E)
    (h : (∀ (r : ℝ), ∀ w ∈ S, NormedSpace.exp (r • A) (L w) = L (NormedSpace.exp (r • A) w)) ∨
      ∀ (r : ℝ), ∀ w ∈ S, NormedSpace.exp (r • A) (L w) = L (NormedSpace.exp ((-r) • A) w)) :
    (∀ w ∈ S, A (L w) = L (A w)) ∨ ∀ w ∈ S, A (L w) = -L (A w) := by
  rcases h with h | h
  · refine Or.inl fun w hw => ?_
    have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (exp_apply_deriv0 A w)
    exact (exp_apply_deriv0 A (L w)).unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => h r w hw))
  · refine Or.inr fun w hw => ?_
    have hn : HasDerivAt (fun r : ℝ => NormedSpace.exp ((-r) • A) w) (-(A w)) 0 := by
      have h0 : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • A) w) (A w) (-(0 : ℝ)) := by
        rw [neg_zero]; exact exp_apply_deriv0 A w
      have := h0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using this
    have h2 := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hn
    have h3 := (exp_apply_deriv0 A (L w)).unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => h r w hw))
    rw [h3, map_neg]

/-- **The character of a family of isometries is continuous, derived.** -/
theorem character_continuous {X : Type*} [TopologicalSpace X] (A : E →L[ℝ] E) (S : Submodule ℝ E)
    (ρ : X → E → E) (hρc : ∀ w, Continuous fun Q => ρ Q w) (hρ0 : ∀ Q, ρ Q 0 = 0) (Ks : Set X)
    (hρn : ∀ Q ∈ Ks, ∀ w, ‖ρ Q w‖ = ‖w‖) (e : X) (he : ∀ w, ρ e w = w)
    (h : ∀ Q ∈ Ks, (∀ w ∈ S, A (ρ Q w) = ρ Q (A w)) ∨ ∀ w ∈ S, A (ρ Q w) = -ρ Q (A w)) :
    ∃ χ : X → ℝ, Continuous χ ∧ (∀ Q ∈ Ks, χ Q = 1 ∨ χ Q = -1) ∧ χ e = 1 ∧
      ∀ Q ∈ Ks, ∀ w ∈ S, A (ρ Q w) = χ Q • ρ Q (A w) := by
  by_cases h0 : ∀ w ∈ S, A w = 0
  · refine ⟨fun _ => 1, continuous_const, fun _ _ => Or.inl rfl, rfl, fun Q hQ w hw => ?_⟩
    rcases h Q hQ with h1 | h1 <;> rw [h1 w hw, h0 w hw, hρ0] <;> simp
  · push Not at h0
    obtain ⟨w₀, hw₀, hne⟩ := h0
    have hN0 : ‖A w₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    let χ : X → ℝ := fun Q => inner ℝ (A (ρ Q w₀)) (ρ Q (A w₀)) / ‖A w₀‖ ^ 2
    have hval : ∀ Q ∈ Ks, (χ Q = 1 ∧ ∀ w ∈ S, A (ρ Q w) = ρ Q (A w)) ∨
        (χ Q = -1 ∧ ∀ w ∈ S, A (ρ Q w) = -ρ Q (A w)) := by
      intro Q hQ
      rcases h Q hQ with h1 | h1
      · refine Or.inl ⟨?_, h1⟩
        simp only [χ, h1 w₀ hw₀, real_inner_self_eq_norm_sq, hρn Q hQ, div_self hN0]
      · refine Or.inr ⟨?_, h1⟩
        simp only [χ, h1 w₀ hw₀, inner_neg_left, real_inner_self_eq_norm_sq, hρn Q hQ, neg_div,
          div_self hN0]
    refine ⟨χ, ?_, fun Q hQ => (hval Q hQ).imp And.left And.left, ?_, fun Q hQ w hw => ?_⟩
    · exact ((A.continuous.comp (hρc w₀)).inner (hρc (A w₀))).div_const _
    · simp only [χ, he, real_inner_self_eq_norm_sq, div_self hN0]
    · rcases hval Q hQ with ⟨e, h1⟩ | ⟨e, h1⟩
      · rw [e, one_smul]; exact h1 w hw
      · rw [e, neg_one_smul]; exact h1 w hw

end Generator

/-! ### The tensors of the transverse space as a Euclidean space -/

variable {n : ℕ}

/-- The tensors `h_{AB}` of the transverse space with the Euclidean norm `Σ h_{AB}²`. -/
abbrev TE (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin n)

/-- The matrix of a tensor. -/
def toM : TE n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun w := Matrix.of fun i j => w (i, j)
  invFun h := WithLp.toLp 2 fun p => h p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem toM_apply (w : TE n) (i j) : toM w i j = w (i, j) := rfl

theorem norm_sq_toM (w : TE n) : ‖w‖ ^ 2 = ((toM w)ᵀ * toM w).trace := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_apply, toM_apply, Real.norm_eq_abs, sq_abs, sq]

/-- The rotation of tensors `h ↦ Q h Qᵀ`. -/
noncomputable def rotT (Q : Matrix (Fin n) (Fin n) ℝ) : TE n →L[ℝ] TE n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => toM.symm (Q * toM w * Qᵀ)
      map_add' := fun a b => by rw [map_add, Matrix.mul_add, Matrix.add_mul, map_add]
      map_smul' := fun c a => by simp }

theorem toM_rotT (Q : Matrix (Fin n) (Fin n) ℝ) (w : TE n) :
    toM (rotT Q w) = Q * toM w * Qᵀ := toM.apply_symm_apply _

theorem rotT_norm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ)
    (w : TE n) : ‖rotT Q w‖ = ‖w‖ := by
  have hQ1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' (Fin n) ℝ).mp
    (mem_specialOrthogonalGroup_iff.mp hQ).1
  have h : ‖rotT Q w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [norm_sq_toM, norm_sq_toM, toM_rotT,
      show (Q * toM w * Qᵀ)ᵀ * (Q * toM w * Qᵀ) = Q * ((toM w)ᵀ * (Qᵀ * Q) * toM w * Qᵀ) by
        simp [transpose_mul, Matrix.mul_assoc], hQ1, Matrix.mul_one, trace_mul_comm,
      Matrix.mul_assoc, hQ1, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem rotT_continuous (w : TE n) : Continuous fun Q : Matrix (Fin n) (Fin n) ℝ => rotT Q w := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  have hc : Continuous fun Q : Matrix (Fin n) (Fin n) ℝ => Q * toM w * Qᵀ :=
    (continuous_id.matrix_mul continuous_const).matrix_mul continuous_id.matrix_transpose
  exact hc.matrix_elem p.1 p.2

/-- The traceless symmetric tensors. -/
def ttS (n : ℕ) : Submodule ℝ (TE n) where
  carrier := {w | (toM w)ᵀ = toM w ∧ (toM w).trace = 0}
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨by rw [map_add, transpose_add, h1, h3], by rw [map_add, trace_add, h2, h4, add_zero]⟩
  zero_mem' := ⟨by rw [map_zero, transpose_zero], by rw [map_zero, trace_zero]⟩
  smul_mem' := by
    rintro c a ⟨h1, h2⟩
    exact ⟨by rw [map_smul, transpose_smul, h1], by rw [map_smul, trace_smul, h2, smul_zero]⟩

/-- An endomorphism of tensors read on matrices. -/
noncomputable def onM (L : TE n →L[ℝ] TE n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap (toM.toLinearMap ∘ₗ L.toLinearMap ∘ₗ toM.symm.toLinearMap)

theorem onM_apply (L : TE n →L[ℝ] TE n) (h : Matrix (Fin n) (Fin n) ℝ) :
    onM L h = toM (L (toM.symm h)) := rfl

/-- Reading tensors as matrices preserves derivatives. -/
theorem toM_deriv {f : ℝ → TE n} {f' : TE n} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun s => toM (f s)) (toM f') s :=
  (LinearMap.toContinuousLinearMap (toM (n := n)).toLinearMap).hasFDerivAt.comp_hasDerivAt s h

namespace PrimitiveRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- **The history return of the full transverse traceless block**: an adapted sign frame, and the
return of the block (Proposition «Formal content of the reflexive clause»), which preserves the
block, is natural under the transverse rotations up to the unmarked orientation of the history
(clause (e)), and whose orbits are histories of the block in some normalization of the additive
coordinate. -/
structure TTReturnData (ds ξ : Idx n → ℝ) where
  F : Matrix (Idx n) (Idx n) ℝ
  Finv : Matrix (Idx n) (Idx n) ℝ
  F_inv : Finv * F = 1
  σ : Idx n → ℝ
  σ_sign : ∀ μ, σ μ = 1 ∨ σ μ = -1
  frame : Fᵀ * R.G * F = diagonal σ
  s0 : ℝ
  t0 : ℝ
  hds : ds = Finvᵀ *ᵥ kv s0 0
  hξ : ξ = Finvᵀ *ᵥ kv 0 t0
  BR : BlockReturn (TE n)
  pres : ∀ a b, ∀ w ∈ ttS n, BR.H.Ret a b w ∈ ttS n
  nat_R : ∀ Q ∈ specialOrthogonalGroup (Fin n) ℝ,
    (∀ a b, ∀ w ∈ ttS n, BR.H.Ret a b (rotT Q w) = rotT Q (BR.H.Ret a b w)) ∨
      ∀ a b, ∀ w ∈ ttS n, BR.H.Ret a b (rotT Q w) = rotT Q (BR.H.Ret b a w)
  hhist : ∀ (t : ℝ ≃o ℝ) (Gen : TE n →L[ℝ] TE n),
    (∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) →
    ∃ κ : ℝ, ∀ w ∈ ttS n,
      R.IsTTHistory Finv s0 t0 fun s => toM (NormedSpace.exp (s • (κ • Gen)) w)

variable {R}

/-- **The data of the TT block obtained from its return.** -/
theorem TTReturnData.exists_mode (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (TE n))
    {ds ξ : Idx n → ℝ} (rd : R.TTReturnData ds ξ) :
    ∃ md : R.TTModeData ds ξ, md.F = rd.F ∧ md.σ = rd.σ ∧ ∃ A : TE n →L[ℝ] TE n,
      md.Ag = onM A ∧ ∀ s, md.Rr s = onM (NormedSpace.exp (s • A)) := by
  obtain ⟨t, Gen, hrep⟩ := rd.BR.exists_generator hH hO
  obtain ⟨κ, hh⟩ := rd.hhist t Gen hrep
  have hexp : ∀ (s : ℝ) w, NormedSpace.exp (s • (κ • Gen)) w =
      rd.BR.H.Ret (t.symm 0) (t.symm (s * κ)) w := fun s w => by
    rw [smul_smul, rd.BR.exp_eq_ret t Gen hrep]
  have hexp' : ∀ (s : ℝ) w, NormedSpace.exp ((-s) • (κ • Gen)) w =
      rd.BR.H.Ret (t.symm (s * κ)) (t.symm 0) w := fun s w => by
    rw [hrep, smul_smul]; simp
  have hpresE : ∀ (r : ℝ), ∀ w ∈ ttS n, NormedSpace.exp (r • (κ • Gen)) w ∈ ttS n :=
    fun r w hw => by rw [hexp]; exact rd.pres _ _ w hw
  have hpresA := generator_preserves (κ • Gen) (ttS n) hpresE
  have hsign : ∀ Q ∈ (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)),
      (∀ w ∈ ttS n, (κ • Gen) (rotT Q w) = rotT Q ((κ • Gen) w)) ∨
        ∀ w ∈ ttS n, (κ • Gen) (rotT Q w) = -rotT Q ((κ • Gen) w) := by
    intro Q hQ
    refine generator_sign (κ • Gen) (rotT Q) (ttS n) ?_
    rcases rd.nat_R Q hQ with h | h
    · exact Or.inl fun r w hw => by rw [hexp, hexp, h _ _ w hw]
    · exact Or.inr fun r w hw => by rw [hexp, hexp', h _ _ w hw]
  obtain ⟨χ, hc, hv, h1, hnat⟩ := character_continuous (κ • Gen) (ttS n) (fun Q w => rotT Q w)
    rotT_continuous (fun Q => map_zero _) _ (fun Q hQ w => rotT_norm hQ w) 1
    (fun w => toM.injective (by rw [toM_rotT]; simp)) hsign
  have hmem : ∀ h : Matrix (Fin n) (Fin n) ℝ, IsTT h → toM.symm h ∈ ttS n := fun h hh' => by
    refine ⟨?_, ?_⟩ <;> rw [toM.apply_symm_apply]
    exacts [hh'.1, hh'.2]
  refine ⟨{
    F := rd.F
    Finv := rd.Finv
    F_inv := rd.F_inv
    σ := rd.σ
    σ_sign := rd.σ_sign
    frame := rd.frame
    s0 := rd.s0
    t0 := rd.t0
    hds := rd.hds
    hξ := rd.hξ
    Rr := fun s => onM (NormedSpace.exp (s • (κ • Gen)))
    Ag := onM (κ • Gen)
    hR0 := ?_
    hgen := fun s w => ?_
    Rpres := fun s h hh' => hpresE s _ (hmem h hh')
    Apres := fun h hh' => hpresA _ (hmem h hh')
    hist := fun h hh' => hh _ (hmem h hh')
    χ := χ
    hχc := hc.continuousOn
    hχv := hv
    hχ1 := h1
    hnat := fun Q hQ h hs ht => ?_ }, rfl, rfl, κ • Gen, rfl, fun _ => rfl⟩
  · ext1 h
    rw [onM_apply, zero_smul, NormedSpace.exp_zero]
    exact toM.apply_symm_apply h
  · have h2 := toM_deriv (exp_apply_deriv (κ • Gen) (toM.symm w) s)
    have h3 : toM.symm (onM (κ • Gen) w) = (κ • Gen) (toM.symm w) := by
      rw [onM_apply, toM.symm_apply_apply]
    have h4 : onM (NormedSpace.exp (s • (κ • Gen))) (onM (κ • Gen) w) =
        toM (NormedSpace.exp (s • (κ • Gen)) ((κ • Gen) (toM.symm w))) := by
      rw [onM_apply, h3]
    rw [h4]; exact h2
  · have h2 := hnat Q hQ _ (hmem h ⟨hs, ht⟩)
    have h3 : rotT Q (toM.symm h) = toM.symm (Q * h * Qᵀ) := toM.injective (by
      rw [toM_rotT, toM.apply_symm_apply, toM.apply_symm_apply])
    rw [onM_apply, onM_apply, ← h3, h2, map_smul, toM_rotT]

/-- The data of the TT block chosen from the return. -/
noncomputable def TTReturnData.toMode (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (TE n)) {ds ξ : Idx n → ℝ} (rd : R.TTReturnData ds ξ) :
    R.TTModeData ds ξ :=
  (rd.exists_mode hH hO).choose

end PrimitiveRealization

end QEG.PaperI
