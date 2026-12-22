module

public import QEG.PaperI.ReturnToMode

@[expose] public section

/-!
# Paper I, Prop. «Formal content of the reflexive clause» ⇒ the data of the full TT block

The generator, the group `R(s) = exp(sA)`, the preservation of the block by `A` and the continuous
`±1` character of the rotations used by `TTModeData` are obtained from the history return of the block:

* the generator from `BlockReturn.exists_generator` (Hölder; one-parameter groups);
* the return is one of the block itself, and its generator is read on all tensors (`exp_intertwine`);
* the return is natural under a rotation `Q ∈ SO(n)` up to the orientation of the history (reversal
  is unmarked, clause (e)); this gives `A(QhQᵀ) = χ(Q) Q(Ah)Qᵀ` with `χ(Q) = ±1` (`generator_sign`);
* the continuity of `χ` and `χ(1) = 1` are derived (`character_continuous`): where `A h ≠ 0`,
  `χ(Q) = ⟨A(QhQᵀ), Q(Ah)Qᵀ⟩ / |Ah|²`.
-/

namespace QEG.PaperI

open Matrix Block Density Hist QEG.TT

attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace

variable {n : ℕ}

namespace PrimitiveRealization

variable {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- **The history return of the full transverse traceless block**: an adapted sign frame, and the
return of the block (Proposition «Formal content of the reflexive clause»), natural under the transverse
rotations up to the unmarked orientation of the history (clause (e)), with one returned datum whose orbit is
a history of the block in some normalization of the additive coordinate. -/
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
  /-- The return of the block: the configuration of the returned datum evolves by automorphisms of the
  block. -/
  BR : BlockReturn M.Bearer (ttS n)
  nat_R : ∀ Q (hQ : Q ∈ specialOrthogonalGroup (Fin n) ℝ),
    (∀ a b, ∀ w : ttS n, (BR.H.Ret a b ⟨rotT Q w, rotT_mem hQ w.2⟩ : TE n) = rotT Q (BR.H.Ret a b w)) ∨
      ∀ a b, ∀ w : ttS n, (BR.H.Ret a b ⟨rotT Q w, rotT_mem hQ w.2⟩ : TE n) = rotT Q (BR.H.Ret b a w)
  /-- One returned datum is a history of the block. -/
  hhist : ∀ (t : ℝ ≃o ℝ) (Gen : ttS n →L[ℝ] ttS n),
    (∀ a b w, BR.H.Ret a b w = NormedSpace.exp ((t b - t a) • Gen) w) →
    ∃ κ : ℝ, 0 < κ ∧ ∃ w : ttS n, w ≠ 0 ∧
      R.IsTTHistory Finv s0 t0 fun s => toM (NormedSpace.exp (s • (κ • Gen)) w : TE n)

variable {R}

/-- **The data of the TT block obtained from its return.** -/
theorem TTReturnData.exists_mode (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (ttS n))
    {ds ξ : Idx n → ℝ} (rd : R.TTReturnData ds ξ) :
    ∃ md : R.TTModeData ds ξ, md.F = rd.F ∧ md.σ = rd.σ ∧ ∃ A : TE n →L[ℝ] TE n,
      md.Ag = onM A ∧ ∀ s, md.Rr s = onM (NormedSpace.exp (s • A)) := by
  obtain ⟨t, Gen, hrep⟩ := rd.BR.exists_generator hH hO
  obtain ⟨κ, -, w₀, hw₀, hh⟩ := rd.hhist t Gen hrep
  -- the generator, extended by zero to the orthogonal complement of the block
  let A : TE n →L[ℝ] TE n := (ttS n).subtypeL ∘L (κ • Gen) ∘L (ttS n).orthogonalProjection
  have hA : ∀ w : ttS n, A ((ttS n).subtypeL w) = (ttS n).subtypeL ((κ • Gen) w) := fun w => by
    simp [A]
  have hexpA : ∀ (s : ℝ) (w : ttS n), NormedSpace.exp (s • A) (w : TE n) =
      (NormedSpace.exp (s • (κ • Gen)) w : ttS n) := fun s w =>
    exp_intertwine (ttS n).subtypeL (κ • Gen) A hA s w
  have hexp : ∀ (s : ℝ) (w : ttS n), NormedSpace.exp (s • (κ • Gen)) w =
      rd.BR.H.Ret (t.symm 0) (t.symm (s * κ)) w := fun s w => by
    rw [smul_smul, rd.BR.exp_eq_ret t Gen hrep]
  have hexp' : ∀ (s : ℝ) (w : ttS n), NormedSpace.exp ((-s) • (κ • Gen)) w =
      rd.BR.H.Ret (t.symm (s * κ)) (t.symm 0) w := fun s w => by
    rw [hrep, smul_smul]; simp
  have hpresE : ∀ (r : ℝ), ∀ w ∈ ttS n, NormedSpace.exp (r • A) w ∈ ttS n := fun r w hw => by
    rw [hexpA r ⟨w, hw⟩]; exact Subtype.property _
  have hpresA := generator_preserves A (ttS n) hpresE
  have hsign : ∀ Q ∈ (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)),
      (∀ w ∈ ttS n, A (rotT Q w) = rotT Q (A w)) ∨
        ∀ w ∈ ttS n, A (rotT Q w) = -rotT Q (A w) := by
    intro Q hQ
    refine generator_sign A (rotT Q) (ttS n) ?_
    rcases rd.nat_R Q hQ with h | h
    · exact Or.inl fun r w hw => by
        rw [hexpA r ⟨_, rotT_mem hQ hw⟩, hexpA r ⟨w, hw⟩, hexp, hexp]; exact h _ _ ⟨w, hw⟩
    · exact Or.inr fun r w hw => by
        rw [hexpA r ⟨_, rotT_mem hQ hw⟩, hexpA (-r) ⟨w, hw⟩, hexp, hexp']; exact h _ _ ⟨w, hw⟩
  obtain ⟨χ, hc, hv, h1, hnat⟩ := character_continuous A (ttS n) (fun Q w => rotT Q w)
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
    Rr := fun s => onM (NormedSpace.exp (s • A))
    Ag := onM A
    hR0 := ?_
    hgen := fun s w => ?_
    Rpres := fun s h hh' => hpresE s _ (hmem h hh')
    Apres := fun h hh' => hpresA _ (hmem h hh')
    h₀ := toM (w₀ : TE n)
    h₀_tt := ⟨w₀.2.1, w₀.2.2⟩
    h₀_ne := fun h => hw₀ (Subtype.ext (toM.injective (h.trans (map_zero _).symm)))
    hist := ?_
    χ := χ
    hχc := hc.continuousOn
    hχv := hv
    hχ1 := h1
    hnat := fun Q hQ h hs ht => ?_ }, rfl, rfl, A, rfl, fun _ => rfl⟩
  · ext1 h
    rw [onM_apply, zero_smul, NormedSpace.exp_zero]
    exact toM.apply_symm_apply h
  · have h2 := toM_deriv (exp_apply_deriv A (toM.symm w) s)
    have h3 : toM.symm (onM A w) = A (toM.symm w) := by
      rw [onM_apply, toM.symm_apply_apply]
    have h4 : onM (NormedSpace.exp (s • A)) (onM A w) =
        toM (NormedSpace.exp (s • A) (A (toM.symm w))) := by
      rw [onM_apply, h3]
    rw [h4]; exact h2
  · have e : (fun s => onM (NormedSpace.exp (s • A)) (toM (w₀ : TE n))) =
        fun s => toM (NormedSpace.exp (s • (κ • Gen)) w₀ : TE n) := funext fun s => by
      rw [onM_apply, toM.symm_apply_apply, hexpA]
    rw [e]; exact hh
  · have h2 := hnat Q hQ _ (hmem h ⟨hs, ht⟩)
    have h3 : rotT Q (toM.symm h) = toM.symm (Q * h * Qᵀ) := toM.injective (by
      rw [toM_rotT, toM.apply_symm_apply, toM.apply_symm_apply])
    rw [onM_apply, onM_apply, ← h3, h2, map_smul, toM_rotT]

/-- The data of the TT block chosen from the return. -/
noncomputable def TTReturnData.toMode (hH : Cited.HoelderLine)
    (hO : Cited.FiniteDimOneParameter (ttS n)) {ds ξ : Idx n → ℝ} (rd : R.TTReturnData ds ξ) :
    R.TTModeData ds ξ :=
  (rd.exists_mode hH hO).choose

end PrimitiveRealization

end QEG.PaperI
