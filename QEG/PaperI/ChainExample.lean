module

public import QEG.PaperI.EHChain

/-!
# Paper I: the complete chain on the example

* `resp_ne`: in every chain, on any carrier, the response is not identically zero;
* `applied`: `paperI_chain` applied to the example;
* `relab_compact`, `relab_affine`: the relabellings of the example contain the compactly supported diffeomorphisms and the
  invertible affine maps;
* `fock_state`: the represented states of conclusion 6 of `paperI_chain` exist (the Fock vacuum).
-/

@[expose] public section

namespace QEG.PaperI.EH

section chain
open QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.PaperI.Block QEG.TT QEG.PaperI.Witness Matrix

/-- a chain over any carrier has a response that is not identically zero -/
theorem resp_ne {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {hI : Cited.InertiaOpen} {hCN : Cited.CurvatureNatural}
    {hGF : Cited.GlobalFlatCoordinates} {hCF : Hann.Cited.CompactFlow} {K : ChartCarrier n}
    (hU : QEG.PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) (C : ChainData hODE hI hCN hGF hCF K) : K.resp ≠ 0 := by
  intro h0
  have hE : C.S.E' = 0 := C.S.resp_diff.unique (by rw [h0]; exact hasFDerivAt_const _ _)
  have hD : ∀ h g, (C.S.toUnmarked.toFlatRealization hI hCN hGF hCF).D h g = 0 := fun h g => by
    show C.S.E' _ _ = 0
    rw [hE]; rfl
  have hs := C.an.K_symbol_of_trans fun c h _ g _ => by simp [cplx, hD]
  have hK : C.an.K = fun _ => 0 := hU _ _ _ _ C.an.K_cont continuous_const C.an.K_bound ⟨0, 0, fun k i j => by simp⟩ fun h hh g hg => by
    rw [← hs h hh g hg]
    simp [cplx, hD, formOf, pair]
  obtain ⟨a, b, hne⟩ := C.pole.block_ne
  apply hne
  simp [blockSym, frameK, hK, pair]
theorem resp_carrier_ne (hODE : Cited.ConstantCoefficientDimension) (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : QEG.PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2))) : (carrier hCN).resp ≠ 0 :=
  (chain_nonempty hI hCN hGF hCF hODE hFFT hU).elim fun C => resp_ne hU C
/-- `paperI_chain` applied to the example -/
theorem applied (hODE : Cited.ConstantCoefficientDimension) (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural)
    (hGF : Cited.GlobalFlatCoordinates) (hCF : Hann.Cited.CompactFlow)
    (hH : Cited.HoelderLine) (hO : Cited.FiniteDimOneParameter (EuclideanSpace ℝ (Fin 2)))
    (hOT : Cited.FiniteDimOneParameter (ttS 2)) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : QEG.PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx 2)))
    (hQF : FieldFock.Cited.QuasiFreeCriterion) :
    ∃ C : ChainData hODE hI hCN hGF hCF (carrier hCN),
      (∀ ξ, C.pole.real.Gb C.ds ξ = 0 → ξ ≠ 0 → C.pole.real.Gb ξ ξ / C.pole.real.Gb C.ds C.ds < 0) ∧
      ∃ β : ℝ, β ≠ 0 ∧ ∀ v, C.gen₀ hH hO v 0 = -β * v 1 ∧ C.gen₀ hH hO v 1 = β * v 0 := by
  obtain ⟨C⟩ := chain_nonempty hI hCN hGF hCF hODE hFFT hU
  obtain ⟨-, -, -, h4, -, β, -, hb, hg, -⟩ := paperI_chain hODE hI hCN hGF hCF _ C hH hO hOT hSF hSO hFFT hU hQF
  exact ⟨C, h4, β, hb, hg⟩
/-- all compactly supported diffeomorphisms are relabellings of the example, in every dimension -/
theorem relab_compact {n : ℕ} {φ ψ : EuclideanSpace ℝ (Idx n) → EuclideanSpace ℝ (Idx n)} (hd : IsDiffeo φ ψ)
    {K : Set (EuclideanSpace ℝ (Idx n))} (hK : IsCompact K) (hoff : ∀ x ∉ K, φ x = x) :
    ∃ g : Relab (ChartField n) (embC n), g.φ = φ ∧ g.ψ = ψ := by
  have hoff' : ∀ x ∉ K, ψ x = x := fun x hx => by have := hd.2.2.2 x; rwa [hoff x hx] at this
  have hd' : IsDiffeo ψ φ := ⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩
  have s1 := chartField_stable hd fun v => ⟨v, compact_const hd hK hoff v⟩
  have s2 := chartField_stable hd' fun v => ⟨v, compact_const hd' hK hoff' v⟩
  obtain ⟨T, hT⟩ := pull_equiv hd (tame_compact hd.1 hK hoff) (tame_compact hd.2.1 hK hoff') fun h hh => ⟨s1 h hh, s2 h hh⟩
  exact ⟨⟨φ, ψ, hd, T, s1, s2, hT⟩, rfl, rfl⟩
/-- all invertible affine maps too -/
theorem relab_affine {n : ℕ} (B Bi : Matrix (Idx n) (Idx n) ℝ) (hB : Bi * B = 1) (c : EuclideanSpace ℝ (Idx n)) :
    ∃ g : Relab (ChartField n) (embC n), g.φ = fun x => lin B x + c := by
  have hd := isDiffeo_affine B Bi hB c
  have e : (fun x => lin Bi (x - c)) = fun x => lin Bi x + -lin Bi c := by funext x; rw [map_sub, sub_eq_add_neg]
  have hd' : IsDiffeo (fun x => lin Bi (x - c)) (fun x => lin B x + c) := ⟨hd.2.1, hd.1, hd.2.2.2, hd.2.2.1⟩
  have s1 := chartField_stable hd fun v => by rw [affine_const]; exact const_mem _
  have s2 := chartField_stable hd' fun v => by rw [e, affine_const]; exact const_mem _
  obtain ⟨T, hT⟩ := pull_equiv hd (tame_affine B Bi c hB)
    (by rw [e]; exact tame_affine Bi B _ ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hB)) fun h hh => ⟨s1 h hh, s2 h hh⟩
  exact ⟨⟨_, _, hd, T, s1, s2, hT⟩, rfl⟩
end chain

section state
open QEG QEG.PaperI QEG.PaperI.FieldFock Matrix
open scoped Matrix.Norms.Operator

variable {n : Type} [Fintype n] [DecidableEq n]
theorem cov_one {ħ : ℝ} (hħ : 0 < ħ) : covariance ħ (gaussFn (1 : Matrix n n ℝ) ħ) = 1 := by
  classical
  have h : ∃ ℓ T, QuasiFreeForm ħ (gaussFn (1 : Matrix n n ℝ) ħ) ℓ T := ⟨0, 1, transpose_one, fun x => by simp⟩
  rw [covariance, dif_pos h]
  obtain ⟨hT, hx⟩ := h.choose_spec.choose_spec
  set T := h.choose_spec.choose
  have hq : ∀ x : n → ℝ, x ⬝ᵥ ((T - 1) *ᵥ x) = 0 := fun x => by
    have h1 := congrArg norm (hx x)
    have g : ∀ S : Matrix n n ℝ, ‖gaussFn S ħ x‖ = Real.exp (-(x ⬝ᵥ (S *ᵥ x)) / (4 * ħ)) := fun S => by
      rw [gaussFn, show (-((x ⬝ᵥ (S *ᵥ x) : ℝ) : ℂ) / (4 * ħ)) = ((-(x ⬝ᵥ (S *ᵥ x)) / (4 * ħ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_exp, Complex.ofReal_re]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, g, g, Real.exp_eq_exp, div_left_inj' (by positivity)] at h1
    rw [sub_mulVec, dotProduct_sub]; linarith
  exact sub_eq_zero.1 (FieldState.symm_zero (by rw [transpose_sub, hT, transpose_one]) hq)
/-- the Fock vacuum is a `FieldState` -/
theorem fock_state (M : CarrierModel) (hQF : Cited.QuasiFreeCriterion) {B : Matrix n n ℝ} (hB : Bᵀ = -B) (hu : IsUnit B) {ħ : ℝ} (hħ : 0 < ħ) :
    Nonempty (FieldState M B ħ) := by
  classical
  obtain ⟨P, J, hPd, hJd, -, -, hJ2, -, hJt, -, -⟩ := field_J B hB hu
  have hs : QuasiFreeState J 1 ħ := (hQF n J 1 ħ hħ hJ2 hJt transpose_one (Commute.one_left J)).2 (by simpa using PosSemidef.zero)
  refine ⟨⟨gaussFn 1 ħ, fun t x => ?_, ⟨by simp [gaussFn], fun m x c => ?_⟩, ?_⟩⟩
  · have hO : (NormedSpace.exp (t • B))ᵀ * NormedSpace.exp (t • B) = 1 := by
      have h1 : (t • B)ᵀ = -(t • B) := by rw [transpose_smul, hB, smul_neg]
      have h2 : Commute (-(t • B)) (t • B) := (Commute.refl (t • B)).neg_left
      rw [← Matrix.exp_transpose, h1, ← Matrix.exp_add_of_commute _ _ h2, neg_add_cancel, NormedSpace.exp_zero]
    unfold gaussFn
    rw [one_mulVec, one_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
  · obtain ⟨r, hr, e⟩ := hs m x c
    refine ⟨r, hr, ?_⟩
    rw [← hPd, ← hJd]
    simpa [gaussFn, mul_assoc] using e
  · refine World.singleSubstrate_iff.2 ⟨(World.singleSubstrate_iff.1 M.single).1, ?_⟩
    have hq : ∃ ℓ T, QuasiFreeForm ħ (gaussFn (1 : Matrix n n ℝ) ħ) ℓ T := ⟨0, 1, transpose_one, fun x => by simp⟩
    rintro (_ | i) x y -
    · simp [stateWorld, hq]
    · simp [stateWorld, cov_one hħ]
end state

end QEG.PaperI.EH
