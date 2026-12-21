import QEG.PaperI.HistoryRealization
import QEG.PaperI.FieldVacuumComposed
import QEG.PaperI.HeisenbergSchrodinger
import QEG.Helicity
import QEG.PaperI.Closure

open QEG QEG.PaperI QEG.PaperI.Symbol QEG.PaperI.Hann QEG.TT

namespace AudR4

local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- Round-3 argument, with the regular locus: the derived exponent `p = 2` still gives
`resp(μG) = resp(G)` on `Reg`. -/
theorem D4_inv (hODE : Cited.ConstantCoefficientDimension) {M : CarrierModel}
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W 2))
    (R : PrimitiveRealization hODE M 2) :
    ∀ μ : ℝ, 0 < μ → ∀ G ∈ M.Reg, M.resp (μ • G) = M.resp G := by
  have hKne := R.K_ne
  obtain ⟨p, hp⟩ := R.toScaledRealization.D_scale
  have hp2 := R.exponent_eq hFFT hU p hp
  have hfin : (Module.finrank ℝ (W 2) : ℝ) = 4 := by simp
  rw [hfin] at hp2
  norm_num at hp2
  have hDne : ∃ h ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)),
      ∃ k ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)), R.D h k ≠ 0 := by
    by_contra hc
    push Not at hc
    have hK0 : R.K = fun _ => 0 := by
      refine hU _ _ R.K (fun _ => 0) R.K_cont continuous_const R.K_bound ⟨0, 0, by simp⟩
        fun h hh g hg => ?_
      rw [← R.K_symbol h hh g hg]
      simp [cplx, hc _ (Rf_test hh) _ (Rf_test hg), hc _ (If_test hh) _ (If_test hg),
        hc _ (Rf_test hh) _ (If_test hg), hc _ (If_test hh) _ (Rf_test hg), formOf, pair]
    obtain ⟨y, hy⟩ := hKne
    exact hy (congrFun hK0 y)
  obtain ⟨h0, hh0, k0, hk0, hD0⟩ := hDne
  intro μ hμ G hG
  set lam := Real.sqrt μ
  have hl : 0 < lam := Real.sqrt_pos.2 hμ
  have hl2 : lam ^ 2 = μ := Real.sq_sqrt hμ.le
  obtain ⟨c, hc, hdil, hDd⟩ := R.toScaledRealization.D_dilation lam hl
  have e1 := hp lam hl h0 hh0 k0 hk0
  rw [hDd h0 hh0 k0 hk0, hp2, Real.rpow_two] at e1
  have hcl : c = lam ^ 2 := by
    have : (1 - lam ^ 2 * c⁻¹) * R.D h0 k0 = 0 := by linear_combination e1
    rcases mul_eq_zero.1 this with h | h
    · field_simp at h; linarith
    · exact absurd h hD0
  ext h
  have := hdil G hG h
  rw [hcl, hl2, map_smul, smul_eq_mul] at this
  exact mul_left_cancel₀ hμ.ne' this

/-- The only remaining route to a contradiction needs `0 ∈ Reg`, which nothing forces. -/
theorem no_primitive_D4_if_zero_reg (hODE : Cited.ConstantCoefficientDimension) {M : CarrierModel}
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W 2))
    (R : PrimitiveRealization hODE M 2) (h0 : (0 : M.Cfg) ∈ M.Reg) : False := by
  have hinv := D4_inv hODE hFFT hU R
  -- near 0 inside Reg, resp is continuous; rays from points of a ball around 0 reach 0
  have hDne : ∃ h ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)),
      ∃ k ∈ Test (W 2) (Fintype.card (Idx 2 × Idx 2)), R.D h k ≠ 0 := by
    by_contra hc
    push Not at hc
    have hK0 : R.K = fun _ => 0 := by
      refine hU _ _ R.K (fun _ => 0) R.K_cont continuous_const R.K_bound ⟨0, 0, by simp⟩
        fun h hh g hg => ?_
      rw [← R.K_symbol h hh g hg]
      simp [cplx, hc _ (Rf_test hh) _ (Rf_test hg), hc _ (If_test hh) _ (If_test hg),
        hc _ (Rf_test hh) _ (If_test hg), hc _ (If_test hh) _ (Rf_test hg), formOf, pair]
    obtain ⟨y, hy⟩ := R.K_ne
    exact hy (congrFun hK0 y)
  obtain ⟨h1, -, k1, -, hD1⟩ := hDne
  have hconst : ∀ G ∈ M.Reg, M.resp G = M.resp 0 := by
    intro G hG
    have hlim : Filter.Tendsto (fun μ : ℝ => M.resp (μ • G)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (M.resp 0)) := by
      have h1 : Filter.Tendsto (fun μ : ℝ => μ • G) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 M.Reg) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : Continuous (fun μ : ℝ => μ • G) := continuous_id.smul continuous_const
          have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
          simpa using this
        · exact eventually_nhdsWithin_of_forall fun μ hμ => M.Reg_cone μ hμ G hG
      exact ((M.resp_cont 0 h0).tendsto).comp h1
    have hev : (fun μ : ℝ => M.resp (μ • G)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => M.resp G :=
      eventually_nhdsWithin_of_forall fun μ hμ => hinv μ hμ G hG
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
  have hE : R.E' = 0 := by
    have hr : M.resp =ᶠ[nhds R.Gbar] fun _ => M.resp 0 := by
      filter_upwards [M.Reg_open.mem_nhds R.Gbar_reg] with G hG using hconst G hG
    exact R.resp_diff.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq hr)
  apply hD1
  simp [FlatRealization.D, hE]

end AudR4

#print axioms AudR4.D4_inv
#print axioms AudR4.no_primitive_D4_if_zero_reg
#print axioms QEG.PaperI.CarrierModel.reciprocal_response
#print axioms QEG.PaperI.ScaledRealization.D_scale
#print axioms QEG.PaperI.AnalyticRealization.K_const_kills
#print axioms QEG.PaperI.PrimitiveRealization.block_zero_of_const
#print axioms QEG.PaperI.PrimitiveRealization.block_degree_le_one
#print axioms QEG.PaperI.PrimitiveRealization.degree_two
#print axioms QEG.PaperI.PrimitiveRealization.exponent_eq
#print axioms QEG.PaperI.PrimitiveRealization.tensor_pole_master
#print axioms QEG.PaperI.PrimitiveRealization.tt_block_form
#print axioms QEG.PaperI.PrimitiveRealization.ModeData.history
#print axioms QEG.PaperI.PrimitiveRealization.ModeData.B_ne
#print axioms QEG.PaperI.PrimitiveRealization.ModeData.retained
#print axioms QEG.PaperI.HistoryRealization.lorentzian
#print axioms QEG.PaperI.PrimitiveRealization.TTModeData.gen_sq
#print axioms QEG.PaperI.JointRealization.dimension_four
#print axioms QEG.PaperI.FieldFock.invariant_state_occupation
#print axioms QEG.PaperI.FieldFock.field_state_is_vacuum
#print axioms QEG.PaperI.Heisenberg.weyl_system_unique
#print axioms QEG.Helicity.one_character_two_helicities
#print axioms QEG.PaperI.rigid_level_selected
