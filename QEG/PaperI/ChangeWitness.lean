module

public import QEG.PaperI.FieldClauseWitness
public import QEG.PaperI.BlockNonzero

/-!
# Paper I: the return of the field block in `D = 4` changes its modes

The return `Fr.ret` rotates the helicity plane of each transverse covector at the frequency `|ξ|/|ds| ≠ 0`; after
half a period a mode of nonzero polarization comes back with the opposite polarization (`Fr.ret_changes`). So
the condition «the substrate changes» is fulfilled by the consistency witness.
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock.RetWitness

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Block QEG.PaperI.Hist

variable {G : Matrix I4 I4 ℝ} {ds : I4 → ℝ}

attribute [local instance] FieldReturn.ng FieldReturn.ns

theorem Fr.ret_changes (f : Fr G ds) (Bearer : Type) [Unique Bearer] {ξ : I4 → ℝ} (hξ : Transverse G ds ξ) :
    (f.ret Bearer).Changes := by
  obtain ⟨g, hσ, hs0, ht0, -⟩ := f.adapted ξ hξ
  have sg0 : ∀ μ, g.σ μ ≠ 0 := fun μ => by rcases g.σ_sign μ with h | h <;> rw [h] <;> norm_num
  have hs0' : g.s0 ≠ 0 := by rw [hs0]; exact f.d0_ne
  have hσ01 : g.σ (.inr 0) = g.σ (.inr 1) := by rw [Fr.sign f g 0, Fr.sign f g 1]
  set P : Matrix I4 I4 ℝ := polM 0 1 1 0 with hP
  have hw : g.lift P ∈ polT G⁻¹ ds ξ := by
    refine (g.lift_mem P).2 ⟨polM_symm _ _ _ _, ?_, ?_, ?_⟩
    · funext i; rcases i with i | i <;> fin_cases i <;>
        simp [hP, polM, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, single_apply, diagonal]
    · funext i; rcases i with i | i <;> fin_cases i <;>
        simp [hP, polM, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, single_apply, diagonal]
    · simp [hP, polM, trace, Fintype.sum_sum_type, Fin.sum_univ_two, single_apply, diagonal_mul, Matrix.mul_sub, hσ01]
  have hw0 : g.lift P ≠ 0 := fun h0 => by
    have h1 : P = 0 := g.lift_inj (by rw [h0, map_zero])
    have := congrFun (congrFun h1 (.inr 0)) (.inr 0)
    simp [hP, polM, single_apply] at this
  obtain ⟨u, hu⟩ := (f.ret Bearer).mode ξ hξ _ hw
  have hωne : f.freq ⟨ξ, hξ⟩ ≠ 0 := div_ne_zero (Real.sqrt_pos.2 (f.sq_pos hξ)).ne' f.d0_ne
  refine ⟨ξ, hξ, g.lift P, u, 0, Real.pi / f.freq ⟨ξ, hξ⟩, hu, fun heq => hw0 ?_⟩
  have h1 := (f.ret Bearer).retBlock_mode ξ hξ 0 (Real.pi / f.freq ⟨ξ, hξ⟩) ⟨_, hw⟩ u hu
  rw [heq] at h1
  have h2 := mode_uniq hu h1
  have h3 := fieldReturn_mode f.turn f.freq Bearer f.hq f.Gi_symm ξ hξ 0 (Real.pi / f.freq ⟨ξ, hξ⟩) ⟨_, hw⟩
  have e : (Real.pi / f.freq ⟨ξ, hξ⟩ - 0) * f.freq ⟨ξ, hξ⟩ = Real.pi := by rw [sub_zero]; field_simp
  have h4 : g.lift P = -g.lift P := by
    refine h2.trans ?_
    change (((fieldReturn f.turn f.freq Bearer f.hq f.Gi_symm).retBlock ξ hξ).hist 0 ⟨_, hw⟩ _ : TI 2) = _
    rw [h3, Turn.R, e, Real.cos_pi, Real.sin_pi]
    simp
  have := congrArg (· + g.lift P) h4
  simp only [neg_add_cancel] at this
  have h5 : (2 : ℝ) • g.lift P = 0 := by rw [two_smul]; exact this
  exact (smul_eq_zero.1 h5).resolve_left two_ne_zero

end QEG.PaperI.FieldBlock.RetWitness
