module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.SymbolRadical

@[expose] public section

/-!
# Paper I, Theorem «Physical quotient», on the realization

The Hessian of the realization has quadratic symbol `u · FP(G⁻¹)`, `u ≠ 0` (`tensor_pole_master`).
`Radical.radical_iff`, `eul_offshell` and `eul_null` compute the radical of that symbol for the
carrier comparison itself, in every dimension `D ≥ 3` and without a frame:

* off the cone `G⁻¹(k, k) = 0` it is exactly the relabelling orbit `{k ⊙ ξ}`: the complement of the
  physical block carries no second pole;
* on the cone it is `{H : H G⁻¹k = ½ tr(G⁻¹H) k}`, and for `D = 4` it has dimension six, the orbit
  has dimension four and the quotient dimension two.
-/

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral QEG.PaperI.Radical QEG.PaperI.Density

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- `H` lies in the radical of the quadratic symbol `Q` on symmetric tensors. -/
def InRadical (Q : Matrix (Idx n) (Idx n) ℝ → ℝ) (H : Matrix (Idx n) (Idx n) ℝ) : Prop :=
  ∀ H' : Matrix (Idx n) (Idx n) ℝ, H'ᵀ = H' → Q (H + H') - Q H - Q H' = 0

namespace PrimitiveRealization

variable (R : PrimitiveRealization hODE M n)

/-- **The radical of the realization's quadratic symbol.** -/
theorem symbol_radical (hn : 1 ≤ n) (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
        Fin (Fintype.card (Idx n × Idx n)) → ℝ, densitySym cd = R.K ∧
      ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
        (R.Gb k k ≠ 0 → (InRadical (symbolQ (c6 cd) k) H ↔ H ∈ orbit k)) ∧
        (R.Gb k k = 0 → k ≠ 0 → (InRadical (symbolQ (c6 cd) k) H ↔ H ∈ coneRad R.G⁻¹ k)) := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, fun k H hH => ?_⟩
  have hGs : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [transpose_nonsing_inv, R.G_symm]
  have hGd : (R.G⁻¹).det ≠ 0 := (isUnit_nonsing_inv_det R.G R.G_unit).ne_zero
  have hD : 3 ≤ Fintype.card (Idx n) := by simp [Idx]; omega
  have hrad : InRadical (symbolQ (c6 cd) k) H ↔ eul R.G⁻¹ k H = 0 := by
    rw [← radical_iff hGs hH]
    refine forall₂_congr fun H' hH' => ?_
    rw [hu k _ (by rw [transpose_add, hH, hH']), hu k H hH, hu k H' hH', ← mul_sub, ← mul_sub,
      mul_eq_zero]
    exact or_iff_right hu0
  have hq : R.Gb k k = k2 R.G⁻¹ k := R.Gb_apply k k
  refine ⟨fun h => ?_, fun h hk => ?_⟩
  · rw [hrad, eul_offshell hGs hGd hD (hq ▸ h) hH]; rfl
  · rw [hrad, eul_null hGs hGd hD hk (hq ▸ h) hH]
    exact ⟨fun h' => ⟨hH, h'⟩, fun h' => h'.2⟩

end PrimitiveRealization

namespace JointRealization

variable (R : JointRealization hODE M n)

/-- **Theorem «Physical quotient», on the joint realization.** `Sym²` has dimension ten; at every
nonzero covector of the carrier cone the radical of the Hessian symbol has dimension six, the
relabelling orbit dimension four and the physical quotient dimension two. -/
theorem physical_quotient (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n)))
    (k : Idx n → ℝ) (hk : k ≠ 0) (hcone : R.toPrimitiveRealization.Gb k k = 0) :
    Module.finrank ℝ (symT (Idx n)) = 10 ∧ Module.finrank ℝ (coneRad R.G⁻¹ k) = 6 ∧
      Module.finrank ℝ (orbit k) = 4 ∧
      Module.finrank ℝ (coneRad R.G⁻¹ k ⧸ (orbit k).submoduleOf (coneRad R.G⁻¹ k)) = 2 := by
  obtain ⟨hn, -⟩ := R.dimension_four hSF hSO hFFT hU
  have hGs : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [transpose_nonsing_inv, R.G_symm]
  have hGd : (R.G⁻¹).det ≠ 0 := (isUnit_nonsing_inv_det R.G R.G_unit).ne_zero
  have hD : Fintype.card (Idx n) = 4 := by subst hn; simp [Idx]
  exact physical_quotient_four hGs hGd hD hk ((R.toPrimitiveRealization.Gb_apply k k).symm.trans hcone)

end JointRealization

end QEG.PaperI
