module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.JointConverse
public import QEG.PaperI.FieldVacuumComposed

/-!
# Paper I, master theorem

`paperI_master` composes the chain of Paper I on one carrier model `M` (the single principle,
with clauses (a)–(f) read once as fields of `CarrierModel`) and one joint realization `R` of its
retained response:

1. «Quadratic comparison» (master theorem 1);
2. «Closed primitive returns make the response reciprocal» (master theorem 2);
3. «Carrier-determined primitive tensor pole»: the symbol is the Fierz–Pauli symbol with nonzero
   coefficient and scaling exponent `D − 2` (master theorem 4);
4. «Lorentzian signature and timelike history direction» (master theorem 5) and the exchange of
   the two sheets by history reversal;
5. «Joint selection of signature, history direction and dimension»: `D = 4` (master theorem 6).

The represented field state of the primitive block is the Fock vacuum (`FieldState.is_vacuum`);
it is stated on the field block, whose modes are the TT modes of the joint realization.
-/

@[expose] public section

open scoped FourierTransform RealInnerProductSpace
open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral

namespace QEG.PaperI

open Block Density Hist

variable {n : ℕ}

local notation "W" n => EuclideanSpace ℝ (Idx n)

/-- **Paper I, master theorem.** -/
theorem paperI_master (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (R : JointRealization hODE M n) (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    -- master theorem 1
    ((∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, M.F v = B v v) ∧
      (∀ t v, M.F (t • v) = t ^ 2 * M.F v)) ∧
    -- master theorem 2
    (∀ a ∈ M.Reg, ∀ b ∈ M.Reg, ∀ c ∈ M.Reg, triCirc M.resp (a, b, c) = 0) ∧
    -- master theorem 4
    (∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
        Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, u ≠ 0 ∧
        (∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
          symbolQ (c6 cd) k H = u * Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H) ∧
        ∃ p : ℝ, (∀ lam : ℝ, 0 < lam → ∀ h ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
          ∀ k ∈ Test (W n) (Fintype.card (Idx n × Idx n)),
          R.D h k = lam ^ p * R.D (fun x => h (lam • x)) (fun x => k (lam • x))) ∧
          p = (Module.finrank ℝ (W n) : ℝ) - 2) ∧
    -- master theorem 5
    (∀ ξ, R.toPrimitiveRealization.Gb R.ds ξ = 0 → ξ ≠ 0 →
      R.toPrimitiveRealization.Gb ξ ξ / R.toPrimitiveRealization.Gb R.ds R.ds < 0) ∧
    -- master theorem 6
    n + 2 = 4 := by
  obtain ⟨hB, ht, -, -⟩ := M.quadratic_comparison
  refine ⟨⟨hB, ht⟩, M.reciprocal_response.1, ?_, ?_, (R.dimension_four hSF hSO hFFT hU).2⟩
  · exact R.toPrimitiveRealization.tensor_pole_master hFFT hU
  · exact (R.toHistoryRealization.lorentzian hSF hFFT hU).1

end QEG.PaperI
