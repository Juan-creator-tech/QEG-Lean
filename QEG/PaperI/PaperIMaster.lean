module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.JointConverse
public import QEG.PaperI.FieldVacuumComposed
public import QEG.PaperI.NormalizationComposite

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

/-- **Lemma «Single-carrier kinetic and source normalization», on the realization.** The
dimensionless Hessian of the strain block is the symbol of the realization normalized by its
Fierz–Pauli coefficient (`tensor_pole_master`): its diagonal is `−u⁻¹ symbolQ`. With bare
preparation and reading on the block and the prepared-state duality, the comparison of strains is
the DeWitt form, `b = −1/2`. -/
theorem PrimitiveRealization.dewitt_on_realization {hODE : Cited.ConstantCoefficientDimension}
    {M : CarrierModel} (R : PrimitiveRealization hODE M n)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (W n)) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) →
        Fin (Fintype.card (Idx n × Idx n)) → ℝ, ∃ u : ℝ, u ≠ 0 ∧ densitySym cd = R.K ∧
      ∀ {Dst : Type} (k : Idx n → ℝ), k2 R.G⁻¹ k ≠ 0 → ∀ b : ℝ,
      ∀ (Rd : Set Dst) (ρ : Matrix (Idx n) (Idx n) ℝ → Dst), Function.Injective ρ →
      (∀ w, ρ w ∉ Rd) → ∀ (dat : Matrix (Idx n) (Idx n) ℝ → Set Dst)
      (Φ : Matrix (Idx n) (Idx n) ℝ → Matrix (Idx n) (Idx n) ℝ),
      (∀ v, dat (Φ v) = insert (ρ v) Rd) → (∀ x, ρ x ∈ dat x) →
      ∀ Kb gB : Matrix (Idx n) (Idx n) ℝ → Matrix (Idx n) (Idx n) ℝ → ℝ,
      (∀ H, Hᵀ = H → Kb H H = -(u⁻¹ * symbolQ (c6 cd) k H)) →
      (∀ H, gB H H = k2 R.G⁻¹ k * gb R.G⁻¹ b H) →
      (∀ H, InComp R.G⁻¹ b k H → ∀ H', InComp R.G⁻¹ b k H' →
        Kb (Φ H) H' = gB H H') →
      (∀ H, InComp R.G⁻¹ b k H → (∃ ξ, H = gaugeM k ξ) →
        gb R.G⁻¹ b H = 0 → H = 0) →
      b = -1 / 2 := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, u, hu0, hcd, ?_⟩
  intro Dst k hq b Rd ρ hρ hfresh dat Φ hprep hread Kb gB hK hg hprepared htransv
  have hGi : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [Matrix.transpose_nonsing_inv, R.G_symm]
  have hGu : IsUnit (R.G⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact R.G_unit.ne_zero.isUnit.inv
  refine dewitt_from_bareness R.G⁻¹ hGi hGu (by simp [Fintype.card_sum]) k hq b Rd ρ hρ hfresh
    dat Φ hprep hread Kb gB (fun H hH => ?_) hg hprepared htransv
  rw [hK H hH, hu k H hH, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]

end QEG.PaperI
