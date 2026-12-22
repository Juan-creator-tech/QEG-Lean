module

public import QEG.PaperI.HistoryRealization
public import QEG.PaperI.JointConverse
public import QEG.PaperI.FieldVacuumComposed
public import QEG.PaperI.NormalizationComposite
public import QEG.PaperI.MassExclusion
public import QEG.PaperI.FlatFromModel

/-!
# Paper I, master theorem

`paperI_master` composes the chain of Paper I on one carrier model `M` (the single principle,
the field `single` of `CarrierModel`) and one joint realization `R` of its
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
    (∀ a b c, segment ℝ a b ⊆ M.Reg → segment ℝ b c ⊆ M.Reg → segment ℝ c a ⊆ M.Reg →
      triCirc M.resp (a, b, c) = 0) ∧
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
      ∀ (k : Idx n → ℝ), k2 R.G⁻¹ k ≠ 0 → ∀ b : ℝ,
      ∀ P : BarePort M.toCarrier (Matrix (Idx n) (Idx n) ℝ) (Matrix (Idx n) (Idx n) ℝ),
      P.D = id →
      ∀ Kb gB : Matrix (Idx n) (Idx n) ℝ → Matrix (Idx n) (Idx n) ℝ → ℝ,
      (∀ H, Hᵀ = H → Kb H H = -(u⁻¹ * symbolQ (c6 cd) k H)) →
      (∀ H, gB H H = k2 R.G⁻¹ k * gb R.G⁻¹ b H) →
      (∀ H, InComp R.G⁻¹ b k H → ∀ H', InComp R.G⁻¹ b k H' →
        Kb (P.Φ H) H' = gB H H') →
      (∀ H, InComp R.G⁻¹ b k H → (∃ ξ, H = gaugeM k ξ) →
        gb R.G⁻¹ b H = 0 → H = 0) →
      b = -1 / 2 := by
  obtain ⟨cd, hcd, u, hu0, hu, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, u, hu0, hcd, ?_⟩
  intro k hq b P hD Kb gB hK hg hprepared htransv
  have hGi : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [Matrix.transpose_nonsing_inv, R.G_symm]
  have hGu : IsUnit (R.G⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact R.G_unit.ne_zero.isUnit.inv
  refine dewitt_from_bareness R.G⁻¹ hGi hGu (by simp [Fintype.card_sum]) k hq b P.before P.ρ
    P.ρ_inj P.fresh P.dat P.Φ P.prep (fun x => by simpa [hD] using P.read x) Kb gB
    (fun H hH => ?_) hg hprepared htransv
  rw [hK H hH, hu k H hH, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]

/-- **Corollary «The scale-free primitive Hessian», no mass term, on the realization.** If the
symbol of the realization is a dressed pole `z (q_G + μ²) I`, the scaling of the Hessian derived
from the refinement dilation (`ScaledRealization.cplx_scale`) forces `μ² = 0`. -/
theorem ScaledRealization.no_mass_term {M : CarrierModel} (R : ScaledRealization M n)
    (hU : Cited.SymbolUnique (W n)) (qG : (W n) → ℝ)
    (hq : ∀ (lam : ℝ) k, qG (lam • k) = lam ^ 2 * qG k) (k₁ : W n) (hk₁ : qG k₁ = 1)
    (z μ2 : ℝ) (hz : z ≠ 0)
    (hK : HasSymbol (cplx R.D) fun k => ((z * (qG k + μ2) : ℝ) : ℂ) •
      (1 : Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ))
    (hKc : Continuous fun k => ((z * (qG k + μ2) : ℝ) : ℂ) •
      (1 : Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ))
    (hKb : PolyBounded fun k => ((z * (qG k + μ2) : ℝ) : ℂ) •
      (1 : Matrix (Fin (Fintype.card (Idx n × Idx n))) (Fin (Fintype.card (Idx n × Idx n))) ℂ)) :
    μ2 = 0 := by
  obtain ⟨p, hp⟩ := R.cplx_scale
  exact mass_term_excluded hU (cplx R.D) qG hq k₁ hk₁ z μ2 hz hK hKc hKb p hp

/-- **Paper I, master theorem, from the realization on sections.** The flat data of the joint
realization (the constant comparison `Ḡ = G` of the chart, its affine relabellings and the Lie
derivative of the flow) are those derived from the realization of the unmarked stationary carrier on
sections (`UnmarkedSection.toFlatRealization`): flatness is a theorem (Corollary «The unmarked
stationary carrier is flat»), not a field. -/
theorem paperI_master_sections (hODE : Cited.ConstantCoefficientDimension) (M : CarrierModel)
    (hI : Cited.InertiaOpen) (hCN : Cited.CurvatureNatural) (hGF : Cited.GlobalFlatCoordinates)
    (hCF : Hann.Cited.CompactFlow) (S : UnmarkedSection M n)
    (R : JointRealization hODE M n) (hR : R.toFlatRealization = S.toFlatRealization hI hCN hGF hCF)
    (hSF : Cited.SchurFrobenius) (hSO : Cited.SOConnected)
    (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    R.Gbar = S.Gbar ∧ R.Gbar = R.emb (constField R.G) ∧
    ((∃ B : M.V →ₗ[ℝ] M.V →ₗ[ℝ] ℝ, (∀ u v, B u v = B v u) ∧ ∀ v, M.F v = B v v) ∧
      (∀ t v, M.F (t • v) = t ^ 2 * M.F v)) ∧
    (∀ a b c, segment ℝ a b ⊆ M.Reg → segment ℝ b c ⊆ M.Reg → segment ℝ c a ⊆ M.Reg →
      triCirc M.resp (a, b, c) = 0) ∧
    (∀ ξ, R.toPrimitiveRealization.Gb R.ds ξ = 0 → ξ ≠ 0 →
      R.toPrimitiveRealization.Gb ξ ξ / R.toPrimitiveRealization.Gb R.ds R.ds < 0) ∧
    n + 2 = 4 := by
  obtain ⟨h1, h2, -, h5, h6⟩ := paperI_master hODE M R hSF hSO hFFT hU
  have hG : R.toFlatRealization.Gbar = S.Gbar := by rw [hR]; rfl
  have hflat : R.toFlatRealization.Gbar =
      R.toFlatRealization.emb (constField R.toFlatRealization.G) := by
    rw [hR]; exact (S.toFlatRealization hI hCN hGF hCF).Gbar_flat
  exact ⟨hG, hflat, h1, h2, h5, h6⟩

end QEG.PaperI
