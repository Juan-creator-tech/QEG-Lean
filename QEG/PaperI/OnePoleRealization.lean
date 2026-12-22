module

public import QEG.PaperI.PrimitiveBlock

/-!
# Paper I, Proposition «The analytic one-pole tangent is quadratic», on the realization

On the realization the symbol is `u` times the Fierz–Pauli symbol of `G` (master theorem 4). On the
transverse traceless block at `k` (`H G⁻¹ k = 0`, `tr(G⁻¹H) = 0`) the three contractions other than
`q_G(k) tr(G⁻¹HG⁻¹H)` vanish, so the block Hessian is `Φ(q_G(k)) I_E` with `Φ(q) = −u q`: one scalar
germ in `q_G`, a simple zero at `q = 0`, the unit `U = −u ≠ 0`, and the quadratic jet
`j₂𝕂_E = U(0) q_G(k) I_E`.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix QEG.TT QEG.PaperI.Symbol QEG.PaperI.Hann QEG.FPGeneral Block Density

namespace PrimitiveRealization

variable {n : ℕ} {hODE : Cited.ConstantCoefficientDimension} {M : CarrierModel}
  (R : PrimitiveRealization hODE M n)

/-- The Fierz–Pauli form on the transverse traceless block is `−q_G(k) tr(G⁻¹HG⁻¹H)`. -/
theorem fp_on_TT (Mi : Matrix (Idx n) (Idx n) ℝ) (k : Idx n → ℝ) (H : Matrix (Idx n) (Idx n) ℝ)
    (htr : H *ᵥ (Mi *ᵥ k) = 0) (htl : trace (Mi * H) = 0) :
    Lgen (M := Mi) ![-1, 2, -2, 1] k H = -(k2 Mi k * trace (Mi * H * Mi * H)) := by
  simp [Lgen, I1, I2, I3, I4, htr, htl]

/-- **Proposition «The analytic one-pole tangent is quadratic», on the realization.** There is
`u ≠ 0` such that on the transverse traceless block the symbol is `Φ(q_G(k))` times the block form
`tr(G⁻¹HG⁻¹H)`, with `Φ(q) = −u q`: `Φ(0) = 0`, a simple zero (`Φ'(0) = −u ≠ 0`), and the quadratic
jet `U(0) q_G(k)` with `U(0) = −u`. -/
theorem one_pole_tangent (hFFT : Cited.FFTOrthogonalSymbols) (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ u : ℝ, u ≠ 0 ∧
        ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H → H *ᵥ (R.G⁻¹ *ᵥ k) = 0 →
          trace (R.G⁻¹ * H) = 0 →
          symbolQ (c6 cd) k H = (fun q => -u * q) (k2 R.G⁻¹ k) * trace (R.G⁻¹ * H * R.G⁻¹ * H) ∧
          HasDerivAt (fun q : ℝ => -u * q) (-u) 0 ∧ (fun q : ℝ => -u * q) 0 = 0 := by
  obtain ⟨cd, hcd, u, hu, hFP, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, u, hu, fun k H hs htr htl => ⟨?_, ?_, by simp⟩⟩
  · rw [hFP k H hs, fp_on_TT _ k H htr htl]; ring
  · simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-u)

/-- **Corollary «The scale-free primitive Hessian is the local Fierz–Pauli form», the coefficient.**
With `K_FP := −Lgen(G⁻¹)(−1, 2, −2, 1)`, normalized so that `K_FP = q_G(k)` times the block form on
the transverse traceless block, the symbol is `c K_FP` with `c = U(0)`, the unit of the one-pole
tangent: `c ≠ 0` and on the TT block the symbol is `U(0) q_G(k) tr(G⁻¹HG⁻¹H)`. -/
theorem fp_coefficient_eq_U0 (hFFT : Cited.FFTOrthogonalSymbols)
    (hU : Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) :
    ∃ cd : Idx n → Idx n → Fin (Fintype.card (Idx n × Idx n)) → Fin (Fintype.card (Idx n × Idx n)) → ℝ,
      densitySym cd = R.K ∧ ∃ c : ℝ, c ≠ 0 ∧
        (∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H →
          symbolQ (c6 cd) k H = c * -(Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H)) ∧
        ∀ k (H : Matrix (Idx n) (Idx n) ℝ), Hᵀ = H → H *ᵥ (R.G⁻¹ *ᵥ k) = 0 →
          trace (R.G⁻¹ * H) = 0 →
          -(Lgen (M := R.G⁻¹) ![-1, 2, -2, 1] k H) = k2 R.G⁻¹ k * trace (R.G⁻¹ * H * R.G⁻¹ * H) ∧
          symbolQ (c6 cd) k H = c * k2 R.G⁻¹ k * trace (R.G⁻¹ * H * R.G⁻¹ * H) := by
  obtain ⟨cd, hcd, u, hu, hFP, -⟩ := R.tensor_pole_master hFFT hU
  refine ⟨cd, hcd, -u, neg_ne_zero.mpr hu, fun k H hs => by rw [hFP k H hs]; ring,
    fun k H hs htr htl => ⟨by rw [fp_on_TT _ k H htr htl]; ring, ?_⟩⟩
  rw [hFP k H hs, fp_on_TT _ k H htr htl]; ring

end PrimitiveRealization

end QEG.PaperI
