module

public import QEG.Unification.Chain.PhaseHistory
public import QEG.PaperIII.CubeCochain
public import QEG.PaperIII.GravityExchange
public import QEG.PaperIII.TorsionalChain
public import QEG.Unification.Chain.Calibration

@[expose] public section

/-!
# Paper III, §8: the azimuthal torsional normalization on the chain

`Kmu_chain` (Theorem 8.7): the quarter-turn response of a normalized transverse direction is
`π/2` from the postulate (`quarter_response`, G&E phase loop); the torsional readout is the ordinary
trace over the rank-two transverse fibre `P_T = I − k kᵀ` (both transverse directions are physical
channels, Gauss reduction, long Paper II Thm 6.24 = AFLB row 1184), so `K_μ = tr(Υ P_T) = π`.
-/

namespace QEG.PaperIII

open QEG.Unification.Chain QEG.PaperI Matrix

/-- **`K_μ = π`** (Theorem 8.7), from the postulate. -/
theorem Kmu_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {g : ℝ} (L : PhaseLoop 𝒲 g) (k : Fin 3 → ℝ)
    (hk : k ⬝ᵥ k = 1) :
    (L.quarter.response • (1 - vecMulVec k k : Matrix (Fin 3) (Fin 3) ℝ)).trace = Real.pi := by
  rw [quarter_response h𝒲 L, trace_smul, (transverse_projector k hk).2.1, smul_eq_mul]; ring

/-- **The torsional stiffness is the permeability** (Proposition 8.9): the torsional potential `A_T` is
defined by `∇ × A_T = H = μ⁻¹ B`; the torsional energy `½ κ_T |H|²` and the Maxwell magnetic energy
`½ μ⁻¹ |B|²` are one quadratic form on the one static transverse block (one block, one Hessian, one
modulus: Paper I Lemma 5.24, G&E row 90 `calibration`). Then `κ_T = μ`. -/
theorem torsional_maxwell (μ κT : ℝ) (hμ : 0 < μ)
    (hone : ∀ H : Fin 3 → ℝ, 1 / 2 * κT * (H ⬝ᵥ H) = 1 / 2 * μ⁻¹ * ((μ • H) ⬝ᵥ (μ • H))) :
    κT = μ := by
  have h := (torsional_dual_charts μ hμ)
  apply h 0 |>.2.2.2
  intro H
  rw [hone H, (torsional_dual_charts μ hμ H).1]

/-- **The torsional stiffness is the permeability, on the chain** (Proposition 8.9). The torsional
energy of the static transverse datum is `½ κ |H|²` with `κ` the carrier modulus of the torsional
port (`TorsionalPort.K_eq`); its Maxwell magnetic energy is `½ μ⁻¹ |B|²` with `B = μ H` (definition of
the torsional potential, `∇ × A_T = H = μ⁻¹ B`). The two are two determinations of the energy of one
static datum, read as one quantity (`factorWorld`, the `oneScalar` pattern), and the postulate makes
them equal. Declared exclusion: the reciprocal chart `B = μ⁻¹ H` (coefficient `μ⁻¹` for `A_T`) would
make `μ` a compliance, contrary to the prescribed-flux reading of the Coulomb coefficient (G&E row
290). Then `μ = κ`. -/
theorem torsional_maxwell_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (T : TorsionalPort) (μ : ℝ)
    (hμ : 0 < μ)
    (hread : ∀ H : Fin 3 → ℝ, (factorWorld 𝒲.B fun b : Bool =>
      if b then 1 / 2 * T.κ * (H ⬝ᵥ H) else 1 / 2 * μ⁻¹ * ((μ • H) ⬝ᵥ (μ • H))).Part 𝒲) :
    T.κ = μ := by
  apply torsional_maxwell μ T.κ hμ
  intro H
  have := one_factor ((hread H).single h𝒲) true false
  simpa using this

section Permeability
open QEG.TT QEG.FPGeneral QEG.PaperI.Symbol QEG.PaperI.Density QEG.PaperI.Block QEG.PaperII
variable {n : ℕ} {hODE : PaperI.Cited.ConstantCoefficientDimension} {M : CarrierModel}

/-- the phase data of the static ports whose comparison, in the unit of the phase, is not zero -/
abbrev PhaseData {W : World} (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4) {N : ℕ} {𝓛 : JPt N → ℝ}
    (P : StaticPorts W R.toPrimitiveRealization e 𝓛 R.ds) : Type :=
  {a // a ∈ PhaseBlock R.G⁻¹ R.ds P.k ∧ phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a) ≠ 0}

/-- **The torsional modulus is the permeability** (Proposition 8.9), on the chain of the postulate.
The Maxwell side is the magnetic coefficient of the joint action: the stiffness of the transverse
phase block of G&E, in the chart fixed by its static ports (the datum prepared by its bare source,
the prescribed current, and read; `StaticPorts`), is `μ` times the comparison `|k|²|ℓ a|²`, i.e.
`½ μ |∇ × A_T|²` with `A_T = ℓ a` (`calibration`, G&E rows 90, 209). The chart is not a convention: the bare source of the
phase block is a current, and a prescribed current fixes `H` independently of the medium
(`∇ × H = J`), so comparing on the datum prepared by its source is comparing in the `H` chart,
`∇ × A_T = H`, with energy `½ μ |H|² = ½ μ⁻¹ |B|²`; this is the prescribed-flux reading of G&E row 290
and it excludes the reciprocal `κ_T = μ⁻¹`. The torsional side is the carrier
modulus `T.κ` of the torsional port (`TorsionalPort.K_eq`). The two are two determinations of the
modulus of one static transverse datum, read as one quantity (`factorWorld`); the postulate gives
`T.κ = μ`. Phase data exist, so the conclusion is not vacuous. -/
theorem permeability_chain {W : World} (hW : W.SingleSubstrate) (R : HistoryRealization hODE M n) (e : Idx n ≃ Fin 4)
    (J : JointCarrier W R.toFlatRealization e) (hSF : PaperI.Cited.SchurFrobenius) (hFFT : PaperI.Cited.FFTOrthogonalSymbols)
    (hU : PaperI.Symbol.Cited.SymbolUnique (EuclideanSpace ℝ (Idx n))) {s c z θ : ℝ} (hs : s = 1 ∨ s = -1)
    (hflat : OnSheet s (flatG R.toFlatRealization e)) (hsel : Selected J.𝓛 s c z θ) (hc : c ≠ 0)
    (P : StaticPorts W R.toPrimitiveRealization e J.𝓛 R.ds) (T : TorsionalPort)
    (hread : (factorWorld W.B fun v : Option (PhaseData R e P) => v.elim T.κ fun a =>
      phaseStiff J.𝓛 (flatG R.toFlatRealization e) (fun i => P.k (e.symm i)) (fun i => a.val (e.symm i)) (fun i => a.val (e.symm i)) /
        phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a.val)).Part W) :
    ∃ μ : ℝ, μ ≠ 0 ∧ (∀ a ∈ PhaseBlock R.G⁻¹ R.ds P.k, phaseStiff J.𝓛 (flatG R.toFlatRealization e) (fun i => P.k (e.symm i))
        (fun i => a (e.symm i)) (fun i => a (e.symm i)) = μ * phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a)) ∧
      Nonempty (PhaseData R e P) ∧ T.κ = μ := by
  obtain ⟨μ, hμ, -, -, -, hA⟩ := calibration hW R e J hSF hFFT hU hs hflat hsel hc P
  have hs2 : s ^ 2 = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hMs : (R.G⁻¹)ᵀ = R.G⁻¹ := by rw [transpose_nonsing_inv, R.G_symm]
  have hcomm : ∀ x y : Idx n → ℝ, x ⬝ᵥ R.G⁻¹ *ᵥ y = y ⬝ᵥ R.G⁻¹ *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hMs, dotProduct_comm]
  obtain ⟨a, ha0, haf⟩ := exists_ann (m := 2) (by norm_num) e ![(Matrix.toBilin' R.G⁻¹).flip P.k, (Matrix.toBilin' R.G⁻¹).flip R.ds]
  have ha : a ∈ PhaseBlock R.G⁻¹ R.ds P.k := ⟨by simpa [Matrix.toBilin'_apply'] using haf 0, by simpa [Matrix.toBilin'_apply'] using haf 1⟩
  have hst : R.toPrimitiveRealization.Gb R.ds a = 0 := by rw [PrimitiveRealization.Gb_apply, hcomm]; exact ha.2
  have hk := space_pos R hSF hFFT hU P.k_static P.k_ne
  have pa := space_pos R hSF hFFT hU hst ha0
  have hell : phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a) = P.ell ^ 2 * phaseCmp (spaceM R.G⁻¹ R.ds) P.k a := by
    unfold phaseCmp k2; rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hcmp : phaseCmp (spaceM R.G⁻¹ R.ds) P.k (P.ell • a) ≠ 0 := by
    rw [hell]; exact mul_ne_zero (pow_ne_zero 2 P.ell_ne) (mul_pos hk pa).ne'
  let d : PhaseData R e P := ⟨a, ha, hcmp⟩
  have h1 := one_factor (hread.single hW) none (some d)
  simp only [Option.elim] at h1
  rw [hA a ha, mul_div_assoc, div_self hcmp, mul_one] at h1
  exact ⟨μ, hμ, hA, ⟨d⟩, h1⟩

end Permeability

end QEG.PaperIII
