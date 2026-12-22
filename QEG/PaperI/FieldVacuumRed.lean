module

public import QEG.PaperI.FieldDilation
public import QEG.PaperI.EnergyFrame
public import QEG.PaperI.FieldVacuumComposed

/-!
# Paper I, Proposition «The represented field state is the Fock vacuum», on `Ω_red`

For any finite family of modes of the reduced Cauchy space (regular Cauchy data, any number of
modes and helicity planes), the symplectic matrix is the Gram matrix of `Ω_red`
(`omegaB`), antisymmetric by construction. With the energy Gram matrix `E = S²` (positive), the
energy frame has generator `B = S Ω⁻¹ S` with `Ω_red` read as `B⁻¹` in that frame
(`energy_frame_of_symplectic`), and every represented field state over it is the Fock vacuum
(`FieldState.is_vacuum`).
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory Matrix
open scoped Matrix.Norms.Operator MatrixOrder

/-- The Gram matrix of `Ω_red` on a family of modes. -/
noncomputable def omegaGram {ι : Type} (e : ι → CData) : Matrix ι ι ℝ :=
  Matrix.of fun i j => omegaB (e i) (e j)

theorem omegaB_antisymm (a b : CData) : omegaB a b = -omegaB b a := by
  show omegaRed a.1 b.1 = -omegaRed b.1 a.1
  simp only [omegaRed]
  rw [← integral_neg]
  congr 1; funext x; ring

theorem omegaGram_antisymm {ι : Type} (e : ι → CData) : (omegaGram e)ᵀ = -omegaGram e := by
  ext i j; simp [omegaGram, omegaB_antisymm (e j) (e i)]

/-- **The represented field state is the Fock vacuum, with the symplectic form `Ω_red`.** -/
theorem field_vacuum_red {ι : Type} [Fintype ι] [DecidableEq ι]
    (hQF : FieldFock.Cited.QuasiFreeCriterion) (hP : FieldFock.Cited.QuasiFreePurity)
    (e : ι → CData) (hΩu : IsUnit (omegaGram e)) (E S : Matrix ι ι ℝ) (hS : Sᵀ = S)
    (hSu : IsUnit S) (hSE : S * S = E) {ħ : ℝ} (hħ : 0 < ħ)
    (ω : FieldFock.FieldState (S * (omegaGram e)⁻¹ * S) ħ) :
    (S⁻¹)ᵀ * omegaGram e * S⁻¹ = (S * (omegaGram e)⁻¹ * S)⁻¹ ∧ (S⁻¹)ᵀ * E * S⁻¹ = 1 ∧
      ω.ℓ = 0 ∧ ω.T = 1 := by
  obtain ⟨hBa, hBu, -, hE1, hΩB⟩ :=
    FieldFock.energy_frame_of_symplectic (omegaGram e) E S (omegaGram_antisymm e) hΩu hS hSu hSE
  obtain ⟨hl, -, hT⟩ := ω.is_vacuum hQF hP hBa hBu hħ
  exact ⟨hΩB, hE1, hl, hT⟩

end QEG.PaperI
