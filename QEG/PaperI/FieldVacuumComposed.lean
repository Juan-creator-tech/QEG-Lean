module

public import QEG.PaperI.FieldVacuum

/-!
# Paper I, Proposition «The represented field state is the Fock vacuum», composed

On a finite family of modes in the energy frame (`R(t) = exp(tB)`, `B` skew-symmetric and
invertible, `J = B|B|⁻¹`, `g = 1`, `Ω(x, y) = xᵀ J y`), a centred quasi-free state
`ω(W(x)) = exp(−xᵀTx/4ħ)` is a positive-definite function for the Weyl relations
(`QuasiFreeState`). The criterion for a `J`-linear covariance is cited
(`Cited.QuasiFreeCriterion`, Bratteli–Robinson 1997, §5.2.3; Manuceau–Verbeure 1968): positivity
holds exactly when `T − 1 ≥ 0`. Return invariance of the state makes `T` commute with `J`
(`covariance_commutes`), so `T = 1 + 2N`, `N ≥ 0` (`invariant_state_occupation`); the energy of the
occupation above the vacuum is `tr(|B| N) ≥ 0`, zero exactly for `N = 0`, and the least-energy
invariant state is the Fock vacuum `T = 1` (`field_state_is_vacuum`).
-/

@[expose] public section

namespace QEG.PaperI.FieldFock

open Matrix
open scoped Matrix.Norms.Operator MatrixOrder

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **A centred quasi-free state of the Weyl relations** with covariance `T` at `ħ > 0`: the kernel
`K(x, y) = exp(i Ω(x, y)/2ħ) exp(−(y − x)ᵀT(y − x)/4ħ)` of `ω(W(x)* W(y))` is positive
semidefinite. -/
def QuasiFreeState (Ωm T : Matrix n n ℝ) (ħ : ℝ) : Prop :=
  ∀ (m : ℕ) (x : Fin m → n → ℝ) (c : Fin m → ℂ),
    ∃ r : ℝ, 0 ≤ r ∧ (∑ i, ∑ j, star (c i) * c j *
      Complex.exp (Complex.I * ((x i ⬝ᵥ (Ωm *ᵥ x j) : ℝ) : ℂ) / (2 * ħ)) *
      Complex.exp (-(((x j - x i) ⬝ᵥ (T *ᵥ (x j - x i)) : ℝ) : ℂ) / (4 * ħ))) = r

/-- **The quasi-free positivity criterion for a `J`-linear covariance** (cited: Bratteli–Robinson,
*Operator Algebras and Quantum Statistical Mechanics 2*, §5.2.3; Manuceau–Verbeure 1968), in an
orthonormal frame with a compatible complex structure (`J² = −1`, `JᵀJ = 1`, `Ω(x, y) = xᵀJy`):
a symmetric covariance commuting with `J` defines a state exactly when `T − 1 ≥ 0`. -/
def Cited.QuasiFreeCriterion : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (J T : Matrix n n ℝ) (ħ : ℝ), 0 < ħ →
    J * J = -1 → Jᵀ * J = 1 → Tᵀ = T → Commute T J →
      (QuasiFreeState J T ħ ↔ (T - 1).PosSemidef)

/-- **An invariant quasi-free state is an occupation above the vacuum**: `T = 1 + 2N`, `N ≥ 0`,
with `N` commuting with the generator. -/
theorem invariant_state_occupation (hQF : Cited.QuasiFreeCriterion) (B T : Matrix n n ℝ)
    (hB : Bᵀ = -B) (hu : IsUnit B) (ħ : ℝ) (hħ : 0 < ħ) (hT : Tᵀ = T)
    (hinv : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B) = T)
    (hstate : QuasiFreeState (B * (CFC.sqrt (Bᵀ * B))⁻¹) T ħ) :
    ∃ N : Matrix n n ℝ, T = 1 + (2 : ℝ) • N ∧ N.PosSemidef ∧ Commute N B := by
  obtain ⟨P, J, hPd, hJd, -, -, hJ2, -, hJt, -, -⟩ := field_J B hB hu
  obtain ⟨hTB, -, hTJ⟩ := covariance_commutes B T hB hinv
  rw [← hPd, ← hJd] at hTJ
  rw [← hPd, ← hJd] at hstate
  have hpsd := (hQF n J T ħ hħ hJ2 hJt hT hTJ).1 hstate
  refine ⟨(1 / 2 : ℝ) • (T - 1), ?_, ?_, ?_⟩
  · rw [smul_smul]; norm_num
  · exact hpsd.smul (by norm_num)
  · exact (hTB.sub_left (Commute.one_left B)).smul_left _

/-- **The represented field state is the Fock vacuum**: among the invariant quasi-free states,
whose occupation `N ≥ 0` has energy `tr(|B| N) ≥ 0` above the vacuum, the one carrying no
occupation (least energy) has `T = 1`. -/
theorem field_state_is_vacuum (hQF : Cited.QuasiFreeCriterion) (B T : Matrix n n ℝ)
    (hB : Bᵀ = -B) (hu : IsUnit B) (ħ : ℝ) (hħ : 0 < ħ) (hT : Tᵀ = T)
    (hinv : ∀ t : ℝ, (NormedSpace.exp (t • B))ᵀ * T * NormedSpace.exp (t • B) = T)
    (hstate : QuasiFreeState (B * (CFC.sqrt (Bᵀ * B))⁻¹) T ħ)
    (hmin : trace (CFC.sqrt (Bᵀ * B) * ((1 / 2 : ℝ) • (T - 1))) ≤ 0) :
    T = 1 := by
  obtain ⟨N, hTN, hN, -⟩ := invariant_state_occupation hQF B T hB hu ħ hħ hT hinv hstate
  obtain ⟨P, J, hPd, -, hPP, -, -, -, -, -, hpos⟩ := field_J B hB hu
  have hPpos : P.PosDef := by
    have hP0 : 0 ≤ P := by rw [hPd]; exact CFC.sqrt_nonneg _
    refine hP0.posSemidef.posDef_iff_isUnit.2 ?_
    have hBdet := (isUnit_iff_isUnit_det B).mp hu
    have : P.det * P.det = (B.det) * (B.det) * (-1) ^ Fintype.card n := by
      rw [← det_mul, hPP, det_neg, det_mul]; ring
    refine (isUnit_iff_isUnit_det P).2 (isUnit_iff_ne_zero.mpr fun h0 => ?_)
    rw [h0, zero_mul] at this
    exact mul_ne_zero (mul_ne_zero hBdet.ne_zero hBdet.ne_zero) (pow_ne_zero _ (by norm_num))
      this.symm
  have hNe : (1 / 2 : ℝ) • (T - 1) = N := by
    rw [hTN, add_sub_cancel_left, smul_smul]; norm_num
  rw [hNe, ← hPd] at hmin
  obtain ⟨h0, h1⟩ := vacuum_least_energy P N hPpos hN
  have hN0 : N = 0 := h1.1 (le_antisymm hmin h0)
  rw [hTN, hN0, smul_zero, add_zero]

end QEG.PaperI.FieldFock
