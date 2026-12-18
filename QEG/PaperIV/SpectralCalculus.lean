module

public import Mathlib
public import QEG.PaperV.FiniteEvolution

/-!
# Paper IV: functional-calculus statements

* `vnEntropy`, `vnEntropy_eq`, `vnEntropy_unitary_conj`, `entropy_conserved`: the fine-grained
  entropy `-tr(ρ log ρ)` of a closed finite realization is constant under the unitary evolution;
* `matLog_smul`, `compactReturn_scale`, `logdet_scale`: the compact return `R exp(i(log P)_TF)` is
  invariant under volume scaling, and `log det(aC) = 3 log a + log det C`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV
open QEG.PaperV

section Entropy
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fine-grained entropy `-tr(ρ log ρ)` (units `k_B = 1`) via the functional calculus. -/
noncomputable def vnEntropy (ρ : Matrix n n ℂ) : ℝ :=
  -(trace (cfc (fun x : ℝ => x * Real.log x) ρ)).re

theorem vnEntropy_unitary_conj (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian)
    (u : unitary (Matrix n n ℂ)) :
    vnEntropy ((u : Matrix n n ℂ) * ρ * star (u : Matrix n n ℂ)) = vnEntropy ρ := by
  unfold vnEntropy
  have hc : Continuous (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u) := by
    show Continuous fun x : Matrix n n ℂ => (u : Matrix n n ℂ) * x * star (u : Matrix n n ℂ)
    exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have h := StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u)
    (fun x : ℝ => x * Real.log x) ρ Real.continuous_mul_log.continuousOn hc
    (by exact hρ.isSelfAdjoint) (by
      show IsSelfAdjoint ((u : Matrix n n ℂ) * ρ * star (u : Matrix n n ℂ))
      exact (hρ.isSelfAdjoint).conjugate _)
  simp only [Unitary.conjStarAlgAut_apply] at h
  rw [← h, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

/-- The definition is `-tr(ρ log ρ)`: `cfc (x log x) ρ = ρ · log ρ`. -/
theorem vnEntropy_eq (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    vnEntropy ρ = -(trace (ρ * cfc Real.log ρ)).re := by
  have ha : IsSelfAdjoint ρ := hρ.isSelfAdjoint
  have hfin := (Matrix.finite_real_spectrum (A := ρ))
  unfold vnEntropy
  rw [cfc_mul (fun x : ℝ => x) Real.log ρ (by fun_prop) (hfin.continuousOn _), cfc_id' ℝ ρ]

theorem entropy_conserved (ħ : ℝ) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (t : ℝ) :
    vnEntropy (evo ħ H t * ρ * (evo ħ H t)ᴴ) = vnEntropy ρ := by
  have hu := evo_unitary ħ hH t
  have hm : evo ħ H t ∈ unitary (Matrix n n ℂ) := by
    rw [Unitary.mem_iff, star_eq_conjTranspose]; exact hu
  simpa [star_eq_conjTranspose] using vnEntropy_unitary_conj ρ hρ ⟨_, hm⟩

end Entropy

section CompactReturn

/-- Matrix logarithm of a symmetric matrix by the functional calculus. -/
noncomputable def matLog (P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ := cfc Real.log P

/-- Traceless part on `3 × 3` matrices. -/
noncomputable def tf3 (X : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  X - (trace X / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- The compact return `Φ_c = R exp(i (log P)_TF)` of a polar pair `(R, P)`. -/
noncomputable def compactReturn (R P : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  R.map Complex.ofReal * NormedSpace.exp (Complex.I • (tf3 (matLog P)).map Complex.ofReal)

lemma tf3_add_scalar (c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    tf3 (c • (1 : Matrix (Fin 3) (Fin 3) ℝ) + X) = tf3 X := by
  unfold tf3
  rw [trace_add, trace_smul, trace_one]
  simp only [Fintype.card_fin, smul_eq_mul]
  rw [add_div, add_smul]
  have : (c * (3 : ℕ) / 3) = c := by push_cast; ring
  rw [this]; abel

/-- `log(aP) = (log a)·1 + log P` for `a > 0` and `P` positive definite. -/
theorem matLog_smul {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef) {a : ℝ} (ha : 0 < a) :
    matLog (a • P) = Real.log a • (1 : Matrix (Fin 3) (Fin 3) ℝ) + matLog P := by
  have hsa : IsSelfAdjoint P := hP.isHermitian.isSelfAdjoint
  have hfin := (Matrix.finite_real_spectrum (A := P))
  unfold matLog
  rw [← cfc_comp_smul a Real.log P ((hfin.image _).continuousOn _)]
  have hpos : ∀ x ∈ spectrum ℝ P, 0 < x := by
    intro x hx
    rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hP.eigenvalues_pos i
  rw [cfc_congr (g := fun x => Real.log a + Real.log x) (fun x hx => by
      simp only [smul_eq_mul]; exact Real.log_mul ha.ne' (hpos x hx).ne'),
    cfc_const_add _ _ _ (hfin.continuousOn _), Algebra.algebraMap_eq_smul_one]

/-- **The compact return is invariant under volume scaling** (Lemma `colorvolumefibre`):
`Φ_c(R, aP) = Φ_c(R, P)` for `a > 0`, while `det(aC) = a³ det C`. -/
theorem compactReturn_scale (R : Matrix (Fin 3) (Fin 3) ℝ) {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P.PosDef) {a : ℝ} (ha : 0 < a) :
    compactReturn R (a • P) = compactReturn R P ∧
      ∀ C : Matrix (Fin 3) (Fin 3) ℝ, (a • C).det = a ^ 3 * C.det := by
  refine ⟨?_, fun C => by rw [det_smul, Fintype.card_fin]⟩
  unfold compactReturn
  rw [matLog_smul hP ha, tf3_add_scalar]

/-- The volume coordinate: `log det(aC) = 3 log a + log det C` for `det C > 0`. -/
theorem logdet_scale {C : Matrix (Fin 3) (Fin 3) ℝ} (hC : 0 < C.det) {a : ℝ} (ha : 0 < a) :
    Real.log (a • C).det = 3 * Real.log a + Real.log C.det := by
  rw [det_smul, Fintype.card_fin, Real.log_mul (by positivity) hC.ne', Real.log_pow]
  push_cast; ring


end CompactReturn

end QEG.PaperIV
