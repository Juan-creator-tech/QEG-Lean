module

public import QEG.PaperII.ScalarConditions

/-!
# Lorentz-invariant quadratic forms of the phase two-form (neutral)

`LorentzInv2 F`: `F` is invariant under every proper orthochronous Lorentz transformation `L`
(`L η Lᵀ = η`, `det L = 1`, `L₀₀ > 0`) acting on antisymmetric two-tensors by `A ↦ L A Lᵀ`.
This is the invariance under the Lorentz frame group of the one carrier form (Paper I Cor. 5.14,
row 2734), stated without the frame substrate of the old layer.

`lorentz_quadratic`: a symmetric quadratic form in the six components of `f` with this invariance is
`q₃₃ (|B|² − |E|²) + 2 q₀₃ E·B` (by `PaperII.phase_quadratic_invariants`, using the two rotations
`lz`, `lx` and the boost `lb`).
-/

@[expose] public section

namespace QEG.Unification

open Matrix QEG.PaperII

def LorentzInv2 (F : Matrix (Fin 4) (Fin 4) ℝ → ℝ) : Prop :=
  ∀ L : Matrix (Fin 4) (Fin 4) ℝ, L * gmat * Lᵀ = gmat → L.det = 1 → 0 < L 0 0 →
    ∀ A : Matrix (Fin 4) (Fin 4) ℝ, Aᵀ = -A → F (L * A * Lᵀ) = F A

theorem lz_lorentz' : lz * gmat * lzᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lz, gmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply]
theorem lx_lorentz' : lx * gmat * lxᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lx, gmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply]
theorem lb_lorentz' : lb * gmat * lbᵀ = gmat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [lb, gmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.vecMul, dotProduct,
      Matrix.diagonal_apply] <;> norm_num
theorem lz_det' : lz.det = 1 := by simp [lz, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
theorem lx_det' : lx.det = 1 := by simp [lx, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
theorem lb_det' : lb.det = 1 := by
  simp [lb, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]; norm_num

theorem lorentz_quadratic (q : Matrix (Fin 6) (Fin 6) ℝ) (hs : ∀ a b, q a b = q b a)
    (hinv : LorentzInv2 (fun A => quad q (coords A))) (f : Matrix (Fin 4) (Fin 4) ℝ)
    (hf : fᵀ = -f) :
    quad q (coords f) = q 3 3 * (f 2 3 ^ 2 + f 3 1 ^ 2 + f 1 2 ^ 2 - f 0 1 ^ 2 - f 0 2 ^ 2
      - f 0 3 ^ 2) + 2 * q 0 3 * (f 0 1 * f 2 3 + f 0 2 * f 3 1 + f 0 3 * f 1 2) := by
  refine phase_quadratic_invariants q hs (fun Λ hΛ g hg => ?_) f hf
  rcases hΛ with rfl | rfl | rfl
  · exact hinv lz lz_lorentz' lz_det' (by simp [lz]) g hg
  · exact hinv lx lx_lorentz' lx_det' (by simp [lx]) g hg
  · exact hinv lb lb_lorentz' lb_det' (by simp [lb]) g hg

end QEG.Unification

namespace QEG.Principle

open Matrix QEG.PaperII

theorem gmat_sq' : gmat * gmat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gmat, Matrix.diagonal_apply]

/-- `f_{μν} f^{μν}` for the phase two-form relabelled as `A ↦ g A gᵀ`. -/
noncomputable def phaseInv (A : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := trace (Aᵀ * gmat * A * gmat)

theorem gmat_lorentz_transpose (L : Matrix (Fin 4) (Fin 4) ℝ) (h : L * gmat * Lᵀ = gmat) : Lᵀ * gmat * L = gmat := by
  have h1 : L * (gmat * Lᵀ * gmat) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, gmat_sq']
  have h2 : (gmat * Lᵀ * gmat) * L = 1 := mul_eq_one_comm.mp h1
  calc Lᵀ * gmat * L = gmat * (gmat * Lᵀ * gmat * L) := by
        simp only [← Matrix.mul_assoc, gmat_sq', Matrix.one_mul]
    _ = gmat := by rw [h2, Matrix.mul_one]

theorem phaseInv_invariant (L : Matrix (Fin 4) (Fin 4) ℝ) (h : L * gmat * Lᵀ = gmat) (A : Matrix (Fin 4) (Fin 4) ℝ) :
    phaseInv (L * A * Lᵀ) = phaseInv A := by
  have hT := gmat_lorentz_transpose L h
  unfold phaseInv
  rw [transpose_mul, transpose_mul, transpose_transpose]
  calc trace (L * (Aᵀ * Lᵀ) * gmat * (L * A * Lᵀ) * gmat)
      = trace (L * (Aᵀ * (Lᵀ * gmat * L) * A * Lᵀ * gmat)) := by simp only [Matrix.mul_assoc]
    _ = trace ((Aᵀ * (Lᵀ * gmat * L) * A * Lᵀ * gmat) * L) := trace_mul_comm _ _
    _ = trace (Aᵀ * gmat * A * gmat) := by
        rw [hT]; simp only [Matrix.mul_assoc, hT]


end QEG.Principle
