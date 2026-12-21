module

public import QEG.FPGeneral

/-!
# Paper I, Theorem «Carrier-determined primitive tensor pole», the case `D = 2`

The Fierz–Pauli line vanishes identically in two dimensions (the linearized Einstein operator is
zero there): `fp_vanishes_two` shows that the Fierz–Pauli combination `(-1, 2, -2, 1)` of the four
invariants is zero for every symmetric `2 × 2` metric, symmetric tensor and covector. Hence a
nonzero tensor pole requires `D ≥ 3` (`tensor_pole_needs_three`).
-/

@[expose] public section

namespace QEG.PaperI.FP2

open Matrix QEG.FPGeneral

/-- **The Fierz–Pauli symbol vanishes identically in two dimensions.** -/
theorem fp_vanishes_two (M H : Matrix (Fin 2) (Fin 2) ℝ) (hM : Mᵀ = M) (hH : Hᵀ = H)
    (k : Fin 2 → ℝ) : Lgen (M := M) ![-1, 2, -2, 1] k H = 0 := by
  have em : M 1 0 = M 0 1 := by simpa using congrFun (congrFun hM 0) 1
  have eh : H 1 0 = H 0 1 := by simpa using congrFun (congrFun hH 0) 1
  have c0 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 0 = -1 := rfl
  have c1 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 1 = 2 := rfl
  have c2 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 2 = -2 := rfl
  have c3 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  simp only [Lgen, c0, c1, c2, c3, I1, I2, I3, I4, k2, trace, diag, mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_two, em, eh]
  ring

/-- **A nonzero tensor pole requires `D ≥ 3`**: in `D = 2` every quadratic symbol on the
Fierz–Pauli line `c · (−1, 2, −2, 1)` vanishes. -/
theorem tensor_pole_needs_three (c : ℝ) (M H : Matrix (Fin 2) (Fin 2) ℝ) (hM : Mᵀ = M)
    (hH : Hᵀ = H) (k : Fin 2 → ℝ) :
    Lgen (M := M) (fun i => c * ![-1, 2, -2, 1] i) k H = 0 := by
  have h := fp_vanishes_two M H hM hH k
  simp only [Lgen] at h ⊢
  linear_combination c * h

end QEG.PaperI.FP2
