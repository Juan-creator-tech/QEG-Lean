module

public import QEG.PaperIII.SecondDepth
public import QEG.PaperIII.CubeCochain

/-!
# Paper III, Theorem 8.22 (eq. `qegexactFEB`): the direct factors from the derived shell operators

The electric and magnetic factors are computed from the derived cochain operators, with no literal spectrum:
`A_E = ½ d₁ᵀd₁ = 2Π_dip + 3Π_q` (`AE_shells`), `Π_dip`, `Π_q` orthogonal idempotents (`sandwich_mul`),
`tr Π_dip = 3`, `tr Π_q = 2` (`shell_traces`), and `A_B := 2Π_dip` (definition of the paper, `Π_dip` the
spectral projector of `A_E` at its lower shell). The trace over the twelve edges equals the coexact trace
because `A_E(1 + αA_E)⁻¹` is a shell operator (it annihilates the exact subspace).
* `shell_resolvent`: `(1 + αA_E)⁻¹ = 1 + S(x, y)`, `x = −α/(4(1+2α))`, `y = −α/(24(1+3α))`;
* `electric_factor`: `1 + α·(1/5)·tr(A_E(1 + αA_E)⁻¹) = F_E(α)`;
* `magnetic_factor`: `1 + α·(1/3)·tr(A_B(1 + αA_B)⁻¹) = F_B(α)`.
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix QEG.PaperIII.Cube

/-- The edge operator `A_E` annihilates the exact subspace `Ran d₀` (`cochain_complex`), so the trace over
the twelve edges of any `A_E f(A_E)` equals the coexact trace. -/
theorem AE_exact : AE * toR d0 = 0 := by
  rw [AE, Matrix.smul_mul, Matrix.mul_assoc, ← toR_mul, cochain_complex]
  simp [toR]

theorem AE_sandwich : AE = sandwich (1 / 4) (1 / 24) := by
  rw [AE_shells, Pdip_sandwich, Pq, sandwich_smul, sandwich_smul, sandwich_add]; norm_num

theorem shell_resolvent (α : ℝ) (hα : 0 ≤ α) :
    (1 + α • AE)⁻¹ = 1 + sandwich (-α / (4 * (1 + 2 * α))) (-α / (24 * (1 + 3 * α))) := by
  apply Matrix.inv_eq_right_inv
  rw [AE_sandwich, sandwich_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
    sandwich_mul, add_assoc, ← add_assoc (sandwich _ _), sandwich_add, sandwich_add]
  have h1 : (0 : ℝ) < 1 + 2 * α := by linarith
  have h2 : (0 : ℝ) < 1 + 3 * α := by linarith
  have hz : sandwich 0 0 = 0 := by simp [sandwich]
  rw [show -α / (4 * (1 + 2 * α)) + α * (1 / 4) + 8 * (α * (1 / 4)) * (-α / (4 * (1 + 2 * α))) = 0 by
      field_simp; ring,
    show -α / (24 * (1 + 3 * α)) + α * (1 / 24) + 72 * (α * (1 / 24)) * (-α / (24 * (1 + 3 * α))) = 0 by
      field_simp; ring, hz, add_zero]

theorem electric_factor (α : ℝ) (hα : 0 ≤ α) :
    1 + α * ((1 / 5) * (AE * (1 + α • AE)⁻¹).trace) = FE α := by
  rw [shell_resolvent α hα, Matrix.mul_add, Matrix.mul_one, AE_sandwich, sandwich_mul, sandwich_add,
    trace_sandwich]
  have h1 : (0 : ℝ) < 1 + 2 * α := by linarith
  have h2 : (0 : ℝ) < 1 + 3 * α := by linarith
  unfold FE
  rw [show (1 + 5 * α + 6 * α ^ 2) = (1 + 2 * α) * (1 + 3 * α) by ring]
  field_simp; ring

noncomputable def AB : Matrix (Fin 12) (Fin 12) ℝ := (2 : ℝ) • Pdip

theorem magnetic_factor (α : ℝ) (hα : 0 ≤ α) :
    1 + α * ((1 / 3) * (AB * (1 + α • AB)⁻¹).trace) = FB α := by
  have h1 : (0 : ℝ) < 1 + 2 * α := by linarith
  have hAB : AB = sandwich (1 / 4) 0 := by
    rw [AB, Pdip_sandwich, sandwich_smul]; norm_num
  have hinv : (1 + α • AB)⁻¹ = 1 + sandwich (-α / (4 * (1 + 2 * α))) 0 := by
    apply Matrix.inv_eq_right_inv
    rw [hAB, sandwich_smul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      sandwich_mul, add_assoc, ← add_assoc (sandwich _ _), sandwich_add, sandwich_add]
    have hz : sandwich 0 0 = 0 := by simp [sandwich]
    rw [show -α / (4 * (1 + 2 * α)) + α * (1 / 4) + 8 * (α * (1 / 4)) * (-α / (4 * (1 + 2 * α))) = 0 by
        field_simp; ring]
    simp [hz]
  rw [hinv, Matrix.mul_add, Matrix.mul_one, hAB, sandwich_mul, sandwich_add, trace_sandwich]
  unfold FB
  field_simp; ring

end QEG.PaperIII
