module

public import QEG.PaperIII.SecondDepthContraction
public import QEG.PaperIII.ChannelTrace
public import QEG.PaperV.SupplementIV

/-!
# Paper III, Supplementary Theorem S5.28: nested Schur composition of phase and trace–shear returns

* `phase_walsh_commute`: an operator `1 ⊗ K` on `Q_f ⊗ V_φ` (the phase line carries no spatial index)
  commutes with every spatial operator `W ⊗ 1`, in particular with the Walsh transform, so the
  joint fibre is `Q_f ⊗ V_φ` and the phase loop acts as `I_{Q_f} ⊗ K_φΥ_φ`.
* `ptrace`, `ptrace_identity_tensor`: the closure `id ⊗ 𝒞_{V_φ}` of `I ⊗ M` is `tr(M)·I`.
* `phase_closure`: on the chain, the closure of the completed loop is `4π²z·I_{Q_f}`, and its history
  determination is `P.load = 4π²(1 − e^{−z})`.
* `constant_shift`: a constant self-energy `c·Q_f` adds to `Q_f(H − E₀)Q_f` as the shift `E₀ ↦ E₀ + c`.
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix Real QEG.Unification.Chain QEG.PaperI QEG.Gravity.Alpha
open scoped Kronecker

section Tensor
variable {m v : Type*} [Fintype m] [Fintype v] [DecidableEq m] [DecidableEq v]

/-- The closure `id_{Q_f} ⊗ 𝒞_{V_φ}`: partial trace over the phase fibre. -/
def ptrace (X : Matrix (m × v) (m × v) ℝ) : Matrix m m ℝ := fun i j => ∑ k, X (i, k) (j, k)

/-- **Theorem S5.28 (commutation)**: `1 ⊗ K` commutes with every `W ⊗ 1`. -/
theorem phase_walsh_commute (W : Matrix m m ℝ) (K : Matrix v v ℝ) :
    (W ⊗ₖ (1 : Matrix v v ℝ)) * ((1 : Matrix m m ℝ) ⊗ₖ K) =
      ((1 : Matrix m m ℝ) ⊗ₖ K) * (W ⊗ₖ (1 : Matrix v v ℝ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]; simp

omit [Fintype m] in
/-- **Theorem S5.28 (closure)**: `(id ⊗ 𝒞_V)(I ⊗ M) = tr(M)·I`; for `M = λ·I_V` this is `(dim V)λ·I`. -/
theorem ptrace_identity_tensor (M : Matrix v v ℝ) :
    ptrace ((1 : Matrix m m ℝ) ⊗ₖ M) = trace M • (1 : Matrix m m ℝ) := by
  ext i j
  simp only [ptrace, kroneckerMap_apply, smul_apply, smul_eq_mul, trace, diag]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- **Theorem S5.28 (spectral shift)**: for an idempotent `Q`,
`Q(H − E₀)Q − cQ = Q(H − (E₀ + c))Q`. -/
theorem constant_shift (Q H : Matrix m m ℝ) (hQ : Q * Q = Q) (E c : ℝ) :
    Q * (H - E • 1) * Q - c • Q = Q * (H - (E + c) • 1) * Q := by
  have : Q * ((E + c) • (1 : Matrix m m ℝ)) * Q = E • Q + c • Q := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ, add_smul]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, this,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ]; abel

end Tensor

/-- **Theorem S5.28 (on the chain)**: for the phase carrier, the completed loop `K_φΥ_φ` on the
two-dimensional phase fibre has trace `πg = 4π²z` (`loop_trace`, `g_eq`), so the closure of
`I_{Q_f} ⊗ K_φΥ_φ` over `V_φ` is `4π²z·I_{Q_f}`, and the history determination of the same loop is
`P.load = 4π²(1 − e^{−z})` (`load_eq`). -/
theorem phase_closure {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) (m : Type*)
    [Fintype m] [DecidableEq m] :
    ptrace ((1 : Matrix m m ℝ) ⊗ₖ
        (P.loop.K * (P.loop.quarter.response • (1 : Matrix (Fin 2) (Fin 2) ℝ)))) =
      (4 * π ^ 2 * P.z) • (1 : Matrix m m ℝ) ∧ P.load = 4 * π ^ 2 * (1 - exp (-P.z)) := by
  refine ⟨?_, P.load_eq h𝒲⟩
  rw [ptrace_identity_tensor, loop_trace h𝒲 P.loop, P.g_eq h𝒲]
  congr 1; ring

end QEG.PaperIII
