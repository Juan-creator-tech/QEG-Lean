module

public import QEG.PaperIII.SecondDepthContraction
public import QEG.PaperIII.ChannelTrace
public import QEG.PaperV.SupplementIV
public import QEG.PaperIII.EdgeWeight
public import QEG.PaperIII.WalshTensor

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

/-- **Theorem 8.19 (completed first-Haar self-energy)**: if each odd endpoint carries the scalar
`α` times its projector, `Σ_{1,i} = αP_{−,i}`, then `Σ₁ = Σ_iΣ_{1,i} = α A` with `A = Σ_iP_{−,i}`
(row 4669). -/
theorem completed_haar {ι n : Type*} [Fintype ι] (P : ι → Matrix n n ℝ) (α : ℝ) :
    ∑ i, α • P i = α • ∑ i, P i := (Finset.smul_sum).symm

/-- **Theorem S5.28 (history determination of the closure)**: for any phase operator `M_hist` on the
fibre whose trace is the history determination `P.load`, the closure is `P.load·I_{Q_f}`. -/
theorem phase_closure_history {𝒲 : World} (P : PhaseCarrier 𝒲) (m : Type*) [Fintype m]
    [DecidableEq m] (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : trace M = P.load) :
    ptrace ((1 : Matrix m m ℝ) ⊗ₖ M) = P.load • (1 : Matrix m m ℝ) := by
  rw [ptrace_identity_tensor, hM]

section FastBlock

/-- the coordinate embedding of `Sym²(ℝ³)` (six spatial coordinates) into the ten coordinates of
`Sym²(ℝ^{1,3})` -/
def spatialEmb (e : Fin 6 → Fin 10) : Matrix (Fin 10) (Fin 6) ℝ :=
  Matrix.of fun i j => if i = e j then 1 else 0

/-- **Theorem 7.19 (restriction of the unreduced carrier to the fast block)**: (i) on a nonzero Walsh
character the carrier stiffness is `2κ|σ|` times the edge weight (`walsh_tensor`), and the physical
edge weight is `𝖠 = I₁₀` (`EdgePort.A_eq`); (ii) restricted to the six spatial coordinates through
the coordinate embedding (`BᵀB = I₆`), the potential `(|σ|/2)⟨BX, 𝖠BX⟩` is `(|σ|/2)|X|²`, so every
nonzero character carries one trace and five shear coordinates; (iii) the frequency is `√|σ|`
(`freq_eq`); (iv) there are seven nonzero characters, `7 × 6 = 42` coordinates; (v) a quartic vertex
read on the spatial datum, `V(x) = c₄Q₂(Px)²`, is unchanged by non-spatial displacements, so these
are free; (vi) the diagonal edge weight commutes with the spatial projector. -/
theorem fast_block_restriction {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (I : Incidence 𝒲)
    (E : EdgePort 𝒲 10) (e : Fin 6 → Fin 10) (he : Function.Injective e) :
    (∀ (σ : Fin 3 → Bool) (v : Fin 10 → ℝ) (c : Fin 3 → Bool),
      tensorOp I E.A (fun c => walsh σ c • v) c =
        (2 * I.κ 0 * (wt σ : ℝ) * walsh σ c) • v) ∧
    (spatialEmb e)ᵀ * spatialEmb e = 1 ∧
    (∀ (σ : Fin 3 → Bool) (X : Fin 6 → ℝ),
      (wt σ : ℝ) / 2 * ((spatialEmb e *ᵥ X) ⬝ᵥ (E.A *ᵥ (spatialEmb e *ᵥ X))) =
        (wt σ : ℝ) / 2 * (X ⬝ᵥ X)) ∧
    (∀ σ : Fin 3 → Bool, I.freq σ = √(wt σ)) ∧
    (Finset.univ.filter (fun σ : Fin 3 → Bool => wt σ ≠ 0)).card = 7 ∧ 7 * 6 = 42 ∧
    (∀ {k : Type} [AddCommGroup k] [Module ℝ k] (Pm : (Fin 10 → ℝ) →ₗ[ℝ] k) (Q₂ : k → ℝ) (c₄ : ℝ) (x y : Fin 10 → ℝ),
      Pm y = 0 → c₄ * Q₂ (Pm (x + y)) ^ 2 = c₄ * Q₂ (Pm x) ^ 2) ∧
    (∀ (w : Fin 10 → ℝ) (s : Set (Fin 10)) [DecidablePred (· ∈ s)],
      diagonal w * diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) =
        diagonal (fun i => if i ∈ s then (1 : ℝ) else 0) * diagonal w) := by
  have hA := E.A_eq h𝒲
  have hBB : (spatialEmb e)ᵀ * spatialEmb e = 1 := by
    refine Matrix.ext fun j k => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, spatialEmb, of_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [if_neg hjk]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases h1 : i = e j
      · have : e j ≠ e k := fun h2 => hjk (he h2)
        simp [h1, this]
      · simp [h1]
  refine ⟨fun σ v c => ?_, hBB, fun σ X => ?_, fun σ => freq_eq h𝒲 I σ, by decide, by norm_num,
    fun Pm Q₂ c₄ x y hy => by rw [map_add, hy, add_zero], fun w s _ => ?_⟩
  · rw [walsh_tensor h𝒲 I E.A σ v c, hA, one_mulVec]
  · congr 1
    rw [hA, one_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hBB, one_mulVec,
      dotProduct_comm]
  · simp only [diagonal_mul_diagonal, mul_comm]

end FastBlock

end QEG.PaperIII
