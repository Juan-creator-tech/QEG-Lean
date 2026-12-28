module

public import Mathlib

/-!
# Paper IV, Theorem 12.2: oscillatory memory of a finite eliminated block

Neutral copy of `memory_spectral_form` (formerly in `Partials2`, which imports old-layer
modules), and the boundary-value statement on a spectral gap.
-/

@[expose] public section

open Matrix Filter Topology ComplexOrder

namespace QEG.PaperIV.ThermalMemory

/-- **Spectral form of the eliminated resolvent**: for a self-adjoint block `H_Q = Σ λ_j P_j` with
orthogonal spectral projectors (`P_i P_j = δ_ij P_j`, `Σ P_j = 1`), and `z` off the spectrum,
`(z − H_Q) Σ_j (z − λ_j)⁻¹ P_j = 1`, so `Σ_M(z) = Σ_j V†P_jV/(z − λ_j)` is rational with simple poles at
the eigenvalues, and each residue `V†P_jV` is positive semidefinite. -/
theorem memory_spectral_form {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [DecidableEq ι] (P : ι → Matrix n n ℂ) (lam : ι → ℝ)
    (horth : ∀ i j, P i * P j = if i = j then P j else 0) (hsum : ∑ j, P j = 1)
    (hsa : ∀ j, (P j)ᴴ = P j) (z : ℂ) (hz : ∀ j, z ≠ lam j) :
    (z • 1 - ∑ j, (lam j : ℂ) • P j) * (∑ j, (z - lam j)⁻¹ • P j) = 1 ∧
    ∀ {m : Type*} [Fintype m] (V : Matrix n m ℂ) (j : ι), (Vᴴ * P j * V).PosSemidef := by
  refine ⟨?_, fun V j => ?_⟩
  · have hP : ∀ i, (z • (1 : Matrix n n ℂ) - ∑ j, (lam j : ℂ) • P j) * P i = (z - lam i) • P i := by
      intro i
      rw [sub_mul, Finset.sum_mul, smul_mul_assoc, Matrix.one_mul]
      simp_rw [smul_mul_assoc, horth]
      simp [sub_smul]
    rw [Finset.mul_sum]
    simp_rw [mul_smul_comm, hP, smul_smul]
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hz i)), one_smul]
  · have hPP : P j = (P j)ᴴ * P j := by
      rw [hsa, horth]; simp
    have : Vᴴ * P j * V = (P j * V)ᴴ * (P j * V) := by
      calc Vᴴ * P j * V = Vᴴ * (P j * P j) * V := by rw [horth]; simp
        _ = (P j * V)ᴴ * (P j * V) := by rw [conjTranspose_mul, hsa]; simp [Matrix.mul_assoc]
    rw [this]; exact posSemidef_conjTranspose_mul_self _

/-! ## Principal part with the carrier null cone (Thm. `thm:massmatrix`) -/


/-- **Boundary values on a spectral gap**: off the eigenvalues, the spectral sum
`Σ_j (z − λ_j)⁻¹ A_j` is continuous in `z`, so its boundary value from the upper half-plane at a
real `ω` is its value at `ω`; with Hermitian residues `A_j` that value is Hermitian, i.e. its
imaginary (anti-Hermitian) part vanishes. -/
theorem boundary_selfadjoint {n ι : Type*} [Fintype n] [Fintype ι]
    (A : ι → Matrix n n ℂ) (lam : ι → ℝ) (hA : ∀ j, (A j)ᴴ = A j) (ω : ℝ)
    (hω : ∀ j, ω ≠ lam j) :
    Tendsto (fun ε : ℝ => ∑ j, ((ω : ℂ) + ε * Complex.I - lam j)⁻¹ • A j) (𝓝 0)
        (𝓝 (∑ j, ((ω : ℂ) - lam j)⁻¹ • A j)) ∧
      (∑ j, ((ω : ℂ) - lam j)⁻¹ • A j)ᴴ = ∑ j, ((ω : ℂ) - lam j)⁻¹ • A j := by
  constructor
  · have hc : Continuous (fun ε : ℝ => (ε : ℂ)) := Complex.continuous_ofReal
    refine tendsto_finsetSum _ fun j _ => ?_
    have hne : ((ω : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - lam j) ≠ 0 := by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      rw [sub_ne_zero]; exact_mod_cast hω j
    have h1 : Tendsto (fun ε : ℝ => ((ω : ℂ) + ε * Complex.I - lam j)) (𝓝 0)
        (𝓝 ((ω : ℂ) + ((0 : ℝ) : ℂ) * Complex.I - lam j)) :=
      ((continuous_const.add (hc.mul continuous_const)).sub continuous_const).tendsto 0
    have h2 := (h1.inv₀ hne).smul_const (A j)
    simpa using h2
  · rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, hA]
    congr 1
    rw [Complex.star_def, map_inv₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]

end QEG.PaperIV.ThermalMemory
