module

public import Mathlib

/-!
# Infrared matching of the ultraviolet Hamiltonian (Paper V, Supplement, Prop. S1.61)

On a low-strain, fixed-connectivity configuration the quadratic part of `Ĥ_UV` is `½ q̇ᵀMq̇ + ½ qᵀKq`, with the
kinetic metric `M` the reduced QEG Hessian (positive definite, Def. `qeguvclocksector`) and `K` the Hessian of
`W_str + U_curv` (positive on the physical tensor block).  Canonical normalization is the simultaneous congruence
`CᵀMC = 1`, `CᵀKC = diag(ω²)` (`congruence_diag`), and in the normal coordinates `q = CQ` the quadratic
Hamiltonian is the oscillator block `½Σ_A (Q̇_A² + ω_A²Q_A²)` with `ω_A > 0` (`oscillator_block`).  The higher
Taylor coefficients are the carrier self-interactions, the remainders the Taylor remainders of the curvature and
of the finite-cell discretization (CITED: Taylor), and the block is the one quantized in Paper II, Section 7,
with the Einstein coefficient `ζ_QEG` of Paper II Thm 6.3 (Paper II rows F).
-/

@[expose] public section

namespace QEG.PaperVN.IRMatching

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem quad_congr (C A : Matrix n n ℝ) (x : n → ℝ) :
    (C *ᵥ x) ⬝ᵥ (A *ᵥ (C *ᵥ x)) = x ⬝ᵥ ((Cᵀ * A * C) *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Cᵀ,
    Matrix.vecMul_transpose]

/-- **Simultaneous congruence diagonalization**: for `M` positive definite and `K` symmetric there is `C` with
`CᵀMC = 1`, `CᵀKC = diag w`, and `w > 0` when `K` is positive definite. -/
theorem congruence_diag (M K : Matrix n n ℝ) (hM : M.PosDef) (hK : K.IsHermitian) :
    ∃ (C : Matrix n n ℝ) (w : n → ℝ), Cᵀ * M * C = 1 ∧ Cᵀ * K * C = diagonal w ∧
      Function.Injective C.mulVec ∧ (K.PosDef → ∀ i, 0 < w i) := by
  set U : Matrix n n ℝ := (hM.1.eigenvectorUnitary : Matrix n n ℝ)
  set ev := hM.1.eigenvalues
  have hU : Uᵀ * U = 1 := by
    have := (Unitary.star_mul_self_of_mem hM.1.eigenvectorUnitary.2)
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hU' : U * Uᵀ = 1 := by
    have := (Unitary.mul_star_self_of_mem hM.1.eigenvectorUnitary.2)
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hspec : M = U * diagonal ev * Uᵀ := by
    have := hM.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [U, ev, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hev : ∀ i, 0 < ev i := hM.eigenvalues_pos
  set G : Matrix n n ℝ := diagonal fun i => 1 / Real.sqrt (ev i)
  set C1 := U * G
  have hGt : Gᵀ = G := by simp [G]
  have hC1M : C1ᵀ * M * C1 = 1 := by
    rw [hspec]
    simp only [C1, transpose_mul, hGt]
    calc G * Uᵀ * (U * diagonal ev * Uᵀ) * (U * G) = G * (Uᵀ * U) * diagonal ev * (Uᵀ * U) * G := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hU, Matrix.mul_one, Matrix.mul_one]
          simp only [G, diagonal_mul_diagonal]
          rw [← diagonal_one]; congr 1; funext i
          have h := hev i
          have hs : Real.sqrt (ev i) * Real.sqrt (ev i) = ev i := Real.mul_self_sqrt h.le
          have hs0 : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.2 h).ne'
          field_simp
          linarith
  have hC1inj : Function.Injective C1.mulVec := by
    have hdet : IsUnit C1.det := by
      rw [det_mul]
      refine IsUnit.mul ?_ ?_
      · have : U.det * Uᵀ.det = 1 := by rw [← det_mul, hU', det_one]
        exact isUnit_iff_exists_inv.2 ⟨_, this⟩
      · rw [det_diagonal]; exact (Finset.prod_ne_zero_iff.2 fun i _ => by
          have := hev i; positivity).isUnit
    exact Matrix.mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hdet)
  set B := C1ᵀ * K * C1
  have hB : B.IsHermitian := by
    simpa [B, conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul C1 hK
  set V : Matrix n n ℝ := (hB.eigenvectorUnitary : Matrix n n ℝ)
  set evB := hB.eigenvalues
  have hV : Vᵀ * V = 1 := by
    have := (Unitary.star_mul_self_of_mem hB.eigenvectorUnitary.2)
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hV' : V * Vᵀ = 1 := by
    have := (Unitary.mul_star_self_of_mem hB.eigenvectorUnitary.2)
    simpa [V, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hBspec : B = V * diagonal evB * Vᵀ := by
    have := hB.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [V, evB, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  refine ⟨C1 * V, evB, ?_, ?_, ?_, fun hKp i => ?_⟩
  · calc (C1 * V)ᵀ * M * (C1 * V) = Vᵀ * (C1ᵀ * M * C1) * V := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hC1M, Matrix.mul_one, hV]
  · calc (C1 * V)ᵀ * K * (C1 * V) = Vᵀ * B * V := by simp only [B, transpose_mul, Matrix.mul_assoc]
      _ = (Vᵀ * V) * diagonal evB * (Vᵀ * V) := by rw [hBspec]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, Matrix.one_mul, Matrix.mul_one]
  · have hVinj : Function.Injective V.mulVec := fun x y h => by
      have := congrArg (fun z => Vᵀ *ᵥ z) h
      simpa [Matrix.mulVec_mulVec, hV] using this
    intro x y h
    simp only [← Matrix.mulVec_mulVec] at h
    exact hVinj (hC1inj h)
  · have hBp : B.PosDef := by
      simpa [B, conjTranspose_eq_transpose_of_trivial] using hKp.conjTranspose_mul_mul_same hC1inj
    exact hBp.eigenvalues_pos i

/-- **The oscillator block** (Prop. S1.61, eq. `qeguvirhamiltonian`, quadratic part): with `M` positive definite
and `K` positive definite, the normal coordinates `q = CQ` turn `½ q̇ᵀMq̇ + ½ qᵀKq` into `½Σ_A (Q̇_A² + ω_A²Q_A²)`,
`ω_A = √w_A > 0`. -/
theorem oscillator_block (M K : Matrix n n ℝ) (hM : M.PosDef) (hK : K.PosDef) :
    ∃ (C : Matrix n n ℝ) (ω : n → ℝ), Function.Injective C.mulVec ∧ (∀ A, 0 < ω A) ∧
      ∀ Q Qd : n → ℝ, (1 / 2) * ((C *ᵥ Qd) ⬝ᵥ (M *ᵥ (C *ᵥ Qd))) + (1 / 2) * ((C *ᵥ Q) ⬝ᵥ (K *ᵥ (C *ᵥ Q))) =
        (1 / 2) * ∑ A, (Qd A ^ 2 + ω A ^ 2 * Q A ^ 2) := by
  obtain ⟨C, w, hM1, hKd, hinj, hw⟩ := congruence_diag M K hM hK.1
  refine ⟨C, fun A => Real.sqrt (w A), hinj, fun A => Real.sqrt_pos.2 (hw hK A), fun Q Qd => ?_⟩
  rw [quad_congr, quad_congr, hM1, hKd, Matrix.one_mulVec]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Real.sq_sqrt (hw hK A).le]; ring

end QEG.PaperVN.IRMatching
