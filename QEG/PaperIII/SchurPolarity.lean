module

public import Mathlib

/-!
# Paper III, Lemma 8.13: polarity of the static Schur responses

* `push_through`: `Dᵀ(I + αDDᵀ)⁻¹D = DᵀD(I + αDᵀD)⁻¹` for `α ≥ 0` (the direct incidence response, whose source
  enters through the incidence map `D` itself).
* `root_coupling`: for a symmetric `S` with `SᵀS = A` commuting with `A` (the positive square root, `V_dir = A^{1/2}`),
  `Sᵀ(I + αA)⁻¹S = A(I + αA)⁻¹`, the same value.
* `modulus_schur`: eliminating the fast block of `[[K_R, √α Vᵀ], [√α V, I + αA]]` gives `K_R − αVᵀ(I + αA)⁻¹V`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem one_add_pd {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (M : Matrix n n ℝ)
    (hM : M.PosSemidef) : IsUnit (1 + α • M).det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (PosDef.one.add_posSemidef (hM.smul hα)).isUnit

theorem push_through {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α)
    (D : Matrix m n ℝ) :
    Dᵀ * (1 + α • (D * Dᵀ))⁻¹ * D = Dᵀ * D * (1 + α • (Dᵀ * D))⁻¹ := by
  have h1 := one_add_pd hα (D * Dᵀ) (by simpa using posSemidef_self_mul_conjTranspose D)
  have h2 := one_add_pd hα (Dᵀ * D) (by simpa using posSemidef_conjTranspose_mul_self D)
  have hc : (1 + α • (D * Dᵀ)) * D = D * (1 + α • (Dᵀ * D)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hc' : (1 + α • (D * Dᵀ))⁻¹ * D = D * (1 + α • (Dᵀ * D))⁻¹ := by
    calc (1 + α • (D * Dᵀ))⁻¹ * D
        = (1 + α • (D * Dᵀ))⁻¹ * (D * (1 + α • (Dᵀ * D))) * (1 + α • (Dᵀ * D))⁻¹ := by
          rw [Matrix.mul_assoc _ (D * _), Matrix.mul_assoc D, Matrix.mul_nonsing_inv _ h2, Matrix.mul_one]
      _ = (1 + α • (D * Dᵀ))⁻¹ * ((1 + α • (D * Dᵀ)) * D) * (1 + α • (Dᵀ * D))⁻¹ := by rw [hc]
      _ = D * (1 + α • (Dᵀ * D))⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, hc', ← Matrix.mul_assoc]

theorem root_coupling {n : Type*} [Fintype n] [DecidableEq n] {α : ℝ} (hα : 0 ≤ α) (A S : Matrix n n ℝ)
    (hA : A.PosSemidef) (hS : Sᵀ = S) (hSS : Sᵀ * S = A) (hcomm : S * A = A * S) :
    Sᵀ * (1 + α • A)⁻¹ * S = A * (1 + α • A)⁻¹ := by
  have hu := one_add_pd hα A hA
  have hc1 : S * (1 + α • A) = (1 + α • A) * S := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm]
  have hc2 : (1 + α • A)⁻¹ * S = S * (1 + α • A)⁻¹ := by
    calc (1 + α • A)⁻¹ * S = (1 + α • A)⁻¹ * (S * (1 + α • A)) * (1 + α • A)⁻¹ := by
          rw [Matrix.mul_assoc _ (S * _), Matrix.mul_assoc S, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = (1 + α • A)⁻¹ * ((1 + α • A) * S) * (1 + α • A)⁻¹ := by rw [hc1]
      _ = S * (1 + α • A)⁻¹ := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  rw [Matrix.mul_assoc, hc2, ← Matrix.mul_assoc, hSS]

theorem modulus_schur {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (α : ℝ) (hα : 0 ≤ α)
    (KR : Matrix m m ℝ) (V : Matrix n m ℝ) (A : Matrix n n ℝ) :
    KR - (Real.sqrt α • Vᵀ) * (1 + α • A)⁻¹ * (Real.sqrt α • V) = KR - α • (Vᵀ * (1 + α • A)⁻¹ * V) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Real.mul_self_sqrt hα]

/-- **Schur restriction of downstream cochains** (Supp. Lemma S9.6, Theorem 8.19): pulling the reduced phase Hessian
`K_aa − K_aq K_qq⁻¹ K_qa` back by a cochain determination `J` keeps every raw cochain–complement coupling `K_qa J` in the
single Schur term; the eliminated variable `q` is not in the domain of the pullback. -/
theorem schur_pullback {a q x : Type*} [Fintype a] [Fintype q] [Fintype x] [DecidableEq q]
    (Kaa : Matrix a a ℝ) (Kqa : Matrix q a ℝ) (Kqq : Matrix q q ℝ) (J : Matrix a x ℝ) :
    Jᵀ * (Kaa - Kqaᵀ * Kqq⁻¹ * Kqa) * J = Jᵀ * Kaa * J - (Kqa * J)ᵀ * Kqq⁻¹ * (Kqa * J) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, Matrix.mul_assoc]

end QEG.PaperIII
