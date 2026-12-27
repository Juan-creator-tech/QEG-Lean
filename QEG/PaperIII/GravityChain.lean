module

public import Mathlib

/-!
# Paper III, Theorem 10.4: the conserved-source Fierz–Pauli exchange (kernel algebra)

* `fp_projector_square`: with `E = η ⊗ η` and `⟨η, η⟩ = 4` (`(η⊗η)² = 4 η⊗η`), `P = 1 − ½E` satisfies
  `P² = 1`; hence `K = −p² P` has inverse `−p⁻² P` (`fp_kernel_inverse`);
* `stationary_source_action`: for a symmetric invertible `K`, the stationary point of
  `½⟨h,Kh⟩ + g⟨h,T⟩` is `h = −g K⁻¹T` with value `−(g²/2)⟨T, K⁻¹T⟩`;
* `exchange_coefficient`: `c · ½ (κ_g/(2c))² = κ_g²/(8c) = 4πG/c⁴` for `κ_g² = 32πG/c³`.
-/

@[expose] public section

namespace QEG.PaperIII

open Matrix

theorem fp_projector_square {n : Type*} [Fintype n] [DecidableEq n] (e : n → ℝ) (he : e ⬝ᵥ e = 4) :
    (1 - (1 / 2 : ℝ) • vecMulVec e e) * (1 - (1 / 2 : ℝ) • vecMulVec e e) = 1 := by
  have hE : vecMulVec e e * vecMulVec e e = (4 : ℝ) • vecMulVec e e := by
    rw [vecMulVec_mul_vecMulVec, he, vecMulVec_smul]
  simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hE]
  module

theorem fp_kernel_inverse {n : Type*} [Fintype n] [DecidableEq n] (e : n → ℝ) (he : e ⬝ᵥ e = 4)
    (p2 : ℝ) (hp : p2 ≠ 0) :
    ((-p2) • (1 - (1 / 2 : ℝ) • vecMulVec e e))⁻¹ = (-p2⁻¹) • (1 - (1 / 2 : ℝ) • vecMulVec e e) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, fp_projector_square e he, neg_mul_neg, mul_inv_cancel₀ hp, one_smul]

theorem stationary_source_action {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℝ)
    (hK : Kᵀ = K) (hdet : IsUnit K.det) (g : ℝ) (T : n → ℝ) :
    let h := (-g) • (K⁻¹ *ᵥ T)
    K *ᵥ h + g • T = 0 ∧
      (1 / 2 : ℝ) * (h ⬝ᵥ (K *ᵥ h)) + g * (h ⬝ᵥ T) = -(g ^ 2 / 2) * (T ⬝ᵥ (K⁻¹ *ᵥ T)) := by
  intro h
  have hKK : K * K⁻¹ = 1 := mul_nonsing_inv K hdet
  have hKv : K *ᵥ h = (-g) • T := by
    simp only [h, mulVec_smul, mulVec_mulVec, hKK, one_mulVec]
  refine ⟨by rw [hKv]; simp, ?_⟩
  rw [hKv]
  simp only [h, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hsym : (K⁻¹ *ᵥ T) ⬝ᵥ T = T ⬝ᵥ (K⁻¹ *ᵥ T) := by
    rw [dotProduct_comm]
  rw [hsym]; ring

theorem exchange_coefficient (c G κ : ℝ) (hc : c ≠ 0) (hκ : κ ^ 2 = 32 * Real.pi * G / c ^ 3) :
    c * (1 / 2) * (κ / (2 * c)) ^ 2 = 4 * Real.pi * G / c ^ 4 := by
  rw [div_pow, hκ]; field_simp; ring

end QEG.PaperIII

namespace QEG.PaperIII

open Matrix

/-- Thm 10.9, static Schur readout: the forced equations `H₀q = B u`, `y = B* q` give
`y = B* H₀⁻¹ B u`. -/
theorem static_readout {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] (H0 : Matrix n n ℝ)
    (hH : IsUnit H0.det) (B : Matrix n k ℝ) (u : k → ℝ) (q : n → ℝ) (hq : H0 *ᵥ q = B *ᵥ u) :
    Bᵀ *ᵥ q = (Bᵀ * H0⁻¹ * B) *ᵥ u := by
  have : q = H0⁻¹ *ᵥ (B *ᵥ u) := by
    rw [← hq, mulVec_mulVec, nonsing_inv_mul H0 hH, one_mulVec]
  rw [this, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

end QEG.PaperIII
