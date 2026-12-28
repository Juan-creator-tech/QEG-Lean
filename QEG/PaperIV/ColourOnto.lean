module

public import Mathlib
public import QEG.PaperIV.ColourReturn
public import QEG.PaperIV.ColourDescent

/-!
# Paper IV, Theorem 11.5: the compact return is onto `SU(3)`

Given `U ∈ SU(3)` and the cited simultaneous orthogonal diagonalization of the commuting real
symmetric parts of `W = UᵀU` (`ColourDescent.sym_unitary_parts`), i.e. `UᵀU = O diag(e^{iθ}) Oᵀ`
with `O` real orthogonal, there is a real `R` with `RRᵀ = 1`, `det R = 1` and a positive definite `P` (`exp_posDef`), so a genuine polar pair, with
`Φ_c(R, P) = U`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIV.ColourOnto

open QEG.PaperIV ColourReturn ColourDescent

theorem compactReturn_surjective (U : Matrix (Fin 3) (Fin 3) ℂ) (hU : star U * U = 1)
    (hdet : U.det = 1) (O : Matrix (Fin 3) (Fin 3) ℝ) (hO : O * Oᵀ = 1) (θ₀ : Fin 3 → ℝ)
    (hW : Uᵀ * U = O.map Complex.ofReal * diagonal (fun j => Complex.exp (θ₀ j * Complex.I)) *
      (O.map Complex.ofReal)ᵀ) :
    ∃ R P : Matrix (Fin 3) (Fin 3) ℝ, R * Rᵀ = 1 ∧ R.det = 1 ∧ P.PosDef ∧ compactReturn R P = U := by
  have hO' : Oᵀ * O = 1 := mul_eq_one_comm.mp hO
  have hm : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ, (A * B).map Complex.ofReal =
      A.map Complex.ofReal * B.map Complex.ofReal := by
    intro A B; ext i j; simp [Matrix.mul_apply]
  have hOc : (O.map Complex.ofReal)ᵀ * O.map Complex.ofReal = 1 := by
    rw [← Matrix.transpose_map, ← hm, hO']; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hOr : ∀ i j, (O.map Complex.ofReal i j).im = 0 := fun i j => by simp
  -- `det W = 1`, so the phases can be normalized
  have hdetW : (Uᵀ * U).det = 1 := by rw [det_mul, det_transpose, hdet, one_mul]
  have hprod : Complex.exp ((∑ j, θ₀ j : ℝ) * Complex.I) = 1 := by
    have hd : O.det * O.det = 1 := by
      have := congrArg Matrix.det hO; rwa [det_mul, det_transpose, det_one] at this
    rw [hW, det_mul, det_mul, det_transpose, det_diagonal, ← Complex.exp_sum] at hdetW
    have hOd : (O.map Complex.ofReal).det = (O.det : ℂ) := by
      have := RingHom.map_det Complex.ofRealHom O; rw [RingHom.mapMatrix_apply] at this; exact this.symm
    rw [hOd] at hdetW
    have : (O.det : ℂ) * O.det = 1 := by exact_mod_cast hd
    push_cast
    rw [Finset.sum_mul]
    linear_combination hdetW - (Complex.exp (∑ i, ↑(θ₀ i) * Complex.I)) * this
  obtain ⟨θ, hθe, hθ⟩ := theta_shift θ₀ hprod
  have hW' : Uᵀ * U = O.map Complex.ofReal * diagonal (fun j => Complex.exp (θ j * Complex.I)) *
      (O.map Complex.ofReal)ᵀ := by
    rw [hW]; congr 3; funext j; rw [hθe]
  obtain ⟨h1, h2, h3, h4⟩ := surjective_assembly U (O.map Complex.ofReal) θ hU hOc hOr hW'
  set E := O.map Complex.ofReal * diagonal (fun j => Complex.exp (-(θ j / 2) * Complex.I)) *
    (O.map Complex.ofReal)ᵀ
  set Rc := U * E
  set R : Matrix (Fin 3) (Fin 3) ℝ := Rc.map Complex.re
  have hRc : Rc = R.map Complex.ofReal := by
    ext i j; apply Complex.ext <;> simp [R, h3 i j]
  have hRR : Rᵀ * R = 1 := by
    have : (Rᵀ * R).map Complex.ofReal = 1 := by
      rw [hm, Matrix.transpose_map, ← hRc]; exact h1
    ext i j; have := congrFun₂ this i j; simp [Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> exact_mod_cast this
  have hS : (O * diagonal (fun j => θ j / 2) * Oᵀ)ᵀ = O * diagonal (fun j => θ j / 2) * Oᵀ := by
    simp [transpose_mul, Matrix.mul_assoc]
  refine ⟨R, cfc Real.exp (O * diagonal (fun j => θ j / 2) * Oᵀ), mul_eq_one_comm.mpr hRR, ?_,
    exp_posDef _ hS, ?_⟩
  · have hdE : E.det = 1 := det_half _ hOc θ hθ
    have : (R.det : ℂ) = 1 := by
      have hd := RingHom.map_det Complex.ofRealHom R; rw [RingHom.mapMatrix_apply] at hd
      have hd' : (R.det : ℂ) = (R.map Complex.ofReal).det := hd
      rw [hd', ← hRc, det_mul, hdet, hdE, one_mul]
    exact_mod_cast this
  · rw [compactReturn_onto R O hO θ hθ, ← hRc]
    convert h4.symm using 2
    simp only [Matrix.transpose_map]
    congr 2; funext j; congr 1; push_cast; ring
