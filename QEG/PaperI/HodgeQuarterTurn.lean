module

public import QEG.PaperI.HodgeReturn
public import QEG.PaperI.OrbitAction

/-!
# Supplement, Proposition «Hodge realization of the reflexive source return», the map `h ↦ h(*·,·)`

For `n = 2` and `J = *` on the transverse one-forms, `𝒥h := h(J·,·)` (the matrix `Jᵀh`) preserves
the traceless symmetric tensors `W = Sym²₀`, satisfies `𝒥² = −1`, commutes with the rotations,
anticommutes with the reflection, and in the polarization coordinates `(h₁₁, h₁₂)` of `W` it is
`−I₊`: the polarization quarter-turn up to the history-reversal sign.
-/

@[expose] public section

namespace QEG.PaperI.Hodge

open Matrix

/-- `𝒥h = h(J·,·)`, i.e. `(𝒥h)_{ij} = Σ_k J_{ki} h_{kj}`. -/
def hodgeT (h : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := hodgeᵀ * h

/-- The traceless symmetric `2 × 2` matrices. -/
def W0 (h : Matrix (Fin 2) (Fin 2) ℝ) : Prop := hᵀ = h ∧ h.trace = 0

theorem W0_iff (h : Matrix (Fin 2) (Fin 2) ℝ) : W0 h ↔ h 1 0 = h 0 1 ∧ h 1 1 = -h 0 0 := by
  constructor
  · rintro ⟨hs, ht⟩
    refine ⟨by simpa using congrFun (congrFun hs 0) 1, ?_⟩
    simp [Matrix.trace, Fin.sum_univ_two] at ht; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by simp [Matrix.trace, Fin.sum_univ_two, h2]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1]

theorem hodgeT_apply (h : Matrix (Fin 2) (Fin 2) ℝ) :
    hodgeT h = !![h 1 0, h 1 1; -h 0 0, -h 0 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hodgeT, hodge, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`𝒥` preserves `Sym²₀`.** -/
theorem hodgeT_W0 {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : W0 h) : W0 (hodgeT h) := by
  rw [W0_iff] at hh ⊢
  rw [hodgeT_apply]
  simp [hh.1, hh.2]

/-- **`𝒥² = −1` on `Sym²₀`.** -/
theorem hodgeT_sq {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : W0 h) : hodgeT (hodgeT h) = -h := by
  rw [W0_iff] at hh
  rw [hodgeT_apply, hodgeT_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hh.1, hh.2]

/-- **`𝒥` commutes with the rotations** acting on `W` by `h ↦ R h Rᵀ`. -/
theorem hodgeT_rot (φ : ℝ) (h : Matrix (Fin 2) (Fin 2) ℝ) :
    hodgeT (rot φ * h * (rot φ)ᵀ) = rot φ * hodgeT h * (rot φ)ᵀ := by
  have hRt : (rot φ)ᵀ * rot φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [Real.sin_sq_add_cos_sq φ]
  have hc : hodgeᵀ * rot φ = rot φ * hodgeᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hodge, rot, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [hodgeT, ← Matrix.mul_assoc, hc]

/-- **`𝒥` anticommutes with the reflection.** -/
theorem hodgeT_refl (h : Matrix (Fin 2) (Fin 2) ℝ) :
    hodgeT (refl * h * reflᵀ) = -(refl * hodgeT h * reflᵀ) := by
  have hc : hodgeᵀ * refl = -(refl * hodgeᵀ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hodge, refl, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> rfl
  simp only [hodgeT, ← Matrix.mul_assoc, hc, Matrix.neg_mul]

/-- Polarization coordinates of `W`: `(h₁₁, h₁₂)`. -/
def polC (h : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ := ![h 0 0, h 0 1]

/-- **`𝒥 = −I₊`** in the polarization coordinates: the Hodge quarter-turn is the polarization
quarter-turn of Theorem «Reflexive history dimension» up to the history-reversal sign. -/
theorem hodgeT_Iplus {h : Matrix (Fin 2) (Fin 2) ℝ} (hh : W0 h) :
    polC (hodgeT h) = -Orbit.Iplus (polC h) := by
  rw [W0_iff] at hh
  rw [hodgeT_apply]
  ext i; fin_cases i <;> simp [polC, Orbit.Iplus, hh.1, hh.2]

end QEG.PaperI.Hodge
