module

public import Mathlib

/-!
# Light characters of the retained dark charge (Paper V, Lemma 12.8; Prop 12.9)

* `light_equal`: a charge distribution on the characters `𝔽₂³` invariant under the cube rotation about the body
  diagonal (the cyclic permutation of the three axes) takes one common value on the three light characters
  `100, 010, 001` (Lemma 12.8, second half).
* `biharmonic_no_residue`: the radial fundamental solution of `(−Δ)²` in three dimensions, `−r/(8π)`, has Laplacian
  `−1/(4πr)` and flux function `−r² ∂_r(−r/8π) = r²/(8π)`, which is not constant: a squared residue has no unit-flux
  residue (Prop 12.9, exclusion of `N_Δ²`).
-/

@[expose] public section

namespace QEG.PaperVN.DarkCharge

/-- The cube rotation by `2π/3` about the body diagonal permutes the axes cyclically. -/
def rot (σ : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![σ 2, σ 0, σ 1]

/-- **Equal light charges** (Lemma 12.8): invariance under the cube rotation forces `r₁₀₀ = r₀₁₀ = r₀₀₁`. -/
theorem light_equal (r : (Fin 3 → ZMod 2) → ℝ) (hr : ∀ σ, r (rot σ) = r σ) :
    r ![1, 0, 0] = r ![0, 1, 0] ∧ r ![0, 1, 0] = r ![0, 0, 1] := by
  have h1 : rot ![1, 0, 0] = ![0, 1, 0] := by decide
  have h2 : rot ![0, 1, 0] = ![0, 0, 1] := by decide
  exact ⟨by rw [← hr ![1, 0, 0], h1], by rw [← hr ![0, 1, 0], h2]⟩

/-- **The biharmonic Green function has no unit-flux residue** (Prop 12.9): for `f(r) = −r/(8π)`, the radial
Laplacian `f'' + 2f'/r = −1/(4πr)` is the Green function of `−Δ`, while the flux `−r² f'(r) = r²/(8π)` depends on `r`. -/
theorem biharmonic_no_residue :
    (∀ r : ℝ, r ≠ 0 → (0 : ℝ) + 2 / r * (-(1 / (8 * Real.pi))) = -(1 / (4 * Real.pi * r))) ∧
    (fun r : ℝ => -(r ^ 2) * (-(1 / (8 * Real.pi)))) 1 ≠ (fun r : ℝ => -(r ^ 2) * (-(1 / (8 * Real.pi)))) 2 := by
  have hπ := Real.pi_pos
  refine ⟨fun r hr => by field_simp; ring, ?_⟩
  simp only
  intro h; field_simp at h; linarith

/-- The radial derivatives used above: `f'(r) = −1/(8π)` and `f''(r) = 0` for `f(r) = −r/(8π)`. -/
theorem biharmonic_derivs (r : ℝ) :
    deriv (fun r : ℝ => -r / (8 * Real.pi)) r = -(1 / (8 * Real.pi)) ∧
      deriv (deriv (fun r : ℝ => -r / (8 * Real.pi))) r = 0 := by
  have h : deriv (fun r : ℝ => -r / (8 * Real.pi)) = fun _ => -(1 / (8 * Real.pi)) := by
    funext x
    have := ((hasDerivAt_id x).neg.div_const (8 * Real.pi)).deriv
    rw [show (fun r : ℝ => -r / (8 * Real.pi)) = (fun x => (-id) x / (8 * Real.pi)) from rfl, this]; ring
  refine ⟨by rw [h], by rw [h]; simp⟩

end QEG.PaperVN.DarkCharge
