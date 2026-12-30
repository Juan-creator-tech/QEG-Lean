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
* `heavy_drained` (Lemma 12.8, first half): the charge `h` held by the characters with `|σ| = 2` decays by the
  radiative steps at a nonzero rate `Γ` (nonzero kernel, Prop 12.7 (i)), `h' = −Γh`, and the light charge receives
  it, `l' = Γh`; then `h(t) = h(0)e^{−Γt} → 0` and `l(t) → l(0) + h(0)`: after the conversions the heavier
  characters hold no charge.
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

open Filter Topology in
theorem heavy_drained (Γ : ℝ) (hΓ : 0 < Γ) (h l h' l' : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt h (h' t) t) (hdl : ∀ t, HasDerivAt l (l' t) t)
    (hh : ∀ t, h' t = -Γ * h t) (hl : ∀ t, l' t = Γ * h t) :
    (∀ t, h t = h 0 * Real.exp (-Γ * t)) ∧ (∀ t, h t + l t = h 0 + l 0) ∧
      Tendsto h atTop (𝓝 0) ∧ Tendsto l atTop (𝓝 (h 0 + l 0)) := by
  have hc : ∀ t, h t * Real.exp (Γ * t) = h 0 := by
    have hder : ∀ t, HasDerivAt (fun t => h t * Real.exp (Γ * t)) 0 t := by
      intro t
      have e := ((hasDerivAt_id t).const_mul Γ).exp
      have := (hd t).mul e
      convert this using 1
      · rfl
      · rw [hh]; simp; ring
    intro t
    have := is_const_of_deriv_eq_zero (f := fun t => h t * Real.exp (Γ * t))
      (fun x => (hder x).differentiableAt) (fun x => (hder x).deriv) t 0
    simpa using this
  have hsol : ∀ t, h t = h 0 * Real.exp (-Γ * t) := by
    intro t
    have := hc t
    rw [← this, mul_assoc, ← Real.exp_add]; simp
  have hsum : ∀ t, h t + l t = h 0 + l 0 := by
    have hder : ∀ t, HasDerivAt (fun t => h t + l t) 0 t := by
      intro t; have := (hd t).add (hdl t); convert this using 1; rw [hh, hl]; ring
    intro t
    exact is_const_of_deriv_eq_zero (f := fun t => h t + l t)
      (fun x => (hder x).differentiableAt) (fun x => (hder x).deriv) t 0
  have hlim : Tendsto h atTop (𝓝 0) := by
    have : Tendsto (fun t => h 0 * Real.exp (-Γ * t)) atTop (𝓝 (h 0 * 0)) := by
      apply Tendsto.const_mul
      exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simp only [mul_zero] at this
    exact this.congr fun t => (hsol t).symm
  refine ⟨hsol, hsum, hlim, ?_⟩
  have : Tendsto (fun t => (h 0 + l 0) - h t) atTop (𝓝 ((h 0 + l 0) - 0)) :=
    tendsto_const_nhds.sub hlim
  refine (by simpa using this : Tendsto (fun t => (h 0 + l 0) - h t) atTop _).congr fun t => ?_
  linarith [hsum t]

end QEG.PaperVN.DarkCharge
