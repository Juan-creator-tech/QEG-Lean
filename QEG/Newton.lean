module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Corollaries 7.5 and 7.6: inertia and free fall

The conservation law of a localized source, integrated against `1` and `x^i`
over its compact support, gives two moment equations: the first moment of the
monopole density changes at the rate of the momentum, `d/dt ∫ x^i J^{uu} = ∫ J^{iu}`,
and the momentum changes at the rate of the external force,
`d/dt ∫ J^{ui} = F^i`. With the monopole `Q₀ = ∫ J^{uu}` constant and the centre
`X^i = Q₀⁻¹ ∫ x^i J^{uu}`, these give Newton's law `Q₀ Ẍ = F`. In the static field
of another source the force is `F = (1/2) Q₀ ∇φ`, so `Ẍ = (1/2) ∇φ` independently
of `Q₀`: inertial and passive response coincide.
-/

namespace QEG.Newton

/-- **Corollary 7.5 (inertia of a localized source).** If the first moment
`m(t) = ∫ x^i J^{uu}` and the momentum `p(t) = ∫ J^{ui}` satisfy the integrated
conservation laws `m' = p` and `p' = F`, then the centre `X = m / Q₀` obeys
`Q₀ X'' = F`. -/
theorem inertia (Q₀ : ℝ) (hQ : Q₀ ≠ 0) (m p F : ℝ → ℝ)
    (hm : ∀ t, HasDerivAt m (p t) t) (hp : ∀ t, HasDerivAt p (F t) t) (t : ℝ) :
    HasDerivAt (fun s => deriv (fun r => m r / Q₀) s) (F t / Q₀) t ∧
      Q₀ * (F t / Q₀) = F t := by
  have hX' : ∀ s, deriv (fun r => m r / Q₀) s = p s / Q₀ := by
    intro s
    exact ((hm s).div_const Q₀).deriv
  refine ⟨?_, by field_simp⟩
  have : (fun s => deriv (fun r => m r / Q₀) s) = fun s => p s / Q₀ := funext hX'
  rw [this]
  exact (hp t).div_const Q₀

/-- **Corollary 7.6 (free fall).** With the leading static force density
`f = (1/2) J^{uu} ∇φ`, the force on the source is `F = (1/2) Q₀ ∇φ`, and the
acceleration `F / Q₀ = (1/2) ∇φ` does not depend on `Q₀`. -/
theorem free_fall (Q₀ gradφ : ℝ) (hQ : Q₀ ≠ 0) :
    ((1 / 2) * Q₀ * gradφ) / Q₀ = (1 / 2) * gradφ := by
  field_simp

/-- **Equality of inertial and passive response.** Two sources with monopoles
`Q₁, Q₂ ≠ 0` in the same field have the same acceleration. -/
theorem equivalence (Q₁ Q₂ gradφ : ℝ) (h₁ : Q₁ ≠ 0) (h₂ : Q₂ ≠ 0) :
    ((1 / 2) * Q₁ * gradφ) / Q₁ = ((1 / 2) * Q₂ * gradφ) / Q₂ := by
  rw [free_fall Q₁ gradφ h₁, free_fall Q₂ gradφ h₂]

end QEG.Newton
