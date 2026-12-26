module

public import QEG.Unification.Chain.Constants
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# Paper II, Supplement, Corollary S1.4 and Proposition S1.9

* `si_embedding`: Corollary S1.4. In the dimensionful chart `f = (e/ħ) F` the intrinsic kinetic term
  `−(Z/4) f²` is `−(c_V/4) F²` with `c_V = Z e²/ħ²`; with `α = ħ/(4πZ)` (row 1160) this is
  `α = e²/(4πħ c_V)`, and with the standard SI normalization `c_V = ε₀ c` it is
  `α = e²/(4πε₀ħc)`, `e = √(4πε₀ħcα)`.
* `plaquette_gauge_invariant`, `plaquette_positive`, `plaquette_germ`: Proposition S1.9. On a
  plaquette with link angles, the holonomy is invariant under the local phase freedom, the compact
  plaquette response `1 − cos θ` is nonnegative, and at small holonomy it is `θ²/2` up to `O(θ⁴)`:
  the quadratic germ of the continuum action.
-/

namespace QEG.PaperII.PhaseRealization

/-- **Corollary S1.4 (metrological embedding).** -/
theorem si_embedding (Z ħ e ε₀ c : ℝ) (hZ : Z ≠ 0) (hħ : ħ ≠ 0) (he : e ≠ 0) (hε : 0 < ε₀) (hc : 0 < c)
    (F2 : ℝ) (hcV : Z * e ^ 2 / ħ ^ 2 = ε₀ * c) :
    -(Z / 4) * ((e / ħ) ^ 2 * F2) = -((Z * e ^ 2 / ħ ^ 2) / 4) * F2 ∧
    ħ / (4 * Real.pi * Z) = e ^ 2 / (4 * Real.pi * ħ * (Z * e ^ 2 / ħ ^ 2)) ∧
    ħ / (4 * Real.pi * Z) = e ^ 2 / (4 * Real.pi * ε₀ * ħ * c) ∧
    e ^ 2 = (Real.sqrt (4 * Real.pi * ε₀ * ħ * c * (ħ / (4 * Real.pi * Z)))) ^ 2 := by
  have hp := Real.pi_pos
  refine ⟨by ring, by field_simp, ?_, ?_⟩
  · rw [show 4 * Real.pi * ε₀ * ħ * c = 4 * Real.pi * ħ * (ε₀ * c) by ring, ← hcV]; field_simp
  · have hpos : 0 ≤ 4 * Real.pi * ε₀ * ħ * c * (ħ / (4 * Real.pi * Z)) := by
      have : 4 * Real.pi * ε₀ * ħ * c * (ħ / (4 * Real.pi * Z)) = e ^ 2 * (ε₀ * c) * ħ ^ 2 / (Z * e ^ 2) := by
        field_simp
      rw [this, ← hcV]
      field_simp
      positivity
    rw [Real.sq_sqrt hpos]
    have h2 := hcV
    field_simp at h2
    field_simp
    linarith

/-- the holonomy of a plaquette with vertices `0 → 1 → 2 → 3 → 0` and link angles `a i j` -/
def holonomy (a : Fin 4 → Fin 4 → ℝ) : ℝ := a 0 1 + a 1 2 + a 2 3 + a 3 0

/-- **The plaquette holonomy is gauge covariant (invariant)**: under the local phase freedom
`a_{ij} ↦ a_{ij} + λ_j − λ_i` it is unchanged. -/
theorem plaquette_gauge_invariant (a : Fin 4 → Fin 4 → ℝ) (lam : Fin 4 → ℝ) :
    holonomy (fun i j => a i j + lam j - lam i) = holonomy a := by
  simp only [holonomy]; ring

/-- **Positive compact plaquette response.** -/
theorem plaquette_positive (θ : ℝ) : 0 ≤ 1 - Real.cos θ := by
  linarith [Real.cos_le_one θ]

/-- **Small-holonomy germ**: `1 − cos θ = θ²/2 + O(θ⁴)` for `|θ| ≤ 1`. -/
theorem plaquette_germ (θ : ℝ) (hθ : |θ| ≤ 1) : |(1 - Real.cos θ) - θ ^ 2 / 2| ≤ |θ| ^ 4 * (5 / 96) := by
  have h := Real.cos_bound hθ
  rw [show (1 - Real.cos θ) - θ ^ 2 / 2 = -(Real.cos θ - (1 - θ ^ 2 / 2)) by ring, abs_neg]
  exact h

end QEG.PaperII.PhaseRealization
