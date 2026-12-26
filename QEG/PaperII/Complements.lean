module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Paper II, Supplement: Corollary S2.10, Proposition S4.1, Proposition S5.1

* `source_vertex_unit`: Corollary S2.10. The Hilbert source variation
  `δS_src = −(1/2c) ⟨T, δG⟩` read in the chart `δG = κ δh` gives the linear coupling
  `−(κ/2c) ⟨h, T⟩`; if the same coupling is written `−(κ z_J/2c) ⟨h, T⟩` for every `h` and the
  source pairs nontrivially, then `z_J = 1`. The text's reason, that an extra coefficient would
  redefine the Hilbert tensor or the declared chart, is the supposition `hsame`; `z_G` is not fixed.
* `green_residue`: Proposition S4.1. For `L = ½ M g₀(q̇, q̇) − ½ M ω_k² g₀(q, q)`, with
  `z = ω² − ω_k²`, the Hessian is `M z g₀` and the Green response `(1/z) M⁻¹ g₀^♯`; its residue at
  `z = 0` is `M⁻¹ = ω_k / g_J` for `g_J = M ω_k`, the action metric of Result «retplane» (row 301:
  Paper I `action_metric_invariant`, `jacobi_metric`); since `g_J` is invariant, the residue
  transforms with `ω_k` along the null cone.
* `symplectic_current_change`: Proposition S5.1. Under `θ ↦ θ + δB + dY`, with commuting field-space
  variations (Schwarz's theorem in field space, `CITED.md`), the symplectic current changes by
  `d(δ₁Y(δ₂) − δ₂Y(δ₁))`, an exact form.
-/

namespace QEG.PaperII.Complements

/-- **Corollary S2.10 (reference-source normal form).** -/
theorem source_vertex_unit {Hs : Type*} [AddCommGroup Hs] [Module ℝ Hs]
    (pair : Hs →ₗ[ℝ] Hs →ₗ[ℝ] ℝ) (T : Hs) (κ c zJ : ℝ) (hκ : κ ≠ 0) (hc : c ≠ 0)
    (hT : ∃ h, pair h T ≠ 0)
    (hsame : ∀ h, -(1 / (2 * c)) * pair (κ • h) T = -(κ * zJ / (2 * c)) * pair h T) :
    (∀ h, -(1 / (2 * c)) * pair (κ • h) T = -(κ / (2 * c)) * pair h T) ∧ zJ = 1 := by
  have hlin : ∀ h, -(1 / (2 * c)) * pair (κ • h) T = -(κ / (2 * c)) * pair h T := by
    intro h; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; field_simp
  refine ⟨hlin, ?_⟩
  obtain ⟨h, hh⟩ := hT
  have := (hlin h).symm.trans (hsame h)
  have h2 : κ / (2 * c) * pair h T * (zJ - 1) = 0 := by
    have e : -(κ / (2 * c)) * pair h T = -(κ * zJ / (2 * c)) * pair h T := this
    have : κ / (2 * c) * pair h T * (zJ - 1) =
        -(κ / (2 * c)) * pair h T - -(κ * zJ / (2 * c)) * pair h T := by ring
    rw [this, e, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (div_ne_zero hκ (mul_ne_zero two_ne_zero hc))
    · exact absurd h4 hh
  · linarith

/-- **Proposition S4.1 (Green-residue covariance).** In the mode basis where `g₀` is the identity,
the Hessian of `L` at frequency `ω` is `M (ω² − ω_k²)`, the Green response is its inverse
`1/(M z)`, whose residue at `z = 0` (the coefficient of `1/z`) is `1/M`, and `1/M = ω_k/g_J` with
`g_J = M ω_k`. -/
theorem green_residue (M ωk ω : ℝ) (hM : M ≠ 0) (hω : ωk ≠ 0) (hz : ω ^ 2 - ωk ^ 2 ≠ 0) :
    let z := ω ^ 2 - ωk ^ 2
    M * ω ^ 2 - M * ωk ^ 2 = M * z ∧ (M * z)⁻¹ = (1 / z) * M⁻¹ ∧ M⁻¹ = ωk / (M * ωk) := by
  intro z
  refine ⟨by simp only [z]; ring, by rw [mul_inv]; ring, ?_⟩
  field_simp

/-- **Proposition S5.1 (representative independence of the symplectic current).** `θ` and `θ'`
are presymplectic potentials, `δ` the field-space variation of a functional along a tangent vector,
`d` the exterior derivative (linear). If `θ' (v) = θ (v) + δ_v B + d (Y v)` and second variations
commute, `δ_u δ_v B = δ_v δ_u B`, then `ω'(u, v) − ω(u, v) = d(δ_u (Y v) − δ_v (Y u))`. -/
theorem symplectic_current_change {Vf F : Type*} [AddCommGroup F] [Module ℝ F]
    (d : F →ₗ[ℝ] F) (θ θ' Y : Vf → F) (δ : Vf → F → F) (δB : Vf → F)
    (δlin : ∀ u, ∀ x y, δ u (x + y) = δ u x + δ u y) (δd : ∀ u x, δ u (d x) = d (δ u x))
    (hθ : ∀ v, θ' v = θ v + δB v + d (Y v)) (hcomm : ∀ u v, δ u (δB v) = δ v (δB u))
    (u v : Vf) :
    (δ u (θ' v) - δ v (θ' u)) - (δ u (θ v) - δ v (θ u)) = d (δ u (Y v) - δ v (Y u)) := by
  rw [hθ v, hθ u, δlin, δlin, δlin, δlin, δd, δd, hcomm u v, map_sub]
  abel

end QEG.PaperII.Complements

namespace QEG.PaperII.Complements

open Matrix

/-- the Fierz–Pauli mass term `h_{μν}h^{μν} − h²` with the carrier metric `η` -/
noncomputable def massTerm (η H : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  trace (η * H * η * H) - trace (η * H) ^ 2

/-- **A tensor mass breaks the relabelling redundancy** (Proposition S2.7): the mass term does not
vanish on the pure relabelling `δh = k ⊗ ξ + ξ ⊗ k` with `k = e₀`, `ξ = e₁`, whereas every
relabelling-invariant quadratic form vanishes on it (it is zero at `h = 0`). -/
theorem tensor_mass_breaks_relabelling :
    massTerm (diagonal ![1, -1, -1, -1])
      (vecMulVec (Pi.single 0 1) (Pi.single 1 1) + vecMulVec (Pi.single 1 1) (Pi.single 0 1)) = -2 := by
  simp [massTerm, trace, Matrix.mul_apply, Fin.sum_univ_four, vecMulVec_apply, Pi.single_apply,
    diagonal_apply]
  norm_num

end QEG.PaperII.Complements
