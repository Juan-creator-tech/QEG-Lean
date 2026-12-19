module

public import Mathlib
public import QEG.PaperIV.ChargedFactors

/-!
# Paper IV: electron incidences, frame changes and cube couplings

Supplemental Lemma `hyp:electronincidence`, Proposition `prop:tripletconnection`, Lemma
`lem:cubecoupling`, Supplemental Corollary `cor:s15onshell`:

* `incidence_dim`, `uniform_mean`, `orbit_haar`: the electron incidence space has dimension `18`, the
  `S₁₈`-invariant mean is uniform (`1/18`), and the self-return uses the normalized Haar measure `dϑ/π`;
* `frame_change`: an orthogonal frame rotation transforms the connection by `RωR⁻¹ − ṘR⁻¹`,
  preserving antisymmetry;
* `cube_coupling`: `e_ph² = ħ/K = 4πα`;
* `onshell_angle`: with pole masses the core angle is the on-shell angle;
* `spectral_moments`: the moments and mass of the spectral measure of a memory direction.
-/

@[expose] public section

namespace QEG.PaperIV.IncidenceAndFrames
open Matrix TensorProduct

/-- **Electron incidence space** (Supp. Lemma `hyp:electronincidence`(E1)):
`ℝ³_fill ⊗ ℝ³_emb ⊗ Ran P_⊥` has dimension `3·3·2 = 18`. -/
theorem incidence_dim :
    Module.finrank ℝ ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) = 18 := by
  simp [Module.finrank_tensorProduct]

/-- **Uniform invariant mean**: a weight on the 18 incidence projectors invariant under the full
symmetric group is constant, and normalized it is `1/18` (via the transitive-action lemma
`ChargedFactors.invariant_weight_const`). -/
theorem uniform_mean (w : Fin 18 → ℝ) (hw : ∀ (σ : Equiv.Perm (Fin 18)) x, w (σ x) = w x)
    (hsum : ∑ x, w x = 1) (x : Fin 18) : w x = 1 / 18 := by
  have hc : ∀ y, w y = w x := fun y =>
    QEG.PaperIV.ChargedFactors.invariant_weight_const (G := Equiv.Perm (Fin 18))
      (fun a b => ⟨Equiv.swap a b, by simp⟩) w (fun σ z => hw σ z) y x
  have : ∑ y : Fin 18, w y = 18 * w x := by
    rw [Finset.sum_congr rfl (fun y _ => hc y)]; simp
  rw [this] at hsum; linarith

/-- (E2) The self-return insertion is averaged with the normalized Haar measure `dϑ/π` on the
director orbit `[0, π)`: its total mass is one. -/
theorem orbit_haar : 1 / Real.pi * ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  exact one_div_mul_cancel Real.pi_ne_zero

/-- **Frame change of the projected connection** (Prop. `prop:tripletconnection`): for an orthogonal
frame rotation `R` (`RRᵀ = 1`, with derivative `Ṙ` so that `ṘRᵀ + RṘᵀ = 0`), the transformed
connection `RωRᵀ + R(Ṙ)ᵀ` equals `RωR⁻¹ − ṘR⁻¹`, and it is again antisymmetric when `ω` is
(metric connection). -/
theorem frame_change {n : Type*} [Fintype n] [DecidableEq n] (R Rd ω : Matrix n n ℝ)
    (_hR : R * Rᵀ = 1) (hd : Rd * Rᵀ + R * Rdᵀ = 0) (hω : ωᵀ = -ω) :
    R * ω * Rᵀ + R * Rdᵀ = R * ω * Rᵀ - Rd * Rᵀ ∧
      (R * ω * Rᵀ - Rd * Rᵀ)ᵀ = -(R * ω * Rᵀ - Rd * Rᵀ) := by
  have h1 : R * Rdᵀ = -(Rd * Rᵀ) := eq_neg_of_add_eq_zero_right hd
  refine ⟨by rw [h1, sub_eq_add_neg], ?_⟩
  rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_mul,
    transpose_transpose, hω]
  have h2 : R * Rdᵀ = -(Rd * Rᵀ) := h1
  rw [h2]
  noncomm_ring

/-- **Cube Hamiltonian couplings** (Lemma `lem:cubecoupling`): the cube has `12` links and `6`
plaquettes, and with `K = ħ/(4πα)` the phase coupling is `e_ph² = ħ/K = 4πα`. -/
theorem cube_coupling {ħ α : ℝ} (hħ : ħ ≠ 0) (hα : α ≠ 0) : ħ / (ħ / (4 * Real.pi * α)) = 4 * Real.pi * α := by
  have := Real.pi_ne_zero
  field_simp

/-- **On-shell mixing angle** (Supp. Cor. `cor:s15onshell`): when the core masses are the pole masses,
the core angle `1 − m_W²/m_Z²` is the on-shell angle. -/
theorem onshell_angle {mWc mZc mW mZ : ℝ} (hW : mWc = mW) (hZ : mZc = mZ) :
    1 - mWc ^ 2 / mZc ^ 2 = 1 - mW ^ 2 / mZ ^ 2 := by rw [hW, hZ]

end QEG.PaperIV.IncidenceAndFrames

namespace QEG.PaperIV.IncidenceAndFrames
open Matrix

/-- **Spectral measure of a retained memory direction** (Supp. Prop. `prop:recoveredspectralmeasure`),
finite realization: for `H_Q = UΛUᴴ` with `UᴴU = 1`, the moments of the atomic measure
`ρ_M = Σ_j |(Uᴴv_M)_j|² δ_{λ_j}` are `⟨v_M, H_Q^k v_M⟩`; `k = 0` gives the mass `‖v_M‖²`. -/
theorem spectral_moments {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (lam : n → ℝ) (v : n → ℂ) (k : ℕ) :
    star v ⬝ᵥ ((U * diagonal (fun j => (lam j : ℂ)) * Uᴴ) ^ k *ᵥ v) =
      ∑ j, ((Complex.normSq ((Uᴴ *ᵥ v) j) * lam j ^ k : ℝ) : ℂ) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  set D := diagonal (fun j => (lam j : ℂ))
  have hpow : ∀ m : ℕ, (U * D * Uᴴ) ^ m = U * D ^ m * Uᴴ := by
    intro m
    induction m with
    | zero => simp [hU']
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc U * D ^ m * Uᴴ * (U * D * Uᴴ) = U * D ^ m * (Uᴴ * U) * D * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow, diagonal_pow, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  have hs : star v ᵥ* U = star (Uᴴ *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [hs]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Pi.pow_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [RCLike.star_def]
  ring

end QEG.PaperIV.IncidenceAndFrames
