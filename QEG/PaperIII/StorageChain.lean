module

public import QEG.Unification.Chain.PhaseSeed
public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Theorem 10.11 (i): the fixed-flux storage port has stiffness `ε⁻¹`

From the shell-assembly work of the homogeneous storage cell (`storage_number`, from the postulate),
`U_form = 12π/5 · κ (Q/(4πκ))²/R = σ_C N_Δ Q²/(κR)` with `σ_C = 3/5`, `N_Δ = 1/(4π)`. Divided by the
shape factor `σ_C N_Δ Q²/R` already contained in `N_C` and in the normalized maps `b_C, ℓ_C`, the stiffness
of the port is `κ⁻¹`; with `κ = ε` (Prop. 8.1) it is `ε⁻¹`, so the compliance is `ε`.
-/

@[expose] public section

namespace QEG.PaperIII

open QEG.PaperI QEG.Unification.Chain Real

theorem fixed_flux_stiffness {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StorageCell 𝒲) {R κ : ℝ}
    (hR : 0 < R) (hκ : 0 < κ) (hD : S.D = Metric.ball 0 R) (hQ : S.enclosed R ≠ 0) :
    S.work κ R / (3 / 5 * (1 / (4 * π)) * S.enclosed R ^ 2 / R) = κ⁻¹ := by
  rw [storage_number h𝒲 S hR hκ hD]
  have hπ := Real.pi_pos
  field_simp
  ring

open Matrix in
/-- Lemma 10.12: with `ℓ·b = 1`, `ℓ·ℓ = N_C` and the retained inverse `K_C⁻¹ = ε P_C`, `P_C = b ℓ`,
the normalized compliance is `ℓK_C⁻¹b = ε` and the unwhitened Gram is `ℓK_C⁻¹ℓ* = N_C ε`. -/
theorem storage_compliance_gram {n : Type*} [Fintype n] (ℓ b : n → ℝ) (NC ε : ℝ)
    (hℓb : ℓ ⬝ᵥ b = 1) (hℓℓ : ℓ ⬝ᵥ ℓ = NC) :
    ℓ ⬝ᵥ ((ε • vecMulVec b ℓ) *ᵥ b) = ε ∧ ℓ ⬝ᵥ ((ε • vecMulVec b ℓ) *ᵥ ℓ) = NC * ε := by
  have h1 : ∀ v : n → ℝ, (ε • vecMulVec b ℓ) *ᵥ v = (ε * (ℓ ⬝ᵥ v)) • b := fun v => by
    ext i; simp [mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum]; ring_nf
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h1, dotProduct_smul, dotProduct_smul, hℓb, hℓℓ, smul_eq_mul, smul_eq_mul]
  constructor <;> ring

/-- Lemma 10.13, source injection (envelope theorem): for `S(q, J) = S^car(x, q) − J x` at fixed `x`, a
stationary complement `q*(J)` (`D_q S^car = 0` at `q*(J)`) differentiable in `J` gives
`d/dJ S(q*(J), J) = −x`: elimination renormalizes the response but not the source injection. -/
theorem envelope_injection {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (Scar : Q → ℝ)
    (qs : ℝ → Q) (x J : ℝ) (qs' : Q) (hq : HasDerivAt qs qs' J)
    (hS : HasFDerivAt Scar (0 : Q →L[ℝ] ℝ) (qs J)) :
    HasDerivAt (fun J : ℝ => Scar (qs J) - J * x) (-x) J := by
  have h2 := (hS.comp_hasDerivAt J hq).sub ((hasDerivAt_id J).mul_const x)
  have hz : ((0 : Q →L[ℝ] ℝ) qs' - 1 * x) = -x := by simp
  rw [hz] at h2
  exact h2

/-- Lemma 10.13: on the one-dimensional retained line the zero-frequency Schur complement of the
completed channel is the product of the effort ratio `Y/Y⁽⁰⁾` and the propagation `χ̂_N(0) = 1/c`. -/
theorem boundary_determination (Y Y0 c : ℝ) (T : ℝ →ₗ[ℝ] ℝ) (hT : T 1 = 1 / c) :
    T (Y / Y0) = Y / Y0 * (1 / c) := by
  have := T.map_smul (Y / Y0) 1
  rw [smul_eq_mul, mul_one, smul_eq_mul, hT] at this
  exact this

/-- Thm 10.15: the primitive coupling `α_prim = 1/(16πK_Z)` is the seed of the postulate,
`z = 1/(16π√(12π/5))` (`PhaseCarrier.z_eq`). -/
theorem alpha_prim_seed {𝒲 : World} (P : PhaseCarrier 𝒲) (h𝒲 : 𝒲.SingleSubstrate) :
    P.z = 1 / (16 * π * Real.sqrt (12 * π / 5)) := by
  rw [P.z_eq h𝒲]
  have hs : Real.sqrt (5 / (12 * π)) = (Real.sqrt (12 * π / 5))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hs]; field_simp

end QEG.PaperIII
