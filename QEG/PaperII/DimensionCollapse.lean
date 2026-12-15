module

public import QEG.PaperII.ScalingGluing

@[expose] public section

/-!
# The rank-one collapse `[M] ≡ [L] ≡ [T]` is derived

The degree of the mechanical coordinate and of the mass are computed from the carrier
dilation `σ_λ ρ = ρ ∘ δ_λ⁻¹`, with no convention on the modal chart.

* `centre_dil`: the position of a localized carrier excitation, its first-moment centre
  `X = ∫ x ρ / ∫ ρ`, obeys `X[σ_λ ρ] = λ X[ρ]`: the mechanical coordinate has degree one.
* `energy_degree`: the static quadratic energy `½ ∫ Qⁱʲ ∂ᵢh ∂ⱼh d³x` of the carrier obeys
  `E[σ_λ h] = λ E[h]`: energy has degree `(D-1) - 2 = 1`.
* `mass_degree`: with the degree-zero cone slope `c`, the rest mass `m = E/c²` has degree one.
* `rank_one_collapse`: position, duration and mass all carry weight one, and the modal
  weights of `ScalingGluing.modal_weights` agree with the independent energy count.
-/

namespace QEG.PaperII.Scaling

section Centre

variable {n : ℕ}

/-- Monopole `∫ ρ`. -/
noncomputable def mass0 (ρ : (Fin n → ℝ) → ℝ) : ℝ := ∫ x, ρ x

/-- Dipole `∫ ρ x`. -/
noncomputable def moment1 (ρ : (Fin n → ℝ) → ℝ) : Fin n → ℝ := ∫ x, ρ x • x

/-- The centre of a localized excitation. -/
noncomputable def centre (ρ : (Fin n → ℝ) → ℝ) : Fin n → ℝ := (mass0 ρ)⁻¹ • moment1 ρ

theorem mass0_dil (ρ : (Fin n → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    mass0 (fun x => ρ (lam⁻¹ • x)) = lam ^ n * mass0 ρ := by
  unfold mass0
  rw [MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume ρ hlam.le,
    Module.finrank_fin_fun, smul_eq_mul]

theorem moment1_dil (ρ : (Fin n → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    moment1 (fun x => ρ (lam⁻¹ • x)) = (lam * lam ^ n) • moment1 ρ := by
  unfold moment1
  have hx : ∀ x : Fin n → ℝ, ρ (lam⁻¹ • x) • x = lam • (ρ (lam⁻¹ • x) • (lam⁻¹ • x)) := by
    intro x
    rw [smul_comm lam, smul_smul lam, mul_inv_cancel₀ hlam.ne', one_smul]
  simp_rw [hx]
  rw [MeasureTheory.integral_smul,
    MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume
      (fun y => ρ y • y) hlam.le, Module.finrank_fin_fun, smul_smul]

/-- **The position of a localized excitation has degree one.** -/
theorem centre_dil (ρ : (Fin n → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam) (hm : mass0 ρ ≠ 0) :
    centre (fun x => ρ (lam⁻¹ • x)) = lam • centre ρ := by
  unfold centre
  rw [mass0_dil ρ hlam, moment1_dil ρ hlam, smul_smul, smul_smul]
  congr 1
  have hp : lam ^ n ≠ 0 := pow_ne_zero _ hlam.ne'
  field_simp

end Centre

/-- **Energy has degree one.** The static quadratic carrier energy on the three spatial
directions scales as `λ^(3-2)`. -/
theorem energy_degree (Q : Matrix (Fin 3) (Fin 3) ℝ) {h : (Fin 3 → ℝ) → ℝ}
    (hh : Differentiable ℝ h) {lam : ℝ} (hlam : 0 < lam) :
    S2 Q (dil lam h) = lam * S2 Q h := by
  rw [action_degree Q hh hlam]
  field_simp

/-- **Mass has degree one.** With the degree-zero cone slope `c`, `m = E/c²`. -/
theorem mass_degree (Q : Matrix (Fin 3) (Fin 3) ℝ) {h : (Fin 3 → ℝ) → ℝ}
    (hh : Differentiable ℝ h) {lam : ℝ} (hlam : 0 < lam) (c : ℝ) :
    S2 Q (dil lam h) / c ^ 2 = lam * (S2 Q h / c ^ 2) := by
  rw [energy_degree Q hh hlam]
  ring

/-- **The rank-one collapse.** Position (`centre_dil`), duration (common temporal and spatial
factor, `common_lorentz_factor_pos`) and mass (`mass_degree`) all carry weight one; the
modal kinetic coefficient computed from `deg q = deg t = 1` coincides with the independent
energy count `(D-1) - 2`. -/
theorem rank_one_collapse (D dm dK dJ dE : ℤ)
    (hkin : dm + 2 * (1 - 1) + 1 = D - 2) (hpot : dK + 2 * 1 + 1 = D - 2)
    (hsrc : dJ + 1 + 1 = D - 2) (hE : dE + 1 = D - 2) :
    dm = (D - 1) - 2 ∧ dE = (D - 1) - 2 ∧ (D = 4 → dm = 1 ∧ dE = 1 ∧ dK = -1 ∧ dJ = 0) := by
  omega

end QEG.PaperII.Scaling
