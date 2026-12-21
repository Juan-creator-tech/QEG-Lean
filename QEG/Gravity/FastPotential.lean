module

public import QEG.Gravity.CoeffDerived

/-!
# The quartic fast potential and its lower bound by `κ⁻ F₀`

CJP supplement, Lemma S-dressed (a) and (e). On each cell `c` the quartic potential is
`λ₁ τ_c⁴ + λ₂ τ_c² s_c² + λ₃ s_c⁴`, with the trace coordinate `τ_c = y_{c,0}` and
`s_c² = Σ_{i≥1} y_{c,i}²`. On the ray `(λ₁, λ₂, λ₃) = γ (9, 6, 1)` it is `γ D_c²`, with
`D_c = 3τ_c² + s_c²` (`quartic_ray`). If every coupling is at least `κ⁻/γ` times its ray value,
then `H₄ ≥ κ⁻ Σ_c D_c² ≥ κ⁻ F₀` (`quartic_lower`), the input `hH4` of `form_bound_e`; the harmonic
part `½ Σ ω² y²` with frequencies `ω ≥ Δ` gives the input `hVf` (`harmonic_lower`).
-/

@[expose] public section

namespace QEG.Gravity.FastPotential

open CoeffDerived

/-- `s_c² = Σ_{i≥1} y_{c,i}²`. -/
noncomputable def s2 (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : ℝ := ∑ i : Fin 6, if i = 0 then 0 else y c i ^ 2

/-- The quartic fast potential with couplings `l`. -/
noncomputable def H4 (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  ∑ c, (l 0 * y c 0 ^ 4 + l 1 * y c 0 ^ 2 * s2 y c + l 2 * s2 y c ^ 2)

theorem Dc_eq (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : Dc y c = 3 * y c 0 ^ 2 + s2 y c := by
  simp only [Dc, s2, cw, Fin.sum_univ_six]; norm_num; ring

/-- **On the ray the quartic potential is `γ Σ_c D_c²`.** -/
theorem quartic_ray (γ : ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H4 ![9 * γ, 6 * γ, γ] y = γ * ∑ c, Dc y c ^ 2 := by
  simp only [H4, Dc_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  simp; ring

theorem s2_nonneg (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : 0 ≤ s2 y c :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- **Lower bound of the quartic potential**: couplings at least `κ⁻/γ` times their ray values give
`H₄ ≥ κ⁻ F₀`. -/
theorem quartic_lower (γ κm : ℝ) (hγ : 0 < γ) (hκm : 0 ≤ κm) (l : Fin 3 → ℝ)
    (h0 : κm / γ * (9 * γ) ≤ l 0) (h1 : κm / γ * (6 * γ) ≤ l 1) (h2 : κm / γ * γ ≤ l 2)
    (y : Fin 8 → Fin 6 → ℝ) : κm * F0 y ≤ H4 l y := by
  have hray : κm * ∑ c, Dc y c ^ 2 ≤ H4 l y := by
    rw [Finset.mul_sum]; simp only [H4]
    apply Finset.sum_le_sum; intro c _
    rw [Dc_eq]
    have hs := s2_nonneg y c
    have e0 : κm / γ * (9 * γ) = 9 * κm := by field_simp
    have e1 : κm / γ * (6 * γ) = 6 * κm := by field_simp
    have e2 : κm / γ * γ = κm := by field_simp
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have a0 : 0 ≤ y c 0 ^ 4 := by positivity
    have a1 : 0 ≤ y c 0 ^ 2 * s2 y c := by positivity
    have a2 : 0 ≤ s2 y c ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h0 a0, mul_le_mul_of_nonneg_right h1 a1,
      mul_le_mul_of_nonneg_right h2 a2]
  have hF : κm * F0 y ≤ κm * ∑ c, Dc y c ^ 2 := by
    unfold F0
    have : 0 ≤ ∑ c, Dc y c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    nlinarith
  linarith

/-- The harmonic fast potential `½ Σ ω² y²`. -/
noncomputable def Vharm (ω : Fin 8 → Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  1 / 2 * ∑ c, ∑ i, ω c i ^ 2 * y c i ^ 2

/-- **Lower bound of the harmonic part**: frequencies at least `Δ` give `V ≥ (Δ²/2)|y|²`. -/
theorem harmonic_lower (Δ : ℝ) (hΔ : 0 ≤ Δ) (ω : Fin 8 → Fin 6 → ℝ) (hω : ∀ c i, Δ ≤ ω c i)
    (y : Fin 8 → Fin 6 → ℝ) : Δ ^ 2 / 2 * N y ≤ Vharm ω y := by
  simp only [Vharm, N, nc, Finset.mul_sum]
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro i _
  have : Δ ^ 2 ≤ ω c i ^ 2 := pow_le_pow_left₀ hΔ (hω c i) 2
  nlinarith [sq_nonneg (y c i)]

end QEG.Gravity.FastPotential
