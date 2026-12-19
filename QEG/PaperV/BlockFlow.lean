module

public import Mathlib

/-!
# Paper V: block flow, pair kernel and response invariance

Supplemental Propositions `prop:qeguvtwostepnonlinear` and `prop:qegsupppoleevaluation`,
Proposition `prop:v133transition`, Supplemental Theorems `thm:qegmacrodeterminationfunctor` and
`thm:qegsupppredictionquotient`(iii):

* `two_step`: two blocking steps give `16μ + 16γA(μ) + 4γA(4μ) + O(γ²)` for a Lipschitz tadpole;
* `pole_invariant`, `shear_scale_vanishes`: the physical trace pole is resolution independent and the
  shear scale vanishes as `2⁻ⁿ`;
* `separation_density`: the separation density of two uniform points in a ball is normalized and
  `⟨1/u⟩ = 6/(5r)`, so the homogeneous pair energy is `(3/5)GM²/r`;
* `common_resolvent`, `ratio_invariant`: the scale-dependent coefficients are blind to source
  rescaling, and ratios of descendants of one ground coordinate are metrologically invariant.
-/

@[expose] public section

namespace QEG.PaperV.BlockFlow

/-- **Two blocking steps** (Supp. Prop. `prop:qeguvtwostepnonlinear`): with the one-step map
`μ ↦ 4μ + 4γA(μ)` and an `L`-Lipschitz tadpole `A`, two steps give
`16μ + 16γA(μ) + 4γA(4μ)` up to a remainder bounded by `16Lγ²‖A(μ)‖`, i.e. `O(γ²)`. -/
theorem two_step {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V → V) {L : NNReal}
    (hA : LipschitzWith L A) (γ : ℝ) (hγ : 0 ≤ γ) (μ : V) :
    let step := fun ν : V => (4 : ℝ) • ν + (4 * γ) • A ν
    ‖step (step μ) - ((16 : ℝ) • μ + (16 * γ) • A μ + (4 * γ) • A ((4 : ℝ) • μ))‖ ≤
      16 * L * γ ^ 2 * ‖A μ‖ := by
  intro step
  have e : step (step μ) - ((16 : ℝ) • μ + (16 * γ) • A μ + (4 * γ) • A ((4 : ℝ) • μ)) =
      (4 * γ) • (A ((4 : ℝ) • μ + (4 * γ) • A μ) - A ((4 : ℝ) • μ)) := by
    simp only [step, smul_add, smul_smul, smul_sub]; module
  rw [e, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hl := hA.dist_le_mul ((4 : ℝ) • μ + (4 * γ) • A μ) ((4 : ℝ) • μ)
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (by positivity)] at hl
  calc 4 * γ * ‖A ((4 : ℝ) • μ + (4 * γ) • A μ) - A ((4 : ℝ) • μ)‖
      ≤ 4 * γ * (L * (4 * γ * ‖A μ‖)) := by gcongr
    _ = 16 * L * γ ^ 2 * ‖A μ‖ := by ring

/-- **Resolution check** (Supp. Prop. `prop:qegsupppoleevaluation`): the leading trace mass
`μ_{τ,n} = 4ⁿμ_{τ,0}` on `ℓ_n = 2ⁿℓ_UV` gives the same physical pole at every step,
`√(2·4ⁿμ)/(2ⁿℓ) = √(2μ)/ℓ`, while a shear mass bounded by `5γ₄` gives a scale `≤ √(10γ₄)/ℓ_n → 0`. -/
theorem pole_invariant (n : ℕ) {μ ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.sqrt (2 * (4 ^ n * μ)) / (2 ^ n * ℓ) = Real.sqrt (2 * μ) / ℓ := by
  have h4 : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [show 2 * (4 ^ n * μ) = (2 ^ n) ^ 2 * (2 * μ) by rw [h4]; ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

theorem shear_scale_vanishes (n : ℕ) {μS γ ℓ : ℝ} (hℓ : 0 < ℓ) (hb : |μS| < 5 * γ) :
    Real.sqrt (|2 * μS|) / (2 ^ n * ℓ) ≤ Real.sqrt (10 * γ) / (2 ^ n * ℓ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.sqrt_le_sqrt
  rw [abs_mul]; norm_num; linarith

end QEG.PaperV.BlockFlow

namespace QEG.PaperV.BlockFlow
open intervalIntegral

/-- **Separation density in a ball** (Prop. `prop:v133transition`): the density
`p(u) = (3u²/r³) g_r(u)`, `g_r(u) = 1 − 3u/(4r) + u³/(16r³)`, of the distance between two uniform
points in `B_r` is normalized, and `⟨1/u⟩ = 6/(5r)`, so the homogeneous pair energy
`½G M²⟨1/u⟩` is `(3/5)GM²/r`. -/
theorem separation_density {r : ℝ} (hr : 0 < r) :
    (∫ u in (0 : ℝ)..(2 * r), 3 * u ^ 2 / r ^ 3 * (1 - 3 * u / (4 * r) + u ^ 3 / (16 * r ^ 3))) = 1 ∧
      (∫ u in (0 : ℝ)..(2 * r), 3 * u / r ^ 3 * (1 - 3 * u / (4 * r) + u ^ 3 / (16 * r ^ 3))) =
        6 / (5 * r) := by
  have e1 : ∀ u : ℝ, 3 * u ^ 2 / r ^ 3 * (1 - 3 * u / (4 * r) + u ^ 3 / (16 * r ^ 3)) =
      (3 / r ^ 3) * u ^ 2 - (9 / (4 * r ^ 4)) * u ^ 3 + (3 / (16 * r ^ 6)) * u ^ 5 := by
    intro u; field_simp; ring
  have e2 : ∀ u : ℝ, 3 * u / r ^ 3 * (1 - 3 * u / (4 * r) + u ^ 3 / (16 * r ^ 3)) =
      (3 / r ^ 3) * u ^ 1 - (9 / (4 * r ^ 4)) * u ^ 2 + (3 / (16 * r ^ 6)) * u ^ 4 := by
    intro u; field_simp; ring
  simp_rw [e1, e2]
  have ii : ∀ k : ℕ, ∀ c : ℝ, IntervalIntegrable (fun u : ℝ => c * u ^ k) MeasureTheory.volume 0 (2 * r) :=
    fun k c => (by fun_prop : Continuous fun u : ℝ => c * u ^ k).intervalIntegrable _ _
  constructor
  · rw [integral_add ((ii 2 _).sub (ii 3 _)) (ii 5 _), integral_sub (ii 2 _) (ii 3 _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_pow, integral_pow,
      integral_pow]
    field_simp; ring
  · rw [integral_add ((ii 1 _).sub (ii 2 _)) (ii 4 _), integral_sub (ii 1 _) (ii 2 _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_pow, integral_pow,
      integral_pow]
    field_simp; ring

end QEG.PaperV.BlockFlow

namespace QEG.PaperV.BlockFlow

/-- **Common resolvent** (Supp. Thm. `thm:qegmacrodeterminationfunctor`): a coefficient
`G_X = 𝔉_X R I_X B J / 𝔑_X[J]`, with a linear composed response and a normalization homogeneous of
degree one, is unchanged by a common rescaling of the source. -/
theorem common_resolvent {V : Type*} [AddCommGroup V] [Module ℝ V] (T : V →ₗ[ℝ] ℝ) (N : V → ℝ)
    (hN : ∀ (c : ℝ) J, N (c • J) = c * N J) {c : ℝ} (hc : c ≠ 0) (J : V) (hJ : N J ≠ 0) :
    T (c • J) / N (c • J) = T J / N J := by
  rw [map_smul, hN, smul_eq_mul]; field_simp

/-- **Ratios of descendants are metrologically invariant** (Supp. Thm.
`thm:qegsupppredictionquotient`(iii)): descendants `m = m_ground·f` of one ground coordinate have
ratios independent of the rank-one metrological action `m_ground ↦ λ m_ground`. -/
theorem ratio_invariant {lam m f₁ f₂ : ℝ} (hl : lam ≠ 0) (hm : m ≠ 0) :
    (lam * m * f₁) / (lam * m * f₂) = f₁ / f₂ := by
  rcases eq_or_ne f₂ 0 with h | h
  · simp [h]
  · field_simp

end QEG.PaperV.BlockFlow
