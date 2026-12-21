module

public import Mathlib

/-!
# Paper I, Theorems «Canonical action of the closed carrier orbits» and «Winding fixes topology;
amplitude scaling moves along the action line»

On one transverse mode, `p = M_A g₀(q̇)` and, in the orbit angle `θ = ω_A t`, `p·dq = g_J(q_θ, q_θ) dθ`
with `g_J = M_A ω_A g₀`. For `q(θ) = a cos θ + b sin θ`:

* `canonical_action`: `(1/2π) ∮ p·dq = ½ (g_J(a,a) + g_J(b,b))` (direct integration);
* `helicity_orbit_action`: on a helicity orbit `b = σ I₊ a`, `J_γ = g_J(a,a) > 0`, `A_γ = 2π J_γ`;
* `orbit_action_scaling`: amplitude scaling `a ↦ λ a` sends `J_γ ↦ λ² J_γ`; the actions fill the
  positive half-line, so there is no least positive orbit action.
-/

@[expose] public section

namespace QEG.PaperI.Orbit

open Real intervalIntegral

/-- The Euclidean square of a configuration in a `g₀`-orthonormal basis. -/
def sq2 (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2

theorem sq2_pos {a : Fin 2 → ℝ} (ha : a ≠ 0) : 0 < sq2 a := by
  by_contra h; push Not at h
  simp only [sq2] at h
  have h0 : a 0 ^ 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have h1 : a 1 ^ 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have e0 : a 0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
  have e1 : a 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
  exact ha (funext fun i => by fin_cases i <;> simp [e0, e1])

/-- The orbit `q(θ) = a cos θ + b sin θ` and its angular velocity. -/
noncomputable def orbit (a b : Fin 2 → ℝ) (θ : ℝ) : Fin 2 → ℝ := cos θ • a + sin θ • b
noncomputable def orbitVel (a b : Fin 2 → ℝ) (θ : ℝ) : Fin 2 → ℝ := (-sin θ) • a + cos θ • b

/-- **Theorem «Canonical action of the closed carrier orbits», the general formula.**
`(1/2π) ∫₀^{2π} g_J(q_θ, q_θ) dθ = ½ (g_J(a,a) + g_J(b,b))` with `g_J = κ g₀`, `κ = M_A ω_A`. -/
theorem canonical_action (κ : ℝ) (a b : Fin 2 → ℝ) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, κ * sq2 (orbitVel a b θ) =
      (1 / 2) * (κ * sq2 a + κ * sq2 b) := by
  have hexp : ∀ θ, κ * sq2 (orbitVel a b θ) =
      κ * (sq2 a * sin θ ^ 2 + sq2 b * cos θ ^ 2 - 2 * (a 0 * b 0 + a 1 * b 1) * (sin θ * cos θ)) := by
    intro θ; simp only [sq2, orbitVel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_const_mul]
  have hs : ∫ θ in (0 : ℝ)..2 * π, sin θ ^ 2 = π := by
    rw [integral_sin_sq]; simp [sin_two_pi, cos_two_pi]
  have hc : ∫ θ in (0 : ℝ)..2 * π, cos θ ^ 2 = π := by
    rw [integral_cos_sq]; simp [sin_two_pi, cos_two_pi]
  have hsc : ∫ θ in (0 : ℝ)..2 * π, sin θ * cos θ = 0 := by
    rw [integral_sin_mul_cos₁]; simp [sin_two_pi]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs, hc, hsc]
  · field_simp; ring
  all_goals first
    | exact (continuous_const.mul ((continuous_sin.pow 2))).intervalIntegrable _ _
    | exact (continuous_const.mul ((continuous_cos.pow 2))).intervalIntegrable _ _
    | exact ((continuous_const.mul (continuous_sin.pow 2)).add
        (continuous_const.mul (continuous_cos.pow 2))).intervalIntegrable _ _
    | exact (continuous_const.mul (continuous_sin.mul continuous_cos)).intervalIntegrable _ _

/-- The positive quarter-turn. -/
def Iplus (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![-u 1, u 0]

theorem sq2_Iplus (u : Fin 2 → ℝ) : sq2 (Iplus u) = sq2 u := by
  simp [sq2, Iplus]; ring

/-- **The action of a helicity orbit**: for `b = σ I₊ a` (`σ = ±1`), `J_γ = g_J(a,a)`, positive for
`a ≠ 0`, and `A_γ = 2π J_γ`. -/
theorem helicity_orbit_action (κ : ℝ) (hκ : 0 < κ) (a : Fin 2 → ℝ) (ha : a ≠ 0) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    let J := (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, κ * sq2 (orbitVel a (σ • Iplus a) θ)
    J = κ * sq2 a ∧ 0 < J ∧ 2 * π * J = ∫ θ in (0 : ℝ)..2 * π, κ * sq2 (orbitVel a (σ • Iplus a) θ) := by
  intro J
  have hb : sq2 (σ • Iplus a) = sq2 a := by
    have : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [sq2, Pi.smul_apply, smul_eq_mul, mul_pow, this, one_mul]
    exact sq2_Iplus a
  have hJ : J = κ * sq2 a := by
    simp only [J]; rw [canonical_action, hb]; ring
  have hpos : 0 < sq2 a := sq2_pos ha
  refine ⟨hJ, by rw [hJ]; positivity, ?_⟩
  simp only [J]; field_simp

/-- **Theorem «Canonical action of closed orbits», the action parametrization.** On a helicity
orbit `b = σ I₊ a` (`a ≠ 0`, `σ = ±1`), reparametrized by the action `A = J θ` (`J > 0`),
`q_σ(A) = cos(A/J) a + sin(A/J) σ I₊ a` is the rotation of `q(0) = a` by the angle `σ A / J`
(`exp(σ I₊ A / J) q(0)`); it has period `2πJ` in `A`, and it identifies two actions exactly when
they differ by a multiple of `2πJ`: the orbit is the action circle `𝔸/(2πJ ℤ)`. -/
theorem action_parametrization (J : ℝ) (hJ : 0 < J) (a : Fin 2 → ℝ) (ha : a ≠ 0) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    (∀ A : ℝ, orbit a (σ • Iplus a) (A / J) =
      ![cos (σ * A / J) * a 0 - sin (σ * A / J) * a 1,
        sin (σ * A / J) * a 0 + cos (σ * A / J) * a 1]) ∧
    (∀ A : ℝ, orbit a (σ • Iplus a) ((A + 2 * π * J) / J) = orbit a (σ • Iplus a) (A / J)) ∧
    ∀ A A' : ℝ, orbit a (σ • Iplus a) (A / J) = orbit a (σ • Iplus a) (A' / J) ↔
      ∃ k : ℤ, A' = A + k * (2 * π * J) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hJ0 : J ≠ 0 := hJ.ne'
  refine ⟨fun A => ?_, fun A => ?_, fun A A' => ⟨fun h => ?_, ?_⟩⟩
  · funext i
    fin_cases i <;> simp [orbit, Iplus] <;> rcases hσ with rfl | rfl <;>
      simp [neg_div, cos_neg, sin_neg] <;> ring
  · rw [show (A + 2 * π * J) / J = A / J + 2 * π by field_simp]
    simp [orbit, cos_add_two_pi, sin_add_two_pi]
  · -- compare the components along `a` and `I₊ a`
    have hsq : 0 < sq2 a := sq2_pos ha
    set θ := A / J; set θ' := A' / J
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp only [orbit, Iplus, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one] at e0 e1
    have hc : (cos θ - cos θ') * sq2 a = 0 := by
      simp only [sq2]; linear_combination a 0 * e0 + a 1 * e1
    have hs : (sin θ - sin θ') * (σ * sq2 a) = 0 := by
      simp only [sq2]; linear_combination (-a 1) * e0 + a 0 * e1
    have hcos : cos θ = cos θ' := by
      have := (mul_eq_zero.mp hc).resolve_right hsq.ne'; linarith
    have hσne : σ * sq2 a ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hsq.ne'
    have hsin : sin θ = sin θ' := by
      have := (mul_eq_zero.mp hs).resolve_right hσne; linarith
    have hang : (θ : Real.Angle) = θ' := Real.Angle.cos_sin_inj hcos hsin
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang.symm
    refine ⟨k, ?_⟩
    have : A' / J - A / J = k * (2 * π) := by rw [hk]; ring
    field_simp at this ⊢
    linarith
  · rintro ⟨k, rfl⟩
    rw [show (A + k * (2 * π * J)) / J = A / J + k * (2 * π) by field_simp]
    simp only [orbit]
    rw [cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

/-- **Theorem «Winding fixes topology; amplitude scaling moves along the action line».** Amplitude
scaling `a ↦ λ a` sends `J_γ ↦ λ² J_γ`; hence every positive action is attained and there is no
least positive orbit action. -/
theorem orbit_action_scaling (κ : ℝ) (hκ : 0 < κ) (a : Fin 2 → ℝ) (ha : a ≠ 0) :
    (∀ lam : ℝ, κ * sq2 (lam • a) = lam ^ 2 * (κ * sq2 a)) ∧
    (∀ J : ℝ, 0 < J → ∃ lam : ℝ, 0 < lam ∧ κ * sq2 (lam • a) = J) ∧
    ¬ ∃ Jmin : ℝ, 0 < Jmin ∧ ∀ lam : ℝ, lam ≠ 0 → Jmin ≤ κ * sq2 (lam • a) := by
  have hpos : 0 < κ * sq2 a := mul_pos hκ (sq2_pos ha)
  have hscale : ∀ lam : ℝ, κ * sq2 (lam • a) = lam ^ 2 * (κ * sq2 a) := fun lam => by
    simp only [sq2, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hscale, fun J hJ => ⟨Real.sqrt (J / (κ * sq2 a)), Real.sqrt_pos.mpr (by positivity), ?_⟩,
    ?_⟩
  · have := (sq2_pos ha).ne'
    rw [hscale, Real.sq_sqrt (by positivity)]; field_simp
  · rintro ⟨Jmin, hJmin, hle⟩
    set lam := Real.sqrt (Jmin / (2 * (κ * sq2 a)))
    have hl : 0 < lam := Real.sqrt_pos.mpr (by positivity)
    have := hle lam hl.ne'
    rw [hscale, Real.sq_sqrt (by positivity)] at this
    have : Jmin ≤ Jmin / 2 := by
      calc Jmin ≤ Jmin / (2 * (κ * sq2 a)) * (κ * sq2 a) := this
        _ = Jmin / 2 := by have := (sq2_pos ha).ne'; field_simp
    linarith

end QEG.PaperI.Orbit
