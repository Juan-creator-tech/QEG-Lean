module

public import Mathlib

/-!
# Paper I, Theorem «Winding fixes topology; amplitude scaling moves along the action line»

On the helicity plane, identified with `ℂ` by the quarter-turn `I₊ = i`, the orbit of amplitude
`a ≠ 0` and helicity `σ = ±1` is `q(θ) = a e^{iσθ}`.

* `lift_unique`: two continuous angle lifts of the same nonvanishing curve differ by a constant
  multiple of `2π`; hence the winding `(ψ(2π) − ψ(0))/2π` of a loop does not depend on the lift.
* `orbit_winding`: the winding of the helicity orbit is `σ`, for every lift.
* `winding_scale_invariant`: amplitude scaling `a ↦ λa`, `λ > 0`, does not change the winding
  (the action changes by `λ²`, `Orbit.orbit_action_scaling`).
-/

@[expose] public section

namespace QEG.PaperI.Winding

open Complex Real

/-- A continuous angle lift of a curve `q` in `ℂ \ {0}`: `q(θ) = |q(θ)| e^{iψ(θ)}`. -/
def IsLift (q : ℝ → ℂ) (ψ : ℝ → ℝ) : Prop :=
  Continuous ψ ∧ ∀ θ, q θ = (‖q θ‖ : ℂ) * exp (ψ θ * I)

/-- **Two lifts differ by a constant multiple of `2π`.** -/
theorem lift_unique {q : ℝ → ℂ} (hq : ∀ θ, q θ ≠ 0) {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsLift q ψ₁)
    (h₂ : IsLift q ψ₂) : ∃ k : ℤ, ∀ θ, ψ₂ θ = ψ₁ θ + k * (2 * π) := by
  -- pointwise the difference is in `2πℤ`
  have hpt : ∀ θ, ∃ k : ℤ, ψ₂ θ - ψ₁ θ = k * (2 * π) := by
    intro θ
    have e1 := h₁.2 θ
    have e2 := h₂.2 θ
    have hn : (‖q θ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (hq θ))
    have : exp (ψ₁ θ * I) = exp (ψ₂ θ * I) := by
      have := e1.symm.trans e2
      exact mul_left_cancel₀ hn this
    obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.mp this
    refine ⟨-n, ?_⟩
    have h := congrArg Complex.im hn'
    simp at h
    push_cast
    linarith
  -- the difference divided by `2π` is a continuous integer-valued function, hence constant
  set f : ℝ → ℝ := fun θ => (ψ₂ θ - ψ₁ θ) / (2 * π)
  have hfc : Continuous f := ((h₂.1.sub h₁.1).div_const _)
  have hfZ : ∀ θ, f θ ∈ Set.range (Int.cast : ℤ → ℝ) := by
    intro θ
    obtain ⟨k, hk⟩ := hpt θ
    exact ⟨k, by simp only [f, hk]; field_simp⟩
  have hconst : ∀ θ, f θ = f 0 := by
    intro θ
    by_contra hne
    obtain ⟨m, hm⟩ := hfZ 0
    obtain ⟨k, hk⟩ := hfZ θ
    -- a half-integer strictly between `f 0` and `f θ` is attained, but values are integers
    have hmk : (m : ℝ) ≠ k := by rw [hm, hk]; exact fun h => hne h.symm
    set c : ℝ := (min (m : ℝ) k) + 1 / 2
    have hc : c ∈ Set.uIcc (f 0) (f θ) := by
      rw [← hm, ← hk, Set.mem_uIcc]
      rcases lt_or_gt_of_ne hmk with h | h
      · have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast (Int.cast_lt.mp h)
        left; constructor <;> simp only [c, min_eq_left h.le] <;> linarith
      · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast (Int.cast_lt.mp h)
        right; constructor <;> simp only [c, min_eq_right h.le] <;> linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (hfc.continuousOn (s := Set.uIcc 0 θ)) hc
    obtain ⟨n, hn⟩ := hfZ x
    rw [hx] at hn
    -- `c = min m k + 1/2` is not an integer
    have : (n : ℝ) - min (m : ℝ) k = 1 / 2 := by rw [hn]; ring
    have hmin : ∃ j : ℤ, min (m : ℝ) k = j := by
      rcases le_total (m : ℝ) k with h | h
      · exact ⟨m, min_eq_left h⟩
      · exact ⟨k, min_eq_right h⟩
    obtain ⟨j, hj⟩ := hmin
    rw [hj] at this
    have h2 : ((n - j : ℤ) : ℝ) * 2 = 1 := by push_cast; linarith
    have h3 : (n - j) * 2 = 1 := by exact_mod_cast h2
    omega
  obtain ⟨k, hk⟩ := hfZ 0
  refine ⟨k, fun θ => ?_⟩
  have := hconst θ
  simp only [f] at this hk
  rw [← hk] at this
  field_simp at this
  linarith

/-- The winding of a lift over one turn. -/
noncomputable def winding (ψ : ℝ → ℝ) : ℝ := (ψ (2 * π) - ψ 0) / (2 * π)

/-- **The winding does not depend on the lift.** -/
theorem winding_lift_indep {q : ℝ → ℂ} (hq : ∀ θ, q θ ≠ 0) {ψ₁ ψ₂ : ℝ → ℝ} (h₁ : IsLift q ψ₁)
    (h₂ : IsLift q ψ₂) : winding ψ₁ = winding ψ₂ := by
  obtain ⟨k, hk⟩ := lift_unique hq h₁ h₂
  simp only [winding, hk]; ring

/-- The helicity orbit `q(θ) = a e^{iσθ}`. -/
noncomputable def orbit (a : ℂ) (σ : ℝ) (θ : ℝ) : ℂ := a * exp ((σ * θ : ℝ) * I)

theorem orbit_lift (a : ℂ) (ha : a ≠ 0) (σ : ℝ) :
    IsLift (orbit a σ) fun θ => arg a + σ * θ := by
  refine ⟨continuous_const.add (continuous_const.mul continuous_id), fun θ => ?_⟩
  have hn : ‖orbit a σ θ‖ = ‖a‖ := by
    rw [orbit, norm_mul, show ((σ * θ : ℝ) : ℂ) * I = ((σ * θ : ℝ) : ℂ) * I from rfl,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hn]
  conv_lhs => rw [orbit, ← Complex.norm_mul_exp_arg_mul_I a]
  rw [mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **The winding of the helicity orbit is `σ`**, whatever lift is used. -/
theorem orbit_winding (a : ℂ) (ha : a ≠ 0) (σ : ℝ) {ψ : ℝ → ℝ} (hψ : IsLift (orbit a σ) ψ) :
    winding ψ = σ := by
  have hq : ∀ θ, orbit a σ θ ≠ 0 := fun θ => by simp [orbit, ha, Complex.exp_ne_zero]
  rw [← winding_lift_indep hq (orbit_lift a ha σ) hψ]
  simp only [winding]; field_simp; ring

/-- **Amplitude scaling preserves the winding class.** -/
theorem winding_scale_invariant (a : ℂ) (ha : a ≠ 0) (σ lam : ℝ) (hl : 0 < lam)
    {ψ ψ' : ℝ → ℝ} (hψ : IsLift (orbit a σ) ψ) (hψ' : IsLift (orbit ((lam : ℂ) * a) σ) ψ') :
    winding ψ' = winding ψ := by
  have ha' : (lam : ℂ) * a ≠ 0 := mul_ne_zero (by exact_mod_cast hl.ne') ha
  rw [orbit_winding _ ha' σ hψ', orbit_winding a ha σ hψ]

end QEG.PaperI.Winding
