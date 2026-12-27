module

public import Mathlib

/-!
# Paper IV, Sect. `subsec:qegIVR0Noether`: phase moment, flux charts, Gauss principle, vacuum

* `phase_lagrangian`: derivatives of `L₀ = (κu²/2)(χ̇ − a₀)²` in `χ̇`, `a₀` and (chart
  `a₀ = (q_*/ħ)A₀`) `A₀`, and the Legendre transform `H_can = J²/(2κu²) + Ja₀` (Thm 4.6 (i));
* `charge_lattice`: `J_tot = mħ` gives `Q = (q_*/ħ)J_tot = mq_*` (Thm 4.6 (ii));
* `flux_charts`: `∮a → 2πn` gives `∮A = (ħ/q_*)∮a → 2πħn/q_*` (Thm 4.6 (iii));
* `gauss_variational`: weak form, stationary value and minimality of `½a(φ,φ) − ℓ(φ)` (Prop 4.8);
* `positive_vacuum`: `c₂q + c₄q² > 0` for `q > 0`, `c₂ ≥ 0`, `c₄ > 0` (Cor 4.14).
-/

@[expose] public section

namespace QEG.PaperIV.ChargePhase

open Filter Topology

/-- **Phase moment** (Thm 4.6 (i)). -/
theorem phase_lagrangian (κ u a₀ ħ q w : ℝ) (hk : κ * u ^ 2 ≠ 0) :
    HasDerivAt (fun x => κ * u ^ 2 / 2 * (x - a₀) ^ 2) (κ * u ^ 2 * (w - a₀)) w ∧
    HasDerivAt (fun b => κ * u ^ 2 / 2 * (w - b) ^ 2) (-(κ * u ^ 2 * (w - a₀))) a₀ ∧
    HasDerivAt (fun B => κ * u ^ 2 / 2 * (w - q / ħ * B) ^ 2)
      (-(q / ħ) * (κ * u ^ 2 * (w - q / ħ * (ħ / q * a₀)))) (ħ / q * a₀) ∧
    (let J := κ * u ^ 2 * (w - a₀)
     J * w - κ * u ^ 2 / 2 * (w - a₀) ^ 2 = J ^ 2 / (2 * (κ * u ^ 2)) + J * a₀) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (((hasDerivAt_id' w).sub_const a₀).pow 2).const_mul (κ * u ^ 2 / 2)
    convert this using 1; push_cast; ring
  · have := (((hasDerivAt_id' a₀).const_sub w).pow 2).const_mul (κ * u ^ 2 / 2)
    convert this using 1; push_cast; ring
  · have := ((((hasDerivAt_id' (ħ / q * a₀)).const_mul (q / ħ)).const_sub w).pow 2).const_mul
      (κ * u ^ 2 / 2)
    convert this using 1; push_cast; ring
  · simp only; field_simp; ring

/-- **Charge lattice** (Thm 4.6 (ii)): `J_tot = mħ ⟹ Q = mq_*`. -/
theorem charge_lattice (ħ q : ℝ) (hħ : ħ ≠ 0) (m : ℤ) : q / ħ * (m * ħ) = m * q := by
  field_simp

/-- **Flux in the two Maxwell charts** (Thm 4.6 (iii)). -/
theorem flux_charts (flux : ℕ → ℝ) (n : ℤ) (ħ q : ℝ)
    (h : Tendsto flux atTop (𝓝 (2 * Real.pi * n))) :
    Tendsto (fun k => ħ / q * flux k) atTop (𝓝 (2 * Real.pi * ħ * n / q)) := by
  have := h.const_mul (ħ / q)
  convert this using 2; ring

/-- **Positive charged potential** (Cor 4.14 (i)). -/
theorem positive_vacuum (c₂ c₄ q : ℝ) (h2 : 0 ≤ c₂) (h4 : 0 < c₄) (hq : 0 < q) :
    c₄ * q ^ 2 ≤ c₂ * q + c₄ * q ^ 2 ∧ 0 < c₂ * q + c₄ * q ^ 2 := by
  constructor
  · nlinarith
  · positivity

theorem gauss_variational {V : Type*} [AddCommGroup V] [Module ℝ V] (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ha : ∀ u w, a u w = a w u) (ℓ : V →ₗ[ℝ] ℝ) (φ : V) :
    (∀ ψ (t : ℝ), 1 / 2 * a (φ + t • ψ) (φ + t • ψ) - ℓ (φ + t • ψ) =
      (1 / 2 * a φ φ - ℓ φ) + t * (a φ ψ - ℓ ψ) + t ^ 2 / 2 * a ψ ψ) ∧
    (∀ ψ, HasDerivAt (fun t : ℝ => 1 / 2 * a (φ + t • ψ) (φ + t • ψ) - ℓ (φ + t • ψ))
      (a φ ψ - ℓ ψ) 0) ∧
    ((∀ ψ, a φ ψ = ℓ ψ) → 1 / 2 * a φ φ - ℓ φ = -(1 / 2) * ℓ φ) ∧
    ((∀ ψ, a φ ψ = ℓ ψ) → (∀ ψ, ψ ≠ 0 → 0 < a ψ ψ) → ∀ χ, χ ≠ φ →
      1 / 2 * a φ φ - ℓ φ < 1 / 2 * a χ χ - ℓ χ) := by
  have hexp : ∀ ψ (t : ℝ), 1 / 2 * a (φ + t • ψ) (φ + t • ψ) - ℓ (φ + t • ψ) =
      (1 / 2 * a φ φ - ℓ φ) + t * (a φ ψ - ℓ ψ) + t ^ 2 / 2 * a ψ ψ := by
    intro ψ t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ha ψ φ]
    ring
  refine ⟨hexp, fun ψ => ?_, fun h => by have := h φ; linarith, fun h hpos χ hχ => ?_⟩
  · have hq : HasDerivAt (fun t : ℝ => (1 / 2 * a φ φ - ℓ φ) + t * (a φ ψ - ℓ ψ) +
        t ^ 2 / 2 * a ψ ψ) (a φ ψ - ℓ ψ) 0 := by
      have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (a φ ψ - ℓ ψ)).const_add (1 / 2 * a φ φ - ℓ φ)
      have h2 := ((hasDerivAt_pow 2 (0:ℝ)).div_const 2).mul_const (a ψ ψ)
      convert h1.add h2 using 1 <;> first | (funext t; simp) | simp
    exact hq.congr_of_eventuallyEq (Eventually.of_forall fun t => hexp ψ t)
  · have e := hexp (χ - φ) 1
    simp only [one_smul, add_sub_cancel, one_mul, one_pow] at e
    rw [e, h (χ - φ), sub_self, add_zero]
    have := hpos (χ - φ) (sub_ne_zero.mpr hχ)
    linarith


end QEG.PaperIV.ChargePhase
