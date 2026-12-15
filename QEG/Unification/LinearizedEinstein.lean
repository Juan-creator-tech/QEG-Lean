module

public import QEG.Unification.QuadraticField
public import QEG.Unification.FPIdentity

@[expose] public section

/-!
# Linearized Einstein equations from the Fierz–Pauli action, at field level

The metric perturbation `h` has sixteen components `h (μ, ν)`; the action density is the
Fierz–Pauli form of its first derivatives plus a source coupling,
`L[h] = Bfp (∂h) (∂h) - ∑ J_{μν} h_{μν}` (`fp_density`), the instance of `QuadraticField`
with coefficients `Cfp`.

* `fp_qEL`: for `h` of class `C²` and symmetric, the Euler–Lagrange expression of component
  `(μ, ν)` is `-2 η_μ η_ν G¹_{μν} - J_{μν}`, with `G¹` the linearized Einstein tensor.
* `linearized_einstein_iff`: the first variation of the Fierz–Pauli action vanishes for every
  smooth compactly supported variation if and only if the linearized Einstein equations
  `-2 G¹^{μν} = J_{μν}` hold at every point.
-/

namespace QEG.Unification

open MeasureTheory QEG.PaperII QEG.Unification.FP

local notation "X" => (Fin 4 → ℝ)

/-- Coefficients of the Fierz–Pauli action as a quadratic action. -/
noncomputable def Cfp (a : Fin 4 × Fin 4) (ρ : Fin 4) (b : Fin 4 × Fin 4) (σ : Fin 4) : ℝ :=
  Bfp (unitA a ρ) (unitA b σ) + Bfp (unitA b σ) (unitA a ρ)

/-- The quadratic part of the density is the Fierz–Pauli form. -/
theorem fp_density (Y : Arr) :
    (1 / 2) * (∑ a, ∑ ρ, ∑ b, ∑ σ, Cfp a ρ b σ * Y a ρ * Y b σ) = Bfp Y Y := by
  have h1 : ∀ a ρ, ∑ b, ∑ σ, Bfp (unitA a ρ) (unitA b σ) * Y a ρ * Y b σ =
      Y a ρ * Bfp (unitA a ρ) Y := fun a ρ => by
    rw [← Bfp_basis_right]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => by ring
  have h2 : ∀ a ρ, ∑ b, ∑ σ, Bfp (unitA b σ) (unitA a ρ) * Y a ρ * Y b σ =
      Y a ρ * Bfp Y (unitA a ρ) := fun a ρ => by
    rw [← Bfp_basis_left]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => by ring
  have e : (∑ a, ∑ ρ, ∑ b, ∑ σ, Cfp a ρ b σ * Y a ρ * Y b σ) =
      (∑ a, ∑ ρ, Y a ρ * Bfp (unitA a ρ) Y) + ∑ a, ∑ ρ, Y a ρ * Bfp Y (unitA a ρ) := by
    simp only [Cfp, add_mul, Finset.sum_add_distrib, h1, h2]
  rw [e, Bfp_basis_left, Bfp_basis_right]
  ring

/-- Second derivatives of the field at a point: `D (μ, ν) ρ σ = ∂_ρ ∂_σ h_{μν}`. -/
noncomputable def D2 (h : Fin 4 × Fin 4 → X → ℝ) (x : X) (b : Fin 4 × Fin 4) (ρ σ : Fin 4) : ℝ :=
  dd (dd (h b) σ) ρ x

theorem Ds_D2 {h : Fin 4 × Fin 4 → X → ℝ} (hh : ∀ b, ContDiff ℝ 2 (h b))
    (hsym : ∀ μ ν, h (ν, μ) = h (μ, ν)) (x : X) (b : Fin 4 × Fin 4) (ρ σ : Fin 4) :
    Ds (D2 h x) b ρ σ = D2 h x b ρ σ := by
  have hb : h (b.2, b.1) = h b := by simpa using hsym b.1 b.2
  have hc : dd (dd (h b) ρ) σ x = dd (dd (h b) σ) ρ x := dd_comm (hh b) x ρ σ
  simp only [Ds, D2, hb, hc]
  ring

theorem pair_sum (W Y : Arr) :
    ∑ a, ∑ ρ, (Bfp (unitA a ρ) Y + Bfp Y (unitA a ρ)) * W a ρ = Bfp W Y + Bfp Y W := by
  rw [← Bfp_basis_left W Y, ← Bfp_basis_right Y W, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ρ _ => by ring

/-- **Euler–Lagrange expression of the Fierz–Pauli action.** -/
theorem fp_qEL {J h : Fin 4 × Fin 4 → X → ℝ}
    (hh : ∀ b, ContDiff ℝ 2 (h b)) (hsym : ∀ μ ν, h (ν, μ) = h (μ, ν)) (μ ν : Fin 4) (x : X) :
    qEL Cfp J h (μ, ν) x = -2 * η μ * η ν * G1 (D2 h x) μ ν - J (μ, ν) x := by
  set c : Fin 4 × Fin 4 := (μ, ν)
  set V : Fin 4 → Arr := fun r b σ => D2 h x b r σ with hV
  have hS1 : (∑ a, ∑ ρ, ∑ σ, Cfp a ρ c σ * dd (dd (h a) ρ) σ x) =
      ∑ r, (Bfp (V r) (unitA c r) + Bfp (unitA c r) (V r)) := by
    calc _ = ∑ a, ∑ σ, ∑ ρ, Cfp a ρ c σ * dd (dd (h a) ρ) σ x :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ σ, ∑ a, ∑ ρ, Cfp a ρ c σ * dd (dd (h a) ρ) σ x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun σ _ => by
          rw [← pair_sum (V σ) (unitA c σ)]
          rfl
  have hS2 : (∑ ρ, ∑ b, ∑ σ, Cfp c ρ b σ * dd (dd (h b) σ) ρ x) =
      ∑ r, (Bfp (V r) (unitA c r) + Bfp (unitA c r) (V r)) := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← pair_sum (V ρ) (unitA c ρ)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun σ _ => ?_
    simp only [Cfp, V, D2]
    ring
  have hVD : ∀ r, V r = fun b σ => Ds (D2 h x) b r σ := fun r => by
    funext b σ; simp only [V, Ds_D2 hh hsym]
  have key := fp_einstein_identity (D2 h x) μ ν
  simp only [← hVD] at key
  unfold qEL
  rw [hS1, hS2, ← key]
  ring

/-- **Linearized Einstein equations from the Fierz–Pauli action.** -/
theorem linearized_einstein_iff {J h : Fin 4 × Fin 4 → X → ℝ}
    (hh : ∀ b, ContDiff ℝ 2 (h b)) (hsym : ∀ μ ν, h (ν, μ) = h (μ, ν))
    (hJ : ∀ b, Continuous (J b)) :
    (∀ φ : Fin 4 × Fin 4 → X → ℝ, (∀ b, ContDiff ℝ (⊤ : ℕ∞) (φ b)) →
        (∀ b, HasCompactSupport (φ b)) → deriv (qDeltaS Cfp J h φ) 0 = 0) ↔
      ∀ μ ν x, -2 * η μ * η ν * G1 (D2 h x) μ ν = J (μ, ν) x := by
  rw [quadratic_field_iff hh hJ]
  constructor
  · intro H μ ν x
    have := H (μ, ν) x
    rw [fp_qEL hh hsym] at this
    linarith
  · rintro H ⟨μ, ν⟩ x
    rw [fp_qEL hh hsym, H μ ν x, sub_self]

end QEG.Unification
