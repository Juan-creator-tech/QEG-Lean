module

public import QEG.Christoffel
public import QEG.PaperII.EinsteinSeed

@[expose] public section

/-!
# Paper II, Section 6: the linearized curvature from the carrier connection

For a perturbation `h(y) = cos(k·y) H` of a constant carrier `η` (`H` symmetric), the
connection at first order is Paper I's `gamma1`. Its curvature at first order,
`R¹^ρ_{σμν} = ∂_μ Γ¹^ρ_{νσ} - ∂_ν Γ¹^ρ_{μσ}`, contracts to

`R¹_{σν}(x) = -cos(k·x) · ricci1 η⁻¹ k H`,

the momentum-space linearized Ricci tensor used in `einstein_quadratic_eq_fp`
(`linear_ricci_plane_wave`). The Fierz–Pauli identification of the Einstein seed thus
rests on the carrier connection itself.
-/

namespace QEG.PaperII

open Matrix QEG.Connection

/-- The plane-wave perturbation. -/
noncomputable def wave (k : Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Real.cos (k ⬝ᵥ y) • H

/-- The first-order curvature of the first-order connection. -/
noncomputable def riem1 (η : Matrix (Fin 4) (Fin 4) ℝ) (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (ρ σ μ ν : Fin 4) : ℝ :=
  pd (fun y => gamma1 η h y ρ ν σ) μ x - pd (fun y => gamma1 η h y ρ μ σ) ν x

/-- Its Ricci contraction. -/
noncomputable def ricciLin (η : Matrix (Fin 4) (Fin 4) ℝ)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (σ ν : Fin 4) : ℝ :=
  ∑ ρ, riem1 η h x ρ σ ρ ν

theorem hasFDerivAt_dot (k x : Fin 4 → ℝ) :
    HasFDerivAt (fun y => k ⬝ᵥ y)
      (LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)) x := by
  have := (LinearMap.toContinuousLinearMap
    (dotProductBilin ℝ ℝ k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ)).hasFDerivAt (x := x)
  convert this using 1
  funext y; simp [dotProductBilin]

theorem pd_cos (c : ℝ) (k x : Fin 4 → ℝ) (μ : Fin 4) :
    pd (fun y => c * Real.cos (k ⬝ᵥ y)) μ x = -(c * Real.sin (k ⬝ᵥ x) * k μ) := by
  have h := ((Real.hasDerivAt_cos (k ⬝ᵥ x)).comp_hasFDerivAt x (hasFDerivAt_dot k x)).const_mul c
  unfold pd
  rw [show (fun y => c * Real.cos (k ⬝ᵥ y)) = (fun y => c * (Real.cos ∘ dotProduct k) y) from rfl,
    h.fderiv]
  simp [dotProduct_single]; ring

theorem pd_sin (c : ℝ) (k x : Fin 4 → ℝ) (μ : Fin 4) :
    pd (fun y => c * Real.sin (k ⬝ᵥ y)) μ x = c * Real.cos (k ⬝ᵥ x) * k μ := by
  have h := ((Real.hasDerivAt_sin (k ⬝ᵥ x)).comp_hasFDerivAt x (hasFDerivAt_dot k x)).const_mul c
  unfold pd
  rw [show (fun y => c * Real.sin (k ⬝ᵥ y)) = (fun y => c * (Real.sin ∘ dotProduct k) y) from rfl,
    h.fderiv]
  simp [dotProduct_single]; ring

/-- The first-order connection of the plane wave. -/
noncomputable def cw (η : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (ρ μ ν : Fin 4) : ℝ :=
  (1 / 2) * ∑ σ, η⁻¹ ρ σ * (k μ * H σ ν + k ν * H σ μ - k σ * H μ ν)

theorem gamma1_wave (η : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ)
    (y : Fin 4 → ℝ) (ρ μ ν : Fin 4) :
    gamma1 η (wave k H) y ρ μ ν = -(cw η k H ρ μ ν) * Real.sin (k ⬝ᵥ y) := by
  have e : ∀ a b, (fun z => wave k H z a b) = fun z => H a b * Real.cos (k ⬝ᵥ z) := by
    intro a b; funext z; simp [wave, mul_comm]
  simp only [gamma1, cw, e, pd_cos, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  congr 1; funext σ; ring

theorem pd_gamma1_wave (η : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4 → ℝ)
    (H : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) (ρ μ ν α : Fin 4) :
    pd (fun y => gamma1 η (wave k H) y ρ μ ν) α x =
      -(cw η k H ρ μ ν) * Real.cos (k ⬝ᵥ x) * k α := by
  have : (fun y => gamma1 η (wave k H) y ρ μ ν) =
      fun y => -(cw η k H ρ μ ν) * Real.sin (k ⬝ᵥ y) := by
    funext y; exact gamma1_wave η k H y ρ μ ν
  rw [this, pd_sin]

set_option maxHeartbeats 8000000 in
/-- **The linearized Ricci tensor of the carrier connection.** -/
theorem linear_ricci_plane_wave (η : Matrix (Fin 4) (Fin 4) ℝ) (hM : ∀ i j, η⁻¹ i j = η⁻¹ j i)
    (k : Fin 4 → ℝ) (H : Matrix (Fin 4) (Fin 4) ℝ) (hH : ∀ i j, H i j = H j i)
    (x : Fin 4 → ℝ) (σ ν : Fin 4) :
    ricciLin η (wave k H) x σ ν = -Real.cos (k ⬝ᵥ x) * ricci1 η⁻¹ k H σ ν := by
  simp only [ricciLin, riem1, pd_gamma1_wave, cw]
  simp only [ricci1, QEG.FPGeneral.k2, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, smul_eq_mul, Matrix.trace,
    Matrix.diag, Matrix.mul_apply]
  fin_cases σ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;>
    (try simp only [hH 1 0, hH 2 0, hH 2 1, hH 3 0, hH 3 1, hH 3 2, hM 1 0, hM 2 0, hM 2 1, hM 3 0, hM 3 1, hM 3 2]) <;> ring

end QEG.PaperII
