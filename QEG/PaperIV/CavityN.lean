module

public import Mathlib

/-!
# The canonical branch of the nucleonic cavity (Paper IV, Suppl. Lemma «Canonical branch of the cavity»)

Mathlib-only.  On the canonical branch the bridge is `J_N = ζJ₀` with `J₀` an equivariant isometry
(Thm S11.15 (i)); a unit vertex amplitude `ζ² = 1` (main Prop. 10.8 (P1)) gives `J_N†J_N = 1`
(`canonical_bridge`), and a unit source amplitude `ξ² = 1` on a unit axial datum gives `‖s_N‖² = 1`
(`canonical_source`).  The order count `A_N = 0` is `pencil_no_quadratic`: the affine pencil
has no direct second-order term.
-/

@[expose] public section

namespace QEG.PaperIV.CavityN

open Matrix

/-- **Unit bridge**: `(ζJ₀)ᵀ(ζJ₀) = 1` when `J₀ᵀJ₀ = 1` and `ζ² = 1`. -/
theorem canonical_bridge {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (J₀ : Matrix n m ℝ) (ζ : ℝ) (hJ : J₀ᵀ * J₀ = 1) (hζ : ζ ^ 2 = 1) :
    (ζ • J₀)ᵀ * (ζ • J₀) = 1 := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hJ, smul_smul, ← sq, hζ, one_smul]

/-- **Unit source**: `‖ξ u‖² = 1` for a unit vector `u` and `ξ² = 1`. -/
theorem canonical_source {n : Type*} [Fintype n] (u : n → ℝ) (ξ : ℝ) (hu : u ⬝ᵥ u = 1)
    (hξ : ξ ^ 2 = 1) : (ξ • u) ⬝ᵥ (ξ • u) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul]; nlinarith

/-- **Exterior field energy of a uniformly stored charge** (Suppl. Lemma «Exterior fraction of a
spherical storage»): with the Gauss field `Q/(4πκr²)` outside the ball,
`∫_R^∞ (κ/2)E² 4πr² dr = ½ Q²/(4πκR)`. -/
theorem exterior_energy {Q κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    ∫ r in Set.Ioi R, κ / 2 * (Q / (4 * Real.pi * κ * r ^ 2)) ^ 2 * (4 * Real.pi * r ^ 2)
      = 1 / 2 * Q ^ 2 / (4 * Real.pi * κ * R) := by
  open Real MeasureTheory in
  have hpi := pi_pos
  have e : ∀ r ∈ Set.Ioi R, κ / 2 * (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2)
      = Q ^ 2 / (8 * π * κ) * r ^ (-2 : ℝ) := by
    intro r hr
    have hr0 : 0 < r := lt_trans hR hr
    rw [rpow_neg hr0.le, rpow_two]; field_simp; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hR]
  have : R ^ (-2 + 1 : ℝ) = R⁻¹ := by norm_num [rpow_neg_one]
  rw [this]; field_simp; ring

/-- **Affine pencil**: an entry `h₀ + αv` of a Hessian linear in `α` (the pencil `1 + αA_E`) has no
direct second-order term, `d²/dα² (h₀ + αv) = 0`; so `A_N = 0` and every `α²` term of the cavity
comes from the Schur elimination of (N3). -/
theorem pencil_no_quadratic (h₀ v : ℝ) : iteratedDeriv 2 (fun α : ℝ => h₀ + α * v) = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have : deriv (fun α : ℝ => h₀ + α * v) = fun _ => v := by
    funext α; simp
  rw [this]; funext α; simp

/-- **Spin ½ of the spinor module** (Suppl. Cor. «Spin of the nucleonic cavity»): with the Pauli
generators `Sᵢ = σᵢ/2` of the two-component spin lift, `S₁² + S₂² + S₃² = j(j+1)·1` with `j = 1/2`;
the spin lift is the spin-½ representation, its lowest (and only) weight `j = ½`. -/
theorem spinor_casimir :
    let s1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let s2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let s3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    ((1/2 : ℂ) • s1) * ((1/2 : ℂ) • s1) + ((1/2 : ℂ) • s2) * ((1/2 : ℂ) • s2) +
      ((1/2 : ℂ) • s3) * ((1/2 : ℂ) • s3) = ((1/2 : ℂ) * (1/2 + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro s1 s2 s3
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [s1, s2, s3, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

end QEG.PaperIV.CavityN
