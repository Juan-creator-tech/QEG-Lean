module

public import Mathlib

/-!
# Paper III, Supplementary Theorem S10.1: exact vacuum Hessian of the compact Wilson rotor

For `U(a) = g⁻² Σ_p (1 − cos θ_p)`, `θ = d₁a`, the second variation along `v` is `g⁻² Σ_p cos θ_p (d₁v)_p²`
(`rotor_second_variation`), that is `D²U(a) = g⁻² d₁ᵀ diag(cos θ) d₁`, and `D²U(0) = g⁻² d₁ᵀd₁`; if `|θ_p| ≤ δ`
the relative deviation is at most `δ²/2` (`rotor_hessian_bound`).
-/

@[expose] public section

open Matrix Real

namespace QEG.PaperIII

theorem rotor_second_variation {m n : Type*} [Fintype m] [Fintype n] (g2 : ℝ) (d : Matrix m n ℝ) (a v : n → ℝ) :
    HasDerivAt (deriv fun t : ℝ => g2⁻¹ * ∑ p, (1 - cos ((d *ᵥ (a + t • v)) p)))
      (g2⁻¹ * ∑ p, cos ((d *ᵥ a) p) * ((d *ᵥ v) p) ^ 2) 0 := by
  have e : ∀ t : ℝ, ∀ p, (d *ᵥ (a + t • v)) p = (d *ᵥ a) p + t * (d *ᵥ v) p := fun t p => by
    simp [mulVec_add, mulVec_smul]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g2⁻¹ * ∑ p, (1 - cos ((d *ᵥ (a + t • v)) p)))
      (g2⁻¹ * ∑ p, sin ((d *ᵥ a) p + t * (d *ᵥ v) p) * (d *ᵥ v) p) t := fun t => by
    simp_rw [e]
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p _ => ?_)
    have := ((((hasDerivAt_id t).mul_const ((d *ᵥ v) p)).const_add ((d *ᵥ a) p)).cos).const_sub 1
    simpa using this
  have hd : (deriv fun t : ℝ => g2⁻¹ * ∑ p, (1 - cos ((d *ᵥ (a + t • v)) p))) =
      fun t => g2⁻¹ * ∑ p, sin ((d *ᵥ a) p + t * (d *ᵥ v) p) * (d *ᵥ v) p := funext fun t => (h1 t).deriv
  rw [hd]
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p _ => ?_)
  have := ((((hasDerivAt_id (0 : ℝ)).mul_const ((d *ᵥ v) p)).const_add ((d *ᵥ a) p)).sin).mul_const ((d *ᵥ v) p)
  convert this using 1 <;> simp; ring

theorem rotor_hessian_bound {m : Type*} [Fintype m] (θ w : m → ℝ) {δ : ℝ} (hθ : ∀ p, |θ p| ≤ δ) :
    |∑ p, (cos (θ p) - 1) * w p ^ 2| ≤ δ ^ 2 / 2 * ∑ p, w p ^ 2 := by
  calc |∑ p, (cos (θ p) - 1) * w p ^ 2| ≤ ∑ p, |(cos (θ p) - 1) * w p ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p, δ ^ 2 / 2 * w p ^ 2 := Finset.sum_le_sum fun p _ => by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (w p))]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have h1 := one_sub_sq_div_two_le_cos (x := θ p)
        have h2 := cos_le_one (θ p)
        have h3 : θ p ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 (hθ p)).1 (abs_le.1 (hθ p)).2
        rw [abs_of_nonpos (by linarith)]; linarith
    _ = δ ^ 2 / 2 * ∑ p, w p ^ 2 := by rw [Finset.mul_sum]

end QEG.PaperIII
