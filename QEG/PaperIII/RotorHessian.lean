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

/-- `cos θ ≤ 1 − θ²/2 + θ⁴/24` for every real `θ` (two integrations of `1 − θ²/2 ≤ cos θ`). -/
theorem cos_le_quartic (θ : ℝ) : cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
  -- g(t) = 1 − t²/2 + t⁴/24 − cos t, even, g(0) = 0, g' = −t + t³/6 + sin t, g'' = −1 + t²/2 + cos t ≥ 0
  let g' : ℝ → ℝ := fun t => -t + t ^ 3 / 6 + sin t
  have hg'0 : ∀ t, 0 ≤ t → 0 ≤ g' t := by
    intro t ht
    have hmono : MonotoneOn g' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x _ => ?_
      have : deriv g' x = -1 + x ^ 2 / 2 + cos x := by
        have h := (((hasDerivAt_id x).neg).add ((hasDerivAt_pow 3 x).div_const 6)).add (hasDerivAt_sin x)
        have h' : HasDerivAt g' (-1 + x ^ 2 / 2 + cos x) x := h.congr_deriv (by push_cast; ring)
        exact h'.deriv
      rw [this]; linarith [one_sub_sq_div_two_le_cos (x := x)]
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simpa [g'] using this
  let g : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hg : ∀ t, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have hmono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun x hx => ?_
      have : deriv g x = g' x := by
        have h := ((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 x).div_const 24)).sub
          (hasDerivAt_cos x)
        have h' : HasDerivAt g (g' x) x := h.congr_deriv (by simp only [g']; push_cast; ring)
        exact h'.deriv
      rw [this]; exact hg'0 x (le_of_lt (by simpa using hx))
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    simpa [g] using this
  rcases le_total 0 θ with h | h
  · have := hg θ h; simp only [g] at this; linarith
  · have := hg (-θ) (by linarith); simp only [g, cos_neg] at this; nlinarith [this]

/-- **The bound of the potential** (S10.1): if `|θ_p| ≤ δ`, then `|U_rot − U₂| ≤ (δ²/12) U₂` with
`U_rot = Σ(1 − cos θ_p)`, `U₂ = Σ θ_p²/2` (the factor `g⁻²` is common). -/
theorem rotor_potential_bound {m : Type*} [Fintype m] (θ : m → ℝ) {δ : ℝ} (hθ : ∀ p, |θ p| ≤ δ) :
    |∑ p, (1 - cos (θ p)) - ∑ p, θ p ^ 2 / 2| ≤ δ ^ 2 / 12 * ∑ p, θ p ^ 2 / 2 := by
  have hp : ∀ p, 0 ≤ θ p ^ 2 / 2 - (1 - cos (θ p)) ∧ θ p ^ 2 / 2 - (1 - cos (θ p)) ≤ δ ^ 2 / 12 * (θ p ^ 2 / 2) :=
    fun p => by
      have h1 := one_sub_sq_div_two_le_cos (x := θ p)
      have h2 := cos_le_quartic (θ p)
      have h3 : θ p ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 (hθ p)).1 (abs_le.1 (hθ p)).2
      refine ⟨by linarith, ?_⟩
      have : θ p ^ 4 / 24 ≤ δ ^ 2 / 12 * (θ p ^ 2 / 2) := by nlinarith [sq_nonneg (θ p)]
      linarith
  rw [show ∑ p, (1 - cos (θ p)) - ∑ p, θ p ^ 2 / 2 = -∑ p, (θ p ^ 2 / 2 - (1 - cos (θ p))) by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun p _ => by ring, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun p _ => (hp p).1), Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => (hp p).2

end QEG.PaperIII
