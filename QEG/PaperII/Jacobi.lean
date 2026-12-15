module

public import Mathlib

@[expose] public section

/-!
# Derivatives of the determinant and of the inverse along a line

For an invertible real matrix `g` and a direction `δ`:

* `hasDerivAt_det_line` (**Jacobi's formula**):
  `d/ds det (g + s δ) |₀ = det g · tr (g⁻¹ δ)`;
* `hasDerivAt_inv_line`: `d/ds (g + s δ)⁻¹ |₀ = -g⁻¹ δ g⁻¹`, entry by entry.

These are the two facts used in the metric variation of a carrier action.
-/

namespace QEG.PaperII

open Matrix Filter Topology Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A function of the form `a + s b + s² R(s)`, with `R` continuous at `0`, has derivative
`b` at `0`. -/
theorem hasDerivAt_of_second_order (F R : ℝ → ℝ) (a b : ℝ) (hR : ContinuousAt R 0)
    (hF : ∀ᶠ s in 𝓝 (0 : ℝ), F s = a + s * b + s ^ 2 * R s) : HasDerivAt F b 0 := by
  have hF0 : F 0 = a := by
    have := hF.self_of_nhds; simpa using this
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun s : ℝ => b + s * R s) (𝓝[≠] 0) (𝓝 b) := by
    have h1 : Tendsto (fun s : ℝ => s * R s) (𝓝 0) (𝓝 (0 * R 0)) :=
      tendsto_id.mul hR.tendsto
    rw [zero_mul] at h1
    have h2 := (tendsto_const_nhds (x := b)).add h1
    rw [add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hF' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), F s = a + s * b + s ^ 2 * R s :=
    nhdsWithin_le_nhds hF
  filter_upwards [hF', self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, hs, hF0]
  have : s ≠ 0 := hs0
  field_simp
  ring

/-- **Jacobi's formula** along a line through an invertible matrix. -/
theorem hasDerivAt_det_line (g δ : Matrix n n ℝ) (hg : IsUnit g.det) :
    HasDerivAt (fun s : ℝ => (g + s • δ).det) (g.det * trace (g⁻¹ * δ)) 0 := by
  set A := g⁻¹ * δ
  set p := (det (1 + (X : ℝ[X]) • A.map C)).divX.divX
  have hfac : ∀ s : ℝ, (g + s • δ).det = g.det * (1 + trace A * s + p.eval s * s ^ 2) := by
    intro s
    have : g + s • δ = g * (1 + s • A) := by
      simp only [A, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv g hg, Matrix.one_mul]
    rw [this, det_mul, det_one_add_smul]
  apply hasDerivAt_of_second_order _ (fun s => g.det * p.eval s) g.det _
    ((continuous_const.mul p.continuous).continuousAt)
  filter_upwards with s
  rw [hfac]; ring

/-- The inverse along a line through an invertible matrix, to second order. -/
theorem inv_line_expansion (g δ : Matrix n n ℝ) (hg : IsUnit g.det) (s : ℝ)
    (hs : IsUnit (1 + s • (g⁻¹ * δ)).det) :
    (g + s • δ)⁻¹ = g⁻¹ - s • (g⁻¹ * δ * g⁻¹) +
      s ^ 2 • ((g⁻¹ * δ) * (g⁻¹ * δ) * (1 + s • (g⁻¹ * δ))⁻¹ * g⁻¹) := by
  set A := g⁻¹ * δ with hA
  have hfac : g + s • δ = g * (1 + s • A) := by
    simp only [A, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv g hg, Matrix.one_mul]
  have hinv1 : (1 + s • A)⁻¹ = 1 - s • A + s ^ 2 • (A * A * (1 + s • A)⁻¹) := by
    have hcomm : A * (1 + s • A)⁻¹ = (1 + s • A)⁻¹ * A := by
      have hc : A * (1 + s • A) = (1 + s • A) * A := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      calc A * (1 + s • A)⁻¹ = (1 + s • A)⁻¹ * (1 + s • A) * A * (1 + s • A)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hs, Matrix.one_mul]
        _ = (1 + s • A)⁻¹ * (A * (1 + s • A)) * (1 + s • A)⁻¹ := by
            rw [hc]; simp only [Matrix.mul_assoc]
        _ = (1 + s • A)⁻¹ * A := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hs, Matrix.mul_one]
    apply Matrix.inv_eq_right_inv
    have hAA : A * A * (1 + s • A)⁻¹ = (1 + s • A)⁻¹ * (A * A) := by
      rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc]
    have h2 : (1 + s • A) * (A * A * (1 + s • A)⁻¹) = A * A := by
      rw [hAA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hs, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.mul_smul, h2]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sq]
    module
  rw [hfac, Matrix.mul_inv_rev]
  conv_lhs => rw [hinv1]
  simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **The derivative of the inverse along a line.** -/
theorem hasDerivAt_inv_line (g δ : Matrix n n ℝ) (hg : IsUnit g.det) (i j : n) :
    HasDerivAt (fun s : ℝ => (g + s • δ)⁻¹ i j) (-(g⁻¹ * δ * g⁻¹) i j) 0 := by
  set A := g⁻¹ * δ
  have hcont : ContinuousAt (fun s : ℝ => (1 + s • A)⁻¹) 0 := by
    have hdet : (1 + (0 : ℝ) • A).det ≠ 0 := by simp
    have h1 := continuousAt_matrix_inv (1 + (0 : ℝ) • A) (by
      simpa [Ring.inverse_one] using (continuousAt_id : ContinuousAt (fun x : ℝ => x) 1).inv₀
        one_ne_zero)
    have h2 : ContinuousAt (fun s : ℝ => 1 + s • A) 0 := by fun_prop
    exact ContinuousAt.comp_of_eq h1 h2 rfl
  have hR : ContinuousAt (fun s : ℝ => (A * A * (1 + s • A)⁻¹ * g⁻¹) i j) 0 := by
    have : ContinuousAt (fun s : ℝ => A * A * (1 + s • A)⁻¹ * g⁻¹) 0 :=
      (continuousAt_const.mul hcont).mul continuousAt_const
    exact (continuous_apply_apply i j).continuousAt.comp this
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), IsUnit (1 + s • A).det := by
    have hc : ContinuousAt (fun s : ℝ => (1 + s • A).det) 0 :=
      (Continuous.matrix_det (by fun_prop)).continuousAt
    have h0 : (1 + (0 : ℝ) • A).det ≠ 0 := by simp
    filter_upwards [hc.eventually_ne h0] with s hs
    exact Ne.isUnit hs
  apply hasDerivAt_of_second_order _ _ (g⁻¹ i j) _ hR
  filter_upwards [hev] with s hs
  rw [inv_line_expansion g δ hg s hs]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, A]
  ring

end QEG.PaperII
