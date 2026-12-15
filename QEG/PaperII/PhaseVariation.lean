module

public import QEG.PaperII.Jacobi

@[expose] public section

/-!
# Paper II, Section 6: the metric variation of the minimal phase action

For an invertible symmetric carrier metric `g`, a symmetric variation `δ` and an
antisymmetric phase curvature `f`, write `Φ(gi) = g^{μα} g^{νβ} f_{μν} f_{αβ}` and
`Q = g⁻¹ f g⁻¹ f g⁻¹`. Then

* `hasDerivAt_ffInv`: `d/ds Φ((g + sδ)⁻¹) |₀ = 2 tr(δ Q)`;
* `hasDerivAt_sqrt_det`: `d/ds √|det (g + sδ)| |₀ = ½ √|det g| tr(g⁻¹ δ)`;
* `phase_metric_variation`: the density `-(Z/4) Φ √|det|` of the minimal phase action
  varies by `-(Z/2) √|det g| (tr(δ Q) + ¼ Φ tr(g⁻¹ δ))`, i.e. by
  `-(1/2c) T^{ρσ} δ_{ρσ} √|det g|` with `T = cZ (Q + ¼ Φ g⁻¹)`, whose lowered form is the
  Hilbert source `cZ (f g⁻¹ f + ¼ Φ g)` of `PhaseStress`.
-/

namespace QEG.PaperII

open Matrix Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Φ(gi) = gi^{μα} gi^{νβ} f_{μν} f_{αβ}`. -/
def ffG (gi f : Matrix n n ℝ) : ℝ := ∑ μ, ∑ ν, ∑ α, ∑ β, gi μ α * gi ν β * f μ ν * f α β

theorem sum4_trace (X Y f : Matrix n n ℝ) :
    ∑ μ, ∑ ν, ∑ α, ∑ β, X μ α * Y ν β * f μ ν * f α β = trace (X * (f * Y * fᵀ)ᵀ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- **Variation of the phase invariant.** -/
theorem hasDerivAt_ffInv (g δ f : Matrix n n ℝ) (hg : IsUnit g.det) (hgs : gᵀ = g)
    (hδ : δᵀ = δ) (hf : fᵀ = -f) :
    HasDerivAt (fun s : ℝ => ffG (g + s • δ)⁻¹ f)
      (2 * trace (δ * (g⁻¹ * f * g⁻¹ * f * g⁻¹))) 0 := by
  set D := -(g⁻¹ * δ * g⁻¹)
  have h0 : (g + (0 : ℝ) • δ)⁻¹ = g⁻¹ := by simp
  have hterm : ∀ μ ν α β, HasDerivAt
      (fun s : ℝ => (g + s • δ)⁻¹ μ α * (g + s • δ)⁻¹ ν β * f μ ν * f α β)
      ((D μ α * g⁻¹ ν β + g⁻¹ μ α * D ν β) * f μ ν * f α β) 0 := by
    intro μ ν α β
    have h := (((hasDerivAt_inv_line g δ hg μ α).mul (hasDerivAt_inv_line g δ hg ν β)).mul_const
      (f μ ν)).mul_const (f α β)
    simp only [h0] at h
    convert h using 1
    simp [D]
  have hsum : HasDerivAt (fun s : ℝ => ∑ μ, ∑ ν, ∑ α, ∑ β,
      (g + s • δ)⁻¹ μ α * (g + s • δ)⁻¹ ν β * f μ ν * f α β)
      (∑ μ, ∑ ν, ∑ α, ∑ β, (D μ α * g⁻¹ ν β + g⁻¹ μ α * D ν β) * f μ ν * f α β) 0 := by
    apply HasDerivAt.fun_sum; intro μ _
    apply HasDerivAt.fun_sum; intro ν _
    apply HasDerivAt.fun_sum; intro α _
    apply HasDerivAt.fun_sum; intro β _
    exact hterm μ ν α β
  have hval : (∑ μ, ∑ ν, ∑ α, ∑ β, (D μ α * g⁻¹ ν β + g⁻¹ μ α * D ν β) * f μ ν * f α β) =
      2 * trace (δ * (g⁻¹ * f * g⁻¹ * f * g⁻¹)) := by
    have hsplit : (∑ μ, ∑ ν, ∑ α, ∑ β, (D μ α * g⁻¹ ν β + g⁻¹ μ α * D ν β) * f μ ν * f α β) =
        (∑ μ, ∑ ν, ∑ α, ∑ β, D μ α * g⁻¹ ν β * f μ ν * f α β) +
        ∑ μ, ∑ ν, ∑ α, ∑ β, g⁻¹ μ α * D ν β * f μ ν * f α β := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      ring
    rw [hsplit, sum4_trace, sum4_trace]
    have hG0t : (g⁻¹)ᵀ = g⁻¹ := by rw [Matrix.transpose_nonsing_inv, hgs]
    have t1 : trace (D * (f * g⁻¹ * fᵀ)ᵀ) = trace (δ * (g⁻¹ * f * g⁻¹ * f * g⁻¹)) := by
      simp only [D, transpose_mul, transpose_transpose, transpose_neg, hf, hG0t, hδ,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have t2 : trace (g⁻¹ * (f * D * fᵀ)ᵀ) = trace (δ * (g⁻¹ * f * g⁻¹ * f * g⁻¹)) := by
      simp only [D, transpose_mul, transpose_transpose, transpose_neg, hf, hG0t, hδ,
        Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      rw [show g⁻¹ * (f * (g⁻¹ * (δ * (g⁻¹ * f)))) = (g⁻¹ * f * g⁻¹) * (δ * (g⁻¹ * f)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [t1, t2]; ring
  rw [hval] at hsum
  exact hsum

/-- **Variation of the carrier density.** -/
theorem hasDerivAt_sqrt_det (g δ : Matrix n n ℝ) (hg : IsUnit g.det) :
    HasDerivAt (fun s : ℝ => Real.sqrt |(g + s • δ).det|)
      ((1 / 2) * Real.sqrt |g.det| * trace (g⁻¹ * δ)) 0 := by
  have hd := hasDerivAt_det_line g δ hg
  have hne : g.det ≠ 0 := hg.ne_zero
  have h0 : (g + (0 : ℝ) • δ).det = g.det := by simp
  have habs : HasDerivAt (fun s : ℝ => |(g + s • δ).det|)
      ((SignType.sign g.det : ℝ) * (g.det * trace (g⁻¹ * δ))) 0 := by
    have := (hasDerivAt_abs (h0 ▸ hne : (g + (0 : ℝ) • δ).det ≠ 0)).comp 0 hd
    simp only [h0] at this
    exact this
  have hpos : |(g + (0 : ℝ) • δ).det| ≠ 0 := by rw [h0]; exact abs_ne_zero.mpr hne
  have hs := habs.sqrt hpos
  convert hs using 1
  rw [h0]
  have hsq : Real.sqrt |g.det| * Real.sqrt |g.det| = |g.det| :=
    Real.mul_self_sqrt (abs_nonneg _)
  have hsp : 0 < Real.sqrt |g.det| := Real.sqrt_pos.mpr (abs_pos.mpr hne)
  have hsign : (SignType.sign g.det : ℝ) * g.det = |g.det| := by
    rcases lt_or_gt_of_ne hne with h | h
    · simp [sign_neg h, abs_of_neg h]
    · simp [sign_pos h, abs_of_pos h]
  field_simp
  rw [Real.sq_sqrt (abs_nonneg _), ← hsign]
  ring

/-- **The metric variation of the minimal phase action.** -/
theorem phase_metric_variation (Z : ℝ) (g δ f : Matrix n n ℝ) (hg : IsUnit g.det)
    (hgs : gᵀ = g) (hδ : δᵀ = δ) (hf : fᵀ = -f) :
    HasDerivAt (fun s : ℝ => -(Z / 4) * ffG (g + s • δ)⁻¹ f * Real.sqrt |(g + s • δ).det|)
      (-(Z / 2) * Real.sqrt |g.det| * (trace (δ * (g⁻¹ * f * g⁻¹ * f * g⁻¹)) +
        (1 / 4) * ffG g⁻¹ f * trace (g⁻¹ * δ))) 0 := by
  have h := ((hasDerivAt_ffInv g δ f hg hgs hδ hf).const_mul (-(Z / 4))).mul
    (hasDerivAt_sqrt_det g δ hg)
  have h0 : (g + (0 : ℝ) • δ) = g := by simp
  simp only [h0] at h
  convert h using 1
  ring

end QEG.PaperII
