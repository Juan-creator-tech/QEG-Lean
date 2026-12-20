module

public import Mathlib

/-!
# The second-order generated coefficients (Lemma S-coeff)

On the range of `Q` the fast operator `L = H_f' - E₀` has the gap `Δ`: `⟪L x, x⟫ ≥ Δ ‖x‖²`. Then
`‖x‖ ≤ ‖L x‖/Δ` (`norm_le_of_gap`), the inverse powers obey `‖L^{-m} y‖ ≤ Δ^{-m} ‖y‖`
(`resolvent_pow`), and the coefficient `c^{(j)} = ⟪Q κ_a F_a ψ₀, L^{-2j-1} Q κ_b F_b ψ₀⟫` with
vacuum norms at most `β` obeys `|c^{(j)}| ≤ β² Δ^{-2j-1}` (`coeff_second_order`).
-/

@[expose] public section

namespace QEG.Gravity.CoeffSecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A gap bounds the resolvent.** If `⟪L x, x⟫ ≥ Δ ‖x‖²` with `Δ > 0`, then
`‖x‖ ≤ ‖L x‖ / Δ`. -/
theorem norm_le_of_gap (L : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (x : E) : ‖x‖ ≤ ‖L x‖ / Δ := by
  rw [le_div_iff₀ hΔ]
  rcases eq_or_lt_of_le (norm_nonneg x) with h | h
  · rw [← h]; simp
  · have h1 : Δ * ‖x‖ ^ 2 ≤ ‖L x‖ * ‖x‖ :=
      (hgap x).trans ((real_inner_le_norm _ _))
    nlinarith

/-- **The inverse power of the fast operator** (Lemma S-coeff): if `R` inverts `L` on a subspace
where `⟪L x, x⟫ ≥ Δ ‖x‖²`, then `‖R^m y‖ ≤ Δ^{-m} ‖y‖`. -/
theorem resolvent_pow (L R : E →L[ℝ] E) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (hLR : ∀ y, L (R y) = y) (m : ℕ) (y : E) :
    ‖(R ^ m) y‖ ≤ ‖y‖ / Δ ^ m := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    have h1 := norm_le_of_gap L hΔ hgap (R ((R ^ m) y))
    rw [hLR] at h1
    calc ‖R ((R ^ m) y)‖ ≤ ‖(R ^ m) y‖ / Δ := h1
      _ ≤ (‖y‖ / Δ ^ m) / Δ := by gcongr; exact ih y
      _ = ‖y‖ / Δ ^ (m + 1) := by rw [pow_succ]; field_simp

/-- **The second-order coefficient bound** (Lemma S-coeff): for the coefficient
`c^{(j)} = ⟪u, L^{-2j-1} v⟫` of the imaginary-time expansion, with `u = Q κ_a F_a ψ₀`,
`v = Q κ_b F_b ψ₀` of norm at most `β` and the gap `Δ` of the fast operator on the range of `Q`,
`|c^{(j)}| ≤ β² Δ^{-2j-1}`. -/
theorem coeff_second_order (L R : E →L[ℝ] E) {Δ β : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (hLR : ∀ y, L (R y) = y) (u v : E)
    (hu : ‖u‖ ≤ β) (hv : ‖v‖ ≤ β) (j : ℕ) :
    |inner ℝ u ((R ^ (2 * j + 1)) v)| ≤ β ^ 2 / Δ ^ (2 * j + 1) := by
  have hβ : 0 ≤ β := (norm_nonneg u).trans hu
  calc |inner ℝ u ((R ^ (2 * j + 1)) v)| ≤ ‖u‖ * ‖(R ^ (2 * j + 1)) v‖ := abs_real_inner_le_norm _ _
    _ ≤ β * (β / Δ ^ (2 * j + 1)) := by
        gcongr
        exact (resolvent_pow L R hΔ hgap hLR _ v).trans (by gcongr)
    _ = β ^ 2 / Δ ^ (2 * j + 1) := by ring

end QEG.Gravity.CoeffSecondOrder
