module

public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Theorem 7.20: two exact statements beside the master formula

* `bubbleR_zero`: `R(0) = 1`, so the rank-one-free moment at zero load is `q(0) = 1 + 86/9 = 95/9`.
* `alphaInv_sensitivity`: `∂/∂q [z⁻¹ − 1 + 2z/(1 + zq)] = −2z²/(1 + zq)²`.
-/

@[expose] public section

open QEG.Unification.Chain

namespace QEG.PaperIII

theorem bubbleR_zero : bubbleR 0 = 1 ∧ 1 + 86 / 9 * bubbleR 0 = 95 / 9 := by
  have h : bubbleR 0 = 1 := by
    unfold bubbleR
    have h2 : (0 : ℝ) < √2 := by positivity
    have h3 : (0 : ℝ) < √3 := by positivity
    rw [div_eq_one_iff_eq (by positivity)]
    simp only [sub_zero]
    field_simp
    ring
  exact ⟨h, by rw [h]; norm_num⟩

theorem alphaInv_sensitivity (z q : ℝ) (hq : 1 + z * q ≠ 0) :
    HasDerivAt (fun q : ℝ => z⁻¹ - 1 + 2 * z / (1 + z * q)) (-(2 * z ^ 2) / (1 + z * q) ^ 2) q := by
  have h := ((hasDerivAt_id q).const_mul z).const_add 1
  have h2 := (h.inv (by simpa using hq)).const_mul (2 * z)
  have h3 := h2.const_add (z⁻¹ - 1)
  convert h3 using 1
  · funext x; simp [div_eq_mul_inv]
  · simp; field_simp

end QEG.PaperIII
