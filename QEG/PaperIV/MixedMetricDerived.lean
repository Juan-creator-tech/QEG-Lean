module

public import Mathlib
public import QEG.PaperIV.MixedMetric
public import QEG.PaperII.Jacobi

/-!
# Paper IV: variation of the inverse metric and Jacobi's formula, proved

Prop. `prop:qegIVR0MixedMetric`: the two standard inputs of `raise_deriv` are derived.

Jacobi's formula `d/dt det(G + th)|₀ = det G · tr(G⁻¹h)` and the variation
`d/dt (G + th)⁻¹|₀ = -G⁻¹ h G⁻¹` are `QEG.PaperII.hasDerivAt_det_line` and
`QEG.PaperII.hasDerivAt_inv_line`.

* `raise_deriv_metric`: `raise_deriv` with that variation discharged.
* `volume_variation`: `δμ_G = ½ tr_G(h) μ_G` for `μ_G = √|det G|`.
-/

@[expose] public section

open Matrix Polynomial

namespace QEG.PaperIV.MixedMetric

/-- **Variation of the raised field strength, without assumed data**: for an invertible metric `G`
and the metric path `G + th`, the variation of `f^♯ = G⁻¹ f G⁻¹` (`raise_deriv`) holds with
`δ(G⁻¹) = -G⁻¹ h G⁻¹` derived (`PaperII.hasDerivAt_inv_line`). -/
theorem raise_deriv_metric (G h F : M4) (hG : IsUnit G.det) (μ ν : Fin 4) :
    HasDerivAt (fun t : ℝ => raise (G + t • h)⁻¹ F μ ν)
      ((-(G⁻¹ * h) * raise G⁻¹ F - raise G⁻¹ F * (h * G⁻¹)) μ ν) 0 := by
  have := raise_deriv (fun t : ℝ => (G + t • h)⁻¹) F h (fun i j => by
    simpa using QEG.PaperII.hasDerivAt_inv_line G h hG i j) μ ν
  simp only [zero_smul, add_zero] at this
  convert this using 1

/-- **Jacobi's formula for the volume element**: for `det G ≠ 0`,
`d/dt √|det(G + th)||₀ = ½ tr(G⁻¹h) √|det G|`, i.e. `δμ_G = ½ tr_G(h) μ_G`. -/
theorem volume_variation {n : Type*} [Fintype n] [DecidableEq n] (G h : Matrix n n ℝ)
    (hG : G.det ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.sqrt |det (G + t • h)|)
      (1 / 2 * trace (G⁻¹ * h) * Real.sqrt |det G|) 0 := by
  have hd := QEG.PaperII.hasDerivAt_det_line G h (isUnit_iff_ne_zero.mpr hG)
  have h0 : det (G + (0:ℝ) • h) = det G := by simp
  have ha : HasDerivAt (fun t : ℝ => |det (G + t • h)|)
      ((SignType.sign (det G) : ℝ) * (det G * trace (G⁻¹ * h))) 0 := by
    have := (hasDerivAt_abs (x := det (G + (0:ℝ) • h)) (by rw [h0]; exact hG)).comp (0:ℝ) hd
    rw [h0] at this
    exact this
  have hpos : 0 < |det G| := abs_pos.mpr hG
  have hs := ha.sqrt (by simp [hpos.ne'])
  convert hs using 1
  simp only [zero_smul, add_zero]
  have hsg : (SignType.sign (det G) : ℝ) * det G = |det G| := by
    rcases lt_or_gt_of_ne hG with hl | hl
    · simp [sign_neg hl, abs_of_neg hl]
    · simp [sign_pos hl, abs_of_pos hl]
  have hsq : Real.sqrt |det G| ^ 2 = |det G| := Real.sq_sqrt hpos.le
  have hsq0 : 0 < Real.sqrt |det G| := Real.sqrt_pos.mpr hpos
  rw [← mul_assoc, hsg]
  field_simp
  rw [hsq]

end QEG.PaperIV.MixedMetric
