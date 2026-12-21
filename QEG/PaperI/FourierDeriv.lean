module

public import Mathlib

/-!
# Fourier multiplier of a directional derivative

`fourier_dir_deriv`: for a compactly supported `C¹` field `ζ`, `𝓕(∂_e ζ)(k) = 2πi ⟪e, k⟫ 𝓕ζ(k)`.
Building block for the symbol of the infinitesimal relabelling `2∂_(μ ξ_ν)`.
-/

@[expose] public section

namespace QEG.PaperI.Symbol
open scoped FourierTransform RealInnerProductSpace
open Real
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem fourier_dir_deriv (ζ : V → E) (hζ : ContDiff ℝ 1 ζ) (hc : HasCompactSupport ζ) (e : V) (k : V) :
    𝓕 (fun x => fderiv ℝ ζ x e) k = (2 * Real.pi * Complex.I * (⟪e, k⟫ : ℂ)) • 𝓕 ζ k := by
  have hint : MeasureTheory.Integrable ζ := hζ.continuous.integrable_of_hasCompactSupport hc
  have hd : Differentiable ℝ ζ := hζ.differentiable one_ne_zero
  have hint' : MeasureTheory.Integrable (fderiv ℝ ζ) :=
    (hζ.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  rw [← Real.fourier_continuousLinearMap_apply hint', Real.fourier_fderiv hint hd hint']
  simp only [VectorFourier.fourierSMulRight_apply, ContinuousLinearMap.neg_apply, innerSL_apply_apply]
  rw [real_inner_comm, ← Complex.coe_smul, smul_smul]
  congr 1
  rw [innerSL_apply_apply]
  push_cast
  ring

end QEG.PaperI.Symbol
