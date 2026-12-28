module

public import Mathlib

/-!
# Paper II, long version: Corollary 14.2 (representation independence), neutral

A zero-free invertible form factor `F` multiplying the reduced response `K` changes neither its
kernel (the physical projector) nor the order of its zero at the pole: `ker (F K) = ker K`
(`form_factor_kernel`), and for scalar responses `F(s)·K(s)` with `F(0) ≠ 0` and `K(0) = 0` the
derivative at the pole is `F(0)·K'(0)`, so a simple pole of `K⁻¹` stays simple with residue
rescaled by `F(0)⁻¹` (`form_factor_simple_pole`).
-/

@[expose] public section

namespace QEG.PaperII.LongN

open Matrix

/-- **Kernel invariance** under an invertible form factor. -/
theorem form_factor_kernel {n : Type*} [Fintype n] [DecidableEq n] (F K : Matrix n n ℝ)
    (hF : IsUnit F.det) (v : n → ℝ) : (F * K) *ᵥ v = 0 ↔ K *ᵥ v = 0 := by
  constructor
  · intro h
    have hFi : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F hF
    have : K *ᵥ v = F⁻¹ *ᵥ ((F * K) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hFi, Matrix.one_mul]
    rw [this, h, Matrix.mulVec_zero]
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- **Simple pole kept**: a form factor zero-free at the pole keeps a simple zero of the response
simple, with derivative `F(0)·K'(0)`. -/
theorem form_factor_simple_pole {F K : ℝ → ℝ} {f k : ℝ} (hF : HasDerivAt F f 0) {F0 : ℝ}
    (hF0 : F 0 = F0) (hK : HasDerivAt K k 0) (hK0 : K 0 = 0) :
    HasDerivAt (fun s => F s * K s) (F0 * k) 0 ∧ (F0 ≠ 0 → k ≠ 0 → F0 * k ≠ 0) := by
  refine ⟨?_, fun h1 h2 => mul_ne_zero h1 h2⟩
  have h := hF.mul hK
  rw [hF0, hK0, mul_zero, zero_add] at h
  exact h

end QEG.PaperII.LongN
