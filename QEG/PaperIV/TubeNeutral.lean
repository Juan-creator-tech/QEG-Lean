module

public import Mathlib

/-!
# Paper IV, Theorem 8.4: neutral copies of the tube-energy bounds

Copies of `tube_bounds` (`Partials4`) and `comparison_energy`, `tube_bounds_derived`
(`HypothesisClosure`), whose import closures reach the old layer.
-/

@[expose] public section

namespace QEG.PaperIV.TubeNeutral

/-- **Linear upper bound** from a comparison configuration of energy `𝒯_n L + C`. -/
theorem tube_bounds {T C : ℝ} (Etube Ecmp : ℝ → ℝ) (hlow : ∀ L, T * L ≤ Etube L)
    (hmin : ∀ L, Etube L ≤ Ecmp L) (hcmp : ∀ L, Ecmp L = T * L + C) :
    ∀ L, T * L ≤ Etube L ∧ Etube L ≤ T * L + C := fun L =>
  ⟨hlow L, (hmin L).trans (hcmp L).le⟩

/-- **Energy of the comparison configuration**: product vortex on `[0, L]` plus a translated
end cap: `𝒯_n L + (C₀ + ∫ ec)`. -/
theorem comparison_energy (T C0 L : ℝ) (ec : ℝ → ℝ) (dens : ℝ → ℝ)
    (hdens : ∀ z ∈ Set.uIcc 0 L, dens z = T) :
    (∫ z in (0)..L, dens z) + C0 + ∫ z, ec (z - L) = T * L + (C0 + ∫ z, ec z) := by
  rw [intervalIntegral.integral_congr (g := fun _ => T) (fun z hz => hdens z hz),
    intervalIntegral.integral_const, MeasureTheory.integral_sub_right_eq_self, smul_eq_mul]
  ring

/-- **Tube bounds without an assumed comparison energy**. -/
theorem tube_bounds_derived (T C0 : ℝ) (ec : ℝ → ℝ) (dens : ℝ → ℝ → ℝ) (Etube : ℝ → ℝ)
    (hdens : ∀ L, ∀ z ∈ Set.uIcc 0 L, dens L z = T) (hlow : ∀ L, T * L ≤ Etube L)
    (hmin : ∀ L, Etube L ≤ (∫ z in (0)..L, dens L z) + C0 + ∫ z, ec (z - L)) :
    ∀ L, T * L ≤ Etube L ∧ Etube L ≤ T * L + (C0 + ∫ z, ec z) :=
  tube_bounds Etube _ hlow hmin (fun L => comparison_energy T C0 L ec (dens L) (hdens L))

end QEG.PaperIV.TubeNeutral
