module

public import Mathlib

/-!
# Paper IV: the prescribed-norm shell

Proposition `thm:qegIVglobalnormtangent`, pointwise content:

* `shell_multiplier`: at a covariantly constant constrained stationary field the multiplier is
  `η = 2(c₂ + 2c₄v²)`;
* `potential_second`: the quartic part of the Mexican hat along `Y_* + sh` contributes
  `8c₄⟨Y_*,h⟩²` to the second variation;
* `phase_zero_mode`: the zero modes of `⟨Y_*,h⟩` are exactly the phase rotations `h = iλY_*`.

The tangent space of a regular level set and the constrained Hessian are
`QEG.PaperIV.EnergyReduction.constrained_hessian`.
-/

@[expose] public section

namespace QEG.PaperIV.NormShell
open Complex

/-- **Constrained stationarity at a covariantly constant field** (Prop.
`thm:qegIVglobalnormtangent`(ii)): `(c₂ + 2c₄v² − η/2)Y = 0` with `Y ≠ 0` fixes the multiplier
`η = 2(c₂ + 2c₄v²)`. -/
theorem shell_multiplier {c₂ c₄ v η : ℝ} {Y : ℂ} (hY : Y ≠ 0)
    (hst : ((c₂ + 2 * c₄ * v ^ 2 - η / 2 : ℝ) : ℂ) * Y = 0) : η = 2 * (c₂ + 2 * c₄ * v ^ 2) := by
  rcases mul_eq_zero.mp hst with h | h
  · have := Complex.ofReal_eq_zero.mp h; linarith
  · exact absurd h hY

/-- **Potential part of the second variation**: along `Y_* + sh` the quartic part of the
Mexican hat is `c₄(2s⟨Y_*,h⟩ + s²|h|²)²`, whose second-order coefficient is `8c₄⟨Y_*,h⟩²/2`. -/
theorem potential_second (c₄ a b s : ℝ) :
    c₄ * (2 * s * a + s ^ 2 * b) ^ 2 =
      (8 * c₄ * a ^ 2) / 2 * s ^ 2 + s ^ 3 * (4 * c₄ * a * b + c₄ * b ^ 2 * s) := by
  ring

/-- **Zero modes are the constant phase rotations** (Prop. `thm:qegIVglobalnormtangent`(ii)): at a
point with `Y_* ≠ 0`, `⟨Y_*,h⟩ = Re(Ȳ_*h) = 0` exactly when `h = iλY_*` with `λ` real. -/
theorem phase_zero_mode {Y h : ℂ} (hY : Y ≠ 0) :
    ((starRingEnd ℂ) Y * h).re = 0 ↔ ∃ l : ℝ, h = I * l * Y := by
  constructor
  · intro hre
    refine ⟨((starRingEnd ℂ) Y * h).im / Complex.normSq Y, ?_⟩
    have hn : (Complex.normSq Y : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.mpr hY).ne'
    have hz : (starRingEnd ℂ) Y * h = I * (((starRingEnd ℂ) Y * h).im : ℂ) := by
      apply Complex.ext <;> simp [hre]
    have hh : h = ((starRingEnd ℂ) Y * h) * Y / (Complex.normSq Y : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, mul_comm ((starRingEnd ℂ) Y) h, mul_assoc,
        mul_div_assoc, div_self (by rwa [← Complex.normSq_eq_conj_mul_self]), mul_one]
    calc h = ((starRingEnd ℂ) Y * h) * Y / (Complex.normSq Y : ℂ) := hh
      _ = I * (((starRingEnd ℂ) Y * h).im : ℂ) * Y / (Complex.normSq Y : ℂ) := by rw [← hz]
      _ = _ := by rw [Complex.ofReal_div]; field_simp
  · rintro ⟨l, rfl⟩
    have : (starRingEnd ℂ) Y * (I * l * Y) = I * (l * Complex.normSq Y) := by
      rw [Complex.normSq_eq_conj_mul_self]; push_cast; ring
    rw [this]; simp

end QEG.PaperIV.NormShell
