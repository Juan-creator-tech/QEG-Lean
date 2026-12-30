module

public import Mathlib
public import QEG.PaperIV.LiteralPotential

/-!
# Paper V, Supp. Prop. S3.2: unit comparison weights (neutral)

Neutral replacement of `PaperV/UnitWeights` (which imports `PaperIV.LiteralCarrier`, on the old
`Principle.SelectedInstances` layer), resting on `PaperIV/LiteralPotential` (Paper IV rows 2037, 2142).

* `kappa_unit`: a relative quartic shear weight `κ` gives the source ray `(9, 6κ, κ²)`; the ray of the
  record (Paper IV Prop. 3.8, `source_quartic_ray`) is `(9, 6, 1)`, so `κ_V = 1`.
* `trace_weight`: the regulator shifts force `c₂ = ν/2` (`regulator_weight`), the cell value is
  `ρ_vac/2` per unit volume (`cell_weight`): `a = 2c₂/ρ_vac = 1`.
* `record_shear_weight`: the record form shifts trace and shear by `6c₂`, `2c₂`, the shape of `Q₂`
  (`record_form_shifts`): `b_rec = a_rec = 1`.
* `carrier_shear_weight`: an on-site form `aI₁² + bI₂` with massless TT plane has `b = 0`
  (`shear_weight_zero`): `(a, b)_car = (1, 0)`.
* `volume_term_second`, `record_ne_volume`: the vacuum density `ρe^{I₁/2}` has quadratic trace
  coefficient `ρ/8` and no shear part, the record `ρ/2`: two different coefficients.
-/

@[expose] public section

open QEG.PaperIV

namespace QEG.PaperVN.UnitWeightsN

/-- **`κ_V = 1`**: `(3τ² + κs)² = 9τ⁴ + 6κτ²s + κ²s²` equals the record ray `(9, 6, 1)` for all
`τ, s` exactly when `κ = 1`. -/
theorem kappa_unit (κ : ℝ) :
    (∀ τ s : ℝ, (3 * τ ^ 2 + κ * s) ^ 2 = 9 * τ ^ 4 + 6 * τ ^ 2 * s + s ^ 2) ↔ κ = 1 := by
  constructor
  · intro h
    have h1 := h 1 1; have h2 := h 0 1
    nlinarith [h1, h2]
  · rintro rfl τ s; ring

/-- **The trace weight `a = 1`**: one coefficient matching the shell shifts `(3ν, ν)` is `c₂ = ν/2`, and
at the cell value `ν = ρℓ³/E_*` the weight per unit volume is `ρ/2`, i.e. `2c₂ = ρ_vac` per volume. -/
theorem trace_weight (ρ ℓ Es c₂ : ℝ) (hℓ : 0 < ℓ) (hE : 0 < Es)
    (h6 : 6 * c₂ = 3 * (ρ * ℓ ^ 3 / Es)) (h2 : 2 * c₂ = ρ * ℓ ^ 3 / Es) :
    2 * (c₂ * Es / ℓ ^ 3) = ρ := by
  have hc := (QEG.PaperIV.LiteralPotential.regulator_weight (ρ * ℓ ^ 3 / Es) c₂).1 ⟨h6, h2⟩
  have := QEG.PaperIV.LiteralPotential.cell_weight ρ ℓ Es c₂ hℓ hE hc
  linarith

/-- **`b_rec = a_rec`**: the record form shifts the squared trace and shear frequencies by `6c₂` and
`2c₂`, in the ratio `3 : 1` of `Q₂ = 3τ² + s²` itself. -/
theorem record_shear_weight (c₂ τ s : ℝ) :
    deriv (fun t : ℝ => deriv (fun u : ℝ => c₂ * (3 * u ^ 2 + s ^ 2)) t) τ = 3 *
      deriv (fun t : ℝ => deriv (fun u : ℝ => c₂ * (3 * τ ^ 2 + u ^ 2)) t) s := by
  obtain ⟨-, h1, h2⟩ := QEG.PaperIV.LiteralPotential.record_form_shifts c₂ τ s
  rw [h1, h2]; ring

/-- **`b_car = 0`**: the massless TT plane forces the on-site shear weight of the carrier to vanish. -/
theorem carrier_shear_weight (a b : ℝ)
    (hTT : a * inv1 (Matrix.diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 +
      b * inv2 (Matrix.diagonal ![1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ) = 0) : b = 0 :=
  QEG.PaperIV.LiteralPotential.shear_weight_zero a b hTT

/-- **The vacuum density in the exponential chart**: `ρ/2 · e^{x/2}` has derivative `ρ/4` at `0`, so
`ρe^{I₁/2}` has quadratic trace coefficient `ρ/8`. -/
theorem volume_term_second (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => ρ * (1 / 2) * Real.exp (x / 2)) (ρ / 4) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).exp.const_mul (ρ * (1 / 2))
  convert h using 1
  · simp
  · simp; ring

theorem record_ne_volume {ρ : ℝ} (hρ : 0 < ρ) : ρ / 8 ≠ ρ / 2 := by
  intro h; linarith

end QEG.PaperVN.UnitWeightsN
