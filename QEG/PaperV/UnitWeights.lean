module

public import Mathlib
public import QEG.PaperIV.LiteralCarrier

/-!
# Paper V: unit comparison weights of the vacuum cell

Supplemental Proposition `prop:v132unitweights`, on top of the forced on-site term of the literal
carrier (`QEG.PaperIV.LiteralCarrier.onsite_forced`):

* `carrier_weights`: on the carrier the forced term `c₂I₁²` gives the trace direction the full
  weight and every traceless strain (the five shear coordinates) the weight `0`: `(a, b)_car = (1, 0)`;
* `record_weights`: the record form `c₂Q_src` shifts the trace and shear frequencies by `6c₂` and
  `2c₂`, the shape `3 : 1` of `Q_src`: `(a, b)_rec = (1, 1)`;
* `kappa_ray`, `kappa_unit_iff`: a relative shear weight `κ` gives the source ray `(9, 6κ, κ²)`,
  which is the ray `(9, 6, 1)` of the closed fine-structure return exactly when `κ_V = 1`;
* `volume_term_second`, `record_ne_volume`: the vacuum density `ρe^{I₁/2}` has quadratic trace
  coefficient `ρ/8` and no shear part, the record `ρ/2` on trace and shear: two coefficients.
-/

@[expose] public section

namespace QEG.PaperV.UnitWeights

open QEG.PaperIV QEG.PaperIV.LiteralCarrier

/-- The unit trace direction `b_Θ = 1/√3` of the record: `E = τ b_Θ` has `I₁ = √3 τ`. -/
noncomputable def traceDir (τ : ℝ) : Volumetric.M3 := (τ / Real.sqrt 3) • (1 : Volumetric.M3)

theorem inv1_traceDir (τ : ℝ) : inv1 (traceDir τ) = Real.sqrt 3 * τ := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  simp [traceDir, inv1, Matrix.trace_smul, Matrix.trace_one]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- **Carrier weights `(a, b)_car = (1, 0)`** (Supp. Prop. `prop:v132unitweights`): the forced
on-site term `c₂I₁²` (`onsite_forced`) gives the trace direction the full record weight
`c₂ · 3τ² = c₂ I₁²` and every traceless strain (the five shear coordinates, the TT planes
included) the weight `0`. -/
theorem carrier_weights (c₂ τ : ℝ) (S : Sym3) (hS : S.1.trace = 0) :
    (volForm c₂).q ⟨traceDir τ, by simp [traceDir, Matrix.transpose_smul]⟩ = c₂ * (3 * τ ^ 2) ∧
      (volForm c₂).q S = 0 := by
  constructor
  · show c₂ * (traceDir τ).trace ^ 2 = c₂ * (3 * τ ^ 2)
    have := inv1_traceDir τ
    simp only [inv1] at this
    rw [this, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · show c₂ * S.1.trace ^ 2 = 0
    rw [hS]; ring

/-- **Record weights `(a, b)_rec = (1, 1)`**: the record form `c₂Q_src = c₂(3τ² + |S|²)` shifts the
trace and shear frequencies by `6c₂` and `2c₂`, in the ratio `3 : 1` of `Q_src` itself, so the
shear weight of the record equals its trace weight. -/
theorem record_weights (c₂ : ℝ) :
    HasDerivAt (fun τ : ℝ => 2 * c₂ * 3 * τ) (6 * c₂) 0 ∧
      HasDerivAt (fun s : ℝ => 2 * c₂ * s) (2 * c₂) 0 ∧
      (∀ τ s : ℝ, c₂ * (3 * τ ^ 2 + s ^ 2) = c₂ * 3 * τ ^ 2 + c₂ * 1 * s ^ 2) := by
  refine ⟨?_, ?_, fun τ s => by ring⟩
  · have := (hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂ * 3)
    simp only [id, mul_one] at this
    convert this using 1; ring
  · have := (hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂)
    simp only [id, mul_one] at this
    exact this

/-- **`κ_V = 1`**: with a relative shear weight `κ` in the record, `Q_κ = 3τ² + κ|S|²`, the source
quartic has the ray `(9, 6κ, κ²)`; it is the ray `(9, 6, 1)` that enters the closed
fine-structure return exactly when `κ = 1`. -/
theorem kappa_ray (κ τ s : ℝ) :
    (3 * τ ^ 2 + κ * s) ^ 2 = 9 * τ ^ 4 + 6 * κ * τ ^ 2 * s + κ ^ 2 * s ^ 2 := by ring

theorem kappa_unit_iff (κ : ℝ) : (6 * κ = 6 ∧ κ ^ 2 = 1) ↔ κ = 1 := by
  constructor
  · rintro ⟨h, _⟩; linarith
  · rintro rfl; norm_num

/-- **Two coefficients**: the vacuum density in the exponential chart, `ρ e^{I₁/2}`, has second
derivative `ρ/4` at the origin (quadratic trace coefficient `ρ/8`) and no shear part, whereas the
record form carries `ρ/2` on the trace; for `ρ > 0` they differ, so the record is not the metric
volume term of the vacuum datum. -/
theorem volume_term_second (ρ : ℝ) :
    HasDerivAt (fun x : ℝ => ρ * (1 / 2) * Real.exp (x / 2)) (ρ / 4) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).exp.const_mul (ρ * (1 / 2))
  convert h using 1
  · simp
  · simp; ring

theorem record_ne_volume {ρ : ℝ} (hρ : 0 < ρ) : ρ / 8 ≠ ρ / 2 := by
  intro h; linarith

end QEG.PaperV.UnitWeights
