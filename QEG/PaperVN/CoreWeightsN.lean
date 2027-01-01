module

public import Mathlib
public import QEG.PaperVN.UnitWeightsN
public import QEG.PaperV.SupplementII

/-!
# Paper V: two readings of the one vacuum datum — the unmarked carrier and the marked resolved core

The vacuum datum `ρ_vac` of the resolved cell enters the on-site energy of an element once.

* On the **unmarked carrier** the massless TT plane forces `b = 0` (`carrier_shear_weight`), so the datum
  cannot act as a weight on the record form `Q₂ = I₁² + I₂`; it acts through the natural volume,
  `c₂ = ρ_vac/8`, `(a, b)_car = (1/4, 0)` (`UnitWeightsN.trace_weight_vac`).
* In a **marked resolved core** the TT plane is not the propagating pole and the single-coefficient law
  (QEG II Thm 13.5) makes the local quadratic term one coefficient times the record form, `c₂Q₂`.

Results:

* `single_reading`: a quadratic form `cQ₂ + dI₁²` equal to a multiple of `Q₂` on every strain has `d = 0`:
  a volume term cannot be added to the record weight of the same element (no double reading).
* `core_candidates_excluded`: the readings with `b = 0` (the volume reading `(1/4, 0)` and the regulator-free
  reading `(0, 0)`) give `K_sh = (3/2)bρ_vac = 0`, so a localized core with positive shear stiffness
  (finite tail length `ξ_sh = (Z_sh/K_sh)^{1/2}`) excludes them.
* `core_regulator_weight`: the record weight of a resolved cell is the shell-regulator deformation at the
  cell value: shifts `(6c₂, 2c₂) = (3ν, ν)` force `c₂ = ν/2` (`regulator_weight`), and at
  `ν = ν_cell = ρ_vacℓ³/E_*` the weight per volume is `ρ_vac/2` (`cell_weight`): `a = b = 1`.
* `core_weight_selected`: among the three generated readings of the core — volume `(1/4, 0)`, regulator-free
  `(0, 0)`, resolved cell `(1, 1)` — a core with positive shear stiffness is at `(1, 1)`.
* `core_saturation`: at `a = 1` the saturating density at the crossover is `ρ_vac/λ_QEG` (`saturation_onset`).
* `record_carrier_ratio`: `a_rec = 4a_car`, the square of the ratio `2` between the full trace of the
  record strain and the half trace read by the natural volume.
-/

@[expose] public section

open QEG.PaperIV

namespace QEG.PaperVN.CoreWeightsN

/-- **No double reading**: if `c(I₁² + I₂) + dI₁² = c'(I₁² + I₂)` on every strain, then `d = 0` and
`c = c'`. Tested on the pure trace `E = (1/3)𝟙` (`I₁ = 1`, `I₂ = 0`) and on the TT element
`diag(1, −1, 0)` (`I₁ = 0`, `I₂ = 2`). -/
theorem single_reading (c d c' : ℝ)
    (h : ∀ E : Matrix (Fin 3) (Fin 3) ℝ, c * (inv1 E ^ 2 + inv2 E) + d * inv1 E ^ 2 =
      c' * (inv1 E ^ 2 + inv2 E)) : d = 0 ∧ c = c' := by
  obtain ⟨t1, t2⟩ := QEG.PaperIV.LiteralPotential.tt_invariants
  have h1 : inv1 ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
    simp [inv1, Matrix.trace_smul, Matrix.trace_one]
  have h2 : inv2 ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
    simp [inv2, tracefree, Matrix.trace_smul, Matrix.trace_one]
  have a := h ((1 / 3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
  have b := h (Matrix.diagonal ![1, -1, 0])
  rw [h1, h2] at a
  rw [t1, t2] at b
  constructor <;> nlinarith

/-- **Readings with `b = 0` have no shear stiffness**: `K_sh = (3/2)bρ_vac` vanishes at `b = 0`, so a core
with `K_sh > 0` (finite tail length) has `b ≠ 0`. -/
theorem core_candidates_excluded {ρ b : ℝ} (hK : 0 < 3 / 2 * b * ρ) : b ≠ 0 := by
  rintro rfl; simp at hK

/-- **The record weight of a resolved cell**: shifts `(6c₂, 2c₂) = (3ν, ν)` force `c₂ = ν/2`; at the cell
value `ν = ρℓ³/E_*` the weight per volume is `ρ/2`, i.e. `a = 2c₂/ρ = 1`, and the record form shifts trace
and shear in the ratio of `Q₂` (`record_shear_weight`), so `b = a = 1`. -/
theorem core_regulator_weight (ρ ℓ Es c₂ : ℝ) (hℓ : 0 < ℓ) (hE : 0 < Es) (hρ : 0 < ρ)
    (h6 : 6 * c₂ = 3 * (ρ * ℓ ^ 3 / Es)) (h2 : 2 * c₂ = ρ * ℓ ^ 3 / Es) :
    2 * (c₂ * Es / ℓ ^ 3) / ρ = 1 := by
  have hc := (QEG.PaperIV.LiteralPotential.regulator_weight (ρ * ℓ ^ 3 / Es) c₂).1 ⟨h6, h2⟩
  have := QEG.PaperIV.LiteralPotential.cell_weight ρ ℓ Es c₂ hℓ hE hc
  rw [this]; field_simp

/-- **The weight of a marked resolved core**: the three generated readings of the vacuum datum on a core are
the natural volume `(1/4, 0)`, the regulator-free record `(0, 0)` and the resolved-cell record `(1, 1)`; a core
with positive shear stiffness `K_sh = (3/2)bρ_vac > 0` is at `(1, 1)`. -/
theorem core_weight_selected {ρ a b : ℝ}
    (hcand : (a = 1 / 4 ∧ b = 0) ∨ (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1))
    (hK : 0 < 3 / 2 * b * ρ) : a = 1 ∧ b = 1 := by
  have hb := core_candidates_excluded hK
  rcases hcand with ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact absurd h hb
  · exact absurd h hb
  · exact h

/-- **Saturation of the core at `a = 1`**: the crossover `x² = 2/λ` carries the saturating density
`ρ_vac/λ_QEG` (`saturation_onset` with `a = 1`). -/
theorem core_saturation {lam ρ : ℝ} (hl : 0 < lam) :
    ρ * lam / 4 * (2 * 1 / lam) ^ 2 = 1 * (ρ * 1 ^ 2 / lam) :=
  (QEG.PaperV.saturation_onset (a := 1) (ρ := ρ) one_pos hl).2.1

/-- **Record and carrier weights**: the volume reading `ρe^{I₁/2}` has quadratic coefficient
`ρ(1/2)²/2 = ρ/8`, the record reading `ρ/2 = ρ·1²/2`; hence `a_rec = 4a_car`, the square of the
ratio between the full trace of the record strain and the half trace read by the natural volume
(Paper III Lemma 9.9). -/
theorem record_carrier_ratio (ρ : ℝ) (hρ : 0 < ρ) :
    2 * (ρ * 1 ^ 2 / 2) / ρ = 4 * (2 * (ρ * (1 / 2) ^ 2 / 2) / ρ) := by
  field_simp; ring

end QEG.PaperVN.CoreWeightsN
