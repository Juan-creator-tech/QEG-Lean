module

public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.MetricHandoff

/-!
# The Newton coefficient of the joint action is the gravitational coefficient of the cell (Theorem 5.1, the tensor
coefficient; Paper III, Theorem 10.42)

**Starting points**: the two constants of the joint action (`newtonG`, `newton_coeff`), the modulus of the homogeneous
cell (`static_modulus`), the metric contact and the placement of `𝒟_G` (`metric_contact`, `newton_typed`).

The coefficient `c_l³/(16πG_N)` of the Einstein–Hilbert density names `G_N`; in the weak static limit the density
gives Poisson's equation with the coefficient `G_N` (cited, Wald §4.4a). Paper III fixes the unique local
gravitational coefficient of the carrier, `𝒢_⋆ = 𝒟_G (3/5) K_e⁻¹ = 𝒟_G · 9/κ`, by the static modal reciprocity.

* `cellModulus`, `cellModulus_eq`: the modulus `κ` of the cell, read on the unit strain `I`.
* `GravityReading`: the Newton coefficient of the static limit of the joint action and the gravitational coefficient
  of the cell, in the SI chart, read as one.
* `newton_fixed`: `G_N = u · 𝒟_G · 9/κ`, fixed by the static modal reciprocity of the same carrier, in the chart of
  the carrier; its SI value depends on the unit `u` of the chart.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix QEG.PaperI QEG.PaperII

/-- the modulus of the homogeneous cell, read on the unit strain -/
noncomputable def cellModulus {𝒲 : World} (S : StaticCell 𝒲) : ℝ :=
  S.energy (1 : Matrix (Fin 3) (Fin 3) ℝ) / comparison (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem comparison_one : comparison (1 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  rw [comparison_eq 1 (by simp)]
  simp [trace_one]; norm_num

/-- **The modulus of the cell** (`static_modulus`): every strain stores `κ` times its comparison, with `κ` the energy
of the unit strain. -/
theorem cellModulus_eq {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (S : StaticCell 𝒲) :
    0 < cellModulus S ∧ ∀ E, S.energy E = cellModulus S * comparison E := by
  obtain ⟨κ, hκ, hE⟩ := static_modulus h𝒲 S
  have h1 : cellModulus S = κ := by rw [cellModulus, hE, comparison_one, mul_one, div_one]
  rw [h1]; exact ⟨hκ, hE⟩

/-- **The gravitational coefficient of the carrier is read once** (Paper III, Theorem 10.42: «the unique local
gravitational coefficient»; Theorem 5.1: `G_N` is the Newton coefficient `𝒢_⋆` of the carrier expressed in the SI
chart): the Newton coefficient of the weak static limit of the joint action (`newtonG`, cited Wald §4.4a) and the
gravitational coefficient of the homogeneous cell after the handoff, `𝒟_G · 9/κ` (`newton_typed`), multiplied by the
unit `u` of the SI chart, are two determinations of the static interaction of two rest sources in the same carrier.
Until the static limit of the joint action is derived in the chain (Paper I, `StaticTail.green_tail`), the left side is
the name `newtonG` of the constant `c`, and this reading fixes `c` by exclusion. -/
structure GravityReading (𝒲 : World) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) (s c cl : ℝ) where
  /-- the SI unit of a gravitational coefficient in the unit of the carrier (the chart) -/
  unit : ℝ
  unit_pos : 0 < unit
  one : (factorWorld 𝒲.B fun b : Bool =>
    if b then newtonG s c cl else unit * (contactG A.returned * (9 / cellModulus S))).Part 𝒲

/-- **The Newton coefficient is fixed by the static modal reciprocity**, from the postulate: `G_N = u · 𝒟_G · 9/κ`,
and the coefficient `c_l³/(16πG_N)` of the Einstein–Hilbert density is `−s c`, so the constant `c` of the joint action
is fixed by the modulus of the cell. -/
theorem newton_fixed {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {S : StaticCell 𝒲} {s c cl : ℝ}
    (hs : s ^ 2 = 1) (hc : c ≠ 0) (hcl : cl ≠ 0) (R : GravityReading 𝒲 A S s c cl) :
    newtonG s c cl = R.unit * (contactG A.returned * (9 / cellModulus S)) ∧
      cl ^ 3 / (16 * Real.pi * (R.unit * (contactG A.returned * (9 / cellModulus S)))) = -s * c := by
  have h := one_factor (R.one.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h, ?_⟩
  rw [← h]; exact (newton_coeff hs hc hcl).2

end QEG.Unification.Chain
