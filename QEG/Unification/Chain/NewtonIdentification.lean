module

public import QEG.Unification.Chain.Constants
public import QEG.Unification.Chain.MetricHandoff
public import QEG.Unification.Chain.StaticNewton

/-!
# The Newton coefficient of the joint action is the gravitational coefficient of the cell (Theorem 5.1, the tensor
coefficient; Paper III, Theorem 10.42)

**Starting points**: the two constants of the joint action (`newtonG`, `newton_coeff`), the modulus of the homogeneous
cell (`static_modulus`), the metric contact and the placement of `𝒟_G` (`metric_contact`, `newton_typed`), the static
Green tail of the realization (`static_newton`).

The coefficient `c_l³/(16πG_N)` of the Einstein–Hilbert density names `G_N`; in the weak static limit the density
gives the static Green tail with the coefficient `G_N` (`static_newton`). Paper III fixes the unique local
gravitational coefficient of the carrier, `𝒢_⋆ = 𝒟_G (3/5) K_e⁻¹ = 𝒟_G · 9/κ`, by the static modal reciprocity.

* `cellModulus`, `cellModulus_eq`: the modulus `κ` of the cell, read on the unit strain `I`.
* `GravityReading`: the Newton coefficient of the static limit of the joint action and the gravitational coefficient
  of the cell, in the SI chart, read as one.
* `siUnit`, `siUnit_newton`: the chart of a reference length `L`, fixed through the Coulomb stiffness.
* `newton_fixed`: `G_N = (3/5) 𝒟_G c_l³ L²/(αħ)`, the carrier number `G_N/c_l⁴ · αħc_l/L² = (3/5)𝒟_G`, and
  `c = −s · 5αħ/(48π𝒟_G L²)`.
* `gravityReading_witness`: the reading holds, with `L` the reference length of `reference_length`.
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

/-- the contact quotient is positive for `a² < 3` -/
theorem contactG_pos {a : ℝ} (ha : a ^ 2 < 3) : 0 < contactG a := by
  unfold contactG rhoSc rhoTT
  apply div_pos <;> nlinarith [sq_nonneg a]

/-- **The unit of a gravitational coefficient in the chart of a reference length** (line 82 and Section 5: the value
of a dimensionful quantity of the scale-free carrier in SI units is the choice of one reference length `L`): the chart
of `L` is *defined* by letting the Coulomb stiffness of the cell, `κ/15` (`metric_contact`), read `α ħ c_l / L²`; this is
the definition of the chart, not a derived equality, and the compliance
unit is the inverse factor times `c_l⁴`, so that the product of compliance and stiffness, a number of the carrier, is
the same in both charts. -/
noncomputable def siUnit {𝒲 : World} (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) (cl ħ L : ℝ) : ℝ :=
  cl ^ 4 * (cellModulus S / 15) * L ^ 2 / (A.returned * ħ * cl)

/-- in the chart of `L` the gravitational coefficient of the cell is `(3/5) 𝒟_G c_l³ L²/(α ħ)`: the modulus `κ`
cancels -/
theorem siUnit_newton {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) {cl ħ L : ℝ}
    (hcl : cl ≠ 0) (hħ : ħ ≠ 0) :
    siUnit A S cl ħ L * (contactG A.returned * (9 / cellModulus S)) = 3 / 5 * contactG A.returned * cl ^ 3 * L ^ 2 / (A.returned * ħ) := by
  have hκ := (cellModulus_eq h𝒲 S).1.ne'
  have ha := (A.return_window h𝒲).2.2.ne'
  unfold siUnit; field_simp; ring

/-- **The gravitational coefficient of the carrier is read once** (Paper III, Theorem 10.42: «the unique local
gravitational coefficient»; Theorem 5.1: `G_N` is the Newton coefficient `𝒢_⋆` of the carrier expressed in the SI
chart): the Newton coefficient of the static limit of the joint action (`static_newton`: `|G_N| = (c_l³/4) · 1/(8πz)`,
the coefficient of Paper I's static Green tail) and the gravitational coefficient of the homogeneous cell after the
handoff, `𝒟_G · 9/κ` (`newton_typed`), expressed in the chart of the reference length `L` (`siUnit`), are two
determinations of the static interaction of two rest sources in the same carrier. The chart is no free factor: it is
fixed by `L`, `ħ` and `c_l` through the Coulomb stiffness. -/
structure GravityReading (𝒲 : World) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲) (s c cl : ℝ) where
  /-- the action element and the reference length of the chart -/
  ħ : ℝ
  L : ℝ
  hħ : 0 < ħ
  hL : 0 < L
  one : (factorWorld 𝒲.B fun b : Bool =>
    if b then newtonG s c cl else siUnit A S cl ħ L * (contactG A.returned * (9 / cellModulus S))).Part 𝒲

/-- **The Newton coefficient is fixed by the static modal reciprocity**, from the postulate: in the chart of the
reference length `L`, `G_N = (3/5) 𝒟_G c_l³ L²/(α ħ)`; the dimensionless product of the Newton compliance and the
Coulomb stiffness is `G_N/c_l⁴ · α ħ c_l/L² = (3/5) 𝒟_G`, a number of the carrier; `G_N > 0` for `c_l > 0`; and the coefficient
`c_l³/(16πG_N)` of the Einstein–Hilbert density is `−s c`, so the constant `c` of the joint action is
`c = −s · 5αħ/(48π 𝒟_G L²)`, fixed by `α`, `𝒟_G` and the chart. 
With `L` free, the equality fixes `L` in terms of `G_N` (`reference_length`): the number of the carrier is the
dimensionless product `(3/5) 𝒟_G`, and `G_N` is fixed in units of one reference length.
-/
theorem newton_fixed {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {A : PhaseCarrier 𝒲} {S : StaticCell 𝒲} {s c cl : ℝ}
    (hs : s ^ 2 = 1) (hc : c ≠ 0) (hcl : cl ≠ 0) (R : GravityReading 𝒲 A S s c cl) :
    newtonG s c cl = 3 / 5 * contactG A.returned * cl ^ 3 * R.L ^ 2 / (A.returned * R.ħ) ∧
      newtonG s c cl / cl ^ 4 * (A.returned * R.ħ * cl) / R.L ^ 2 = 3 / 5 * contactG A.returned ∧
      (0 < cl → A.returned ^ 2 < 3 → 0 < newtonG s c cl) ∧
      c = -s * (5 * A.returned * R.ħ / (48 * Real.pi * contactG A.returned * R.L ^ 2)) := by
  have h := one_factor (R.one.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  rw [siUnit_newton h𝒲 A S hcl R.hħ.ne'] at h
  have ha := (A.return_window h𝒲).2.2
  have hL := R.hL; have hħ := R.hħ
  have hN := (newton_coeff hs hc hcl).2
  have hs' : s * s = 1 := by nlinarith [hs]
  have hG0 : newtonG s c cl ≠ 0 := by
    intro h0; rw [h0, mul_zero, div_zero] at hN
    exact hc (by linear_combination (-c) * hs' + s * hN)
  have hD : contactG A.returned ≠ 0 := by
    intro h0; rw [h0] at h; simp at h; exact hG0 h
  refine ⟨h, ?_, fun hcl0 h3 => ?_, ?_⟩
  · rw [h]; field_simp
  · rw [h]; have := contactG_pos h3; positivity
  · have hY : cl ^ 3 / (16 * Real.pi * newtonG s c cl) = 5 * A.returned * R.ħ / (48 * Real.pi * contactG A.returned * R.L ^ 2) := by
      rw [h]; field_simp; ring
    rw [← hY, hN]; linear_combination (-c) * hs'

/-- **The reading holds, and its chart is the reference length of the static product**: in the orientation of positive
`G_N` the chart of `L` with `L² = G_N α ħ/((3/5) 𝒟_G c_l³)` meets `GravityReading`, and this `L` is the reference
length of `reference_length`, `L² = (5/24) α² ℓ²/𝒟_G` with `ℓ² = 8ħG_N/(α c_l³)`. -/
theorem gravityReading_witness {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (A : PhaseCarrier 𝒲) (S : StaticCell 𝒲)
    {s c cl ħ : ℝ} (hpos : 0 < newtonG s c cl) (hcl : 0 < cl) (hħ : 0 < ħ) (ha : A.returned ^ 2 < 3)
    (hP : ∀ x : ℝ, (factorWorld 𝒲.B fun _ : Bool => x).Part 𝒲) :
    ∃ R : GravityReading 𝒲 A S s c cl, R.ħ = ħ ∧
      R.L ^ 2 = 5 / 24 * A.returned ^ 2 * (8 * ħ * newtonG s c cl / (A.returned * cl ^ 3)) / contactG A.returned := by
  have hD := contactG_pos ha
  have hα := (A.return_window h𝒲).2.2
  set L := Real.sqrt (newtonG s c cl * A.returned * ħ / (3 / 5 * contactG A.returned * cl ^ 3)) with hLdef
  have hL2 : L ^ 2 = newtonG s c cl * A.returned * ħ / (3 / 5 * contactG A.returned * cl ^ 3) :=
    Real.sq_sqrt (by positivity)
  have hL : 0 < L := Real.sqrt_pos.2 (by positivity)
  have e : (fun b : Bool => if b then newtonG s c cl else siUnit A S cl ħ L * (contactG A.returned * (9 / cellModulus S))) =
      fun _ => newtonG s c cl := by
    funext b; split_ifs
    · rfl
    · rw [siUnit_newton h𝒲 A S hcl.ne' hħ.ne', hL2]; field_simp
  refine ⟨⟨ħ, L, hħ, hL, e ▸ hP (newtonG s c cl)⟩, rfl, ?_⟩
  show L ^ 2 = _
  rw [hL2]; field_simp; ring

end QEG.Unification.Chain
