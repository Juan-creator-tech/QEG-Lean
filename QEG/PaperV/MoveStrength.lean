module

public import Mathlib
public import QEG.PaperIV.ChargedFactors

/-!
# Paper V: the strength of the connectivity moves

Proposition `prop:v63movestrength`. The strength of a non-ground move of the protected quanta is the
product of the primitive factors it reads, each read once, by the reading rules of Paper IV
(`QEG.PaperIV.ChargedFactors`):

* `unit_quantum`: unit strength for each quantum, from the forced unit weight (P1);
* `MoveData`, `strength`, `strength_selected`: a multiplicative reading (P3) with unit weight on the
  empty move and the primitive values `N_Δ`, `8πα³`, `κ_g`, `g` is `N_Δ^t (8πα³)^h κ_g^τ g^p`;
* `record_value`, `photon_pair`: the record `8·πα³` (octant coefficient times torsional coefficient)
  and the photon pair `g² = 4πα`;
* `record_ne_photon_pair`: a photon pair carrying a record in place of `g²` is excluded.
-/

@[expose] public section

namespace QEG.PaperV.MoveStrength

open Real

/-- The data a non-ground connectivity move reads: the number of quanta tied to the nucleonic
source, of oriented cavity histories it creates, removes or scatters, of TT quanta and of photons
(every quantum also reads its unit oscillator strength, `QEG.PaperIV.ChargedFactors`, (P1)). -/
abbrev MoveData := ℕ × ℕ × ℕ × ℕ

/-- The strength `N_Δ^t (8πα³)^h κ_g^τ g^p` of a non-ground move. -/
noncomputable def strength (NΔ α κg g : ℝ) (d : MoveData) : ℝ :=
  NΔ ^ d.1 * (8 * π * α ^ 3) ^ d.2.1 * κg ^ d.2.2.1 * g ^ d.2.2.2

/-- **The strength is selected by the reading rules** (Prop. `prop:v63movestrength`): a reading
`S` of the move data that is multiplicative (P3, a higher character is the product of primitive
ones, each factor read once), gives unit weight to the empty move (P1) and assigns to the four
primitive moves the residue `N_Δ`, the record `8πα³`, the canonical TT coupling `κ_g` and the photon
coupling `g`, is the strength `N_Δ^t (8πα³)^h κ_g^τ g^p`. -/
theorem strength_selected (NΔ α κg g : ℝ) (S : MoveData → ℝ)
    (hmul : ∀ d e, S (d + e) = S d * S e) (h0 : S 0 = 1)
    (ht : S (1, 0, 0, 0) = NΔ) (hh : S (0, 1, 0, 0) = 8 * π * α ^ 3)
    (hτ : S (0, 0, 1, 0) = κg) (hp : S (0, 0, 0, 1) = g) :
    ∀ d, S d = strength NΔ α κg g d := by
  have hpow : ∀ (e : MoveData) (k : ℕ), S (k • e) = S e ^ k := by
    intro e k; induction k with
    | zero => simp [h0]
    | succ k ih => rw [succ_nsmul, hmul, ih, pow_succ]
  rintro ⟨t, h, τ, p⟩
  have hd : ((t, h, τ, p) : MoveData) = t • (1, 0, 0, 0) + h • (0, 1, 0, 0) +
      τ • (0, 0, 1, 0) + p • (0, 0, 0, 1) := by
    ext <;> simp
  show S (t, h, τ, p) = NΔ ^ t * (8 * π * α ^ 3) ^ h * κg ^ τ * g ^ p
  rw [hd, hmul, hmul, hmul, hpow, hpow, hpow, hpow, ht, hh, hτ, hp]

/-- The record of one oriented history, read by the full cell: the octant coefficient `8` of the
torsional coefficient `πα³`. -/
theorem record_value (α : ℝ) : 8 * (π * α ^ 3) = 8 * π * α ^ 3 := by ring

/-- The photon pair carries `g² = 4πα`. -/
theorem photon_pair {α : ℝ} (hα : 0 ≤ α) : Real.sqrt (4 * π * α) ^ 2 = 4 * π * α :=
  Real.sq_sqrt (by positivity)

/-- **Exclusions** (Prop. `prop:v63movestrength`, proof): a photon pair carrying a record in place
of `g²` gives `8πα³ ≠ 4πα` (for `0 < α < 1/√2`); a TT quantum entering with unit strength differs from
the canonical `κ_g ≠ 1`; a move on a cavity without its record differs from the strength as soon as
the record is not `1`. -/
theorem record_ne_photon_pair {α : ℝ} (h0 : 0 < α) (h1 : α ^ 2 < 1 / 2) :
    8 * π * α ^ 3 ≠ 4 * π * α := by
  intro h
  have : 4 * π * α * (2 * α ^ 2 - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · have := Real.pi_pos; have : 0 < 4 * π * α := by positivity
    linarith
  · nlinarith

/-- **Unit strength of each quantum** (Prop. `prop:v63movestrength`, first item), from the forced
unit weight of Paper IV (`QEG.PaperIV.ChargedFactors.unit_incidence_forced`, reading rule (P1)): at
every stage of the rotation substrate a physical, self-calibrated weight of the unit incidences of
the fibre is `1` on every incidence. -/
theorem unit_quantum (hT : QEG.PaperIV.ChargedFactors.SphereTransitive) (k : ℕ)
    (W : QEG.PaperIV.ChargedFactors.IncWeight QEG.PaperIV.ChargedFactors.UnitInc)
    (hW : QEG.Physical ((QEG.Principle.transverseSubstrate 3).stage k) W)
    (hc : QEG.PaperIV.ChargedFactors.UnitCalibrated QEG.PaperIV.ChargedFactors.e3 W)
    (u : QEG.PaperIV.ChargedFactors.UnitInc) : W.w u = 1 := by
  have := (QEG.PaperIV.ChargedFactors.unit_incidence_forced hT k).2.2 W hW hc
  rw [this]

end QEG.PaperV.MoveStrength
