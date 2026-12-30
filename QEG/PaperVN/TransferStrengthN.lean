module

public import Mathlib
public import QEG.PaperV.MoveStrength
public import QEG.PaperV.Cosmology
public import QEG.Unification.Chain.PhaseSeed

/-!
# Paper V, Corollary 12.17: strength of the transfer vertex

The transfer of the cogenesis is one move on one block: it reads one oriented history (one record
`8πα³`), ties two converted quanta to their cavities (two residues `N_Δ`), creates the windings, so it
carries no ground-level factor, and emits no retained quantum. Its move data are `(2, 1, 0, 0)`.

* `transfer_strength`: the strength of `(2, 1, 0, 0)` is `N_Δ² · 8πα³` (Prop. 12.15,
  `MoveStrength.strength`);
* `transfer_prim`: with the unit-flux residue `N_Δ = 1/(4π)` (Paper III row 2496,
  `Unification.Chain.green_number`) it is `α³/(2π)`;
* `transfer_exterior`: the windings are storage read by the exterior carrier, so the amplitude
  carries the exterior/formation ratio `(5/6)^{1/4}` (Prop. 13.22, `Cosmology.exterior_vertex`), and
  `0.955 < (5/6)^{1/4} < 0.956`.
-/

@[expose] public section

namespace QEG.PaperVN.TransferStrength

open Real QEG.PaperV.MoveStrength

/-- Move data of the transfer: two tied quanta, one history, no TT quantum, no photon. -/
def transferData : MoveData := (2, 1, 0, 0)

theorem transfer_strength (NΔ α κg g : ℝ) :
    strength NΔ α κg g transferData = 8 * π * α ^ 3 * NΔ ^ 2 := by
  simp [strength, transferData]; ring

/-- The residue is the unit-flux value: any radial potential of unit outward flux vanishing at
infinity has coefficient `1/(4π)` (Paper III row 2496). -/
theorem residue_unit_flux {Φ Φ' : ℝ → ℝ} (hd : ∀ r, 0 < r → HasDerivAt Φ (Φ' r) r)
    (hflux : ∀ r, 0 < r → -(4 * π * r ^ 2 * Φ' r) = 1)
    (hinf : Filter.Tendsto Φ Filter.atTop (nhds 0)) : Φ 1 = 1 / (4 * π) := by
  simpa using QEG.Unification.Chain.green_number hd hflux hinf 1 one_pos

/-- **Primitive transfer strength** `w_prim = 8πα³ N_Δ² = α³/(2π)`, with `N_Δ` the unit-flux residue. -/
theorem transfer_prim {Φ Φ' : ℝ → ℝ} (hd : ∀ r, 0 < r → HasDerivAt Φ (Φ' r) r)
    (hflux : ∀ r, 0 < r → -(4 * π * r ^ 2 * Φ' r) = 1)
    (hinf : Filter.Tendsto Φ Filter.atTop (nhds 0)) (α κg g : ℝ) :
    strength (Φ 1) α κg g transferData = α ^ 3 / (2 * π) := by
  rw [transfer_strength, residue_unit_flux hd hflux hinf]
  have := Real.pi_pos.ne'
  field_simp; ring

theorem fifth_root_bounds : (0.955 : ℝ) < (5 / 6 : ℝ) ^ (1 / 4 : ℝ) ∧
    (5 / 6 : ℝ) ^ (1 / 4 : ℝ) < 0.956 := by
  have h4 : ((5 / 6 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 5 / 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hp : 0 < (5 / 6 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  set x := (5 / 6 : ℝ) ^ (1 / 4 : ℝ)
  constructor
  · by_contra h; push_neg at h
    have : x ^ 4 ≤ (0.955 : ℝ) ^ 4 := pow_le_pow_left₀ hp.le h 4
    norm_num at this h4; linarith
  · by_contra h; push_neg at h
    have : (0.956 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) h 4
    norm_num at this h4; linarith

/-- **Transfer vertex** (Cor. 12.17): the exterior reading multiplies the primitive amplitude by the
ratio of the displacement parameters at the exterior and formation stiffness fractions `1/2` and
`3/5`, which is `(5/6)^{1/4}`, so `w = (5/6)^{1/4} α³/(2π)` with `0.955 w_prim < w < 0.956 w_prim`. -/
theorem transfer_exterior {Φ Φ' : ℝ → ℝ} (hd : ∀ r, 0 < r → HasDerivAt Φ (Φ' r) r)
    (hflux : ∀ r, 0 < r → -(4 * π * r ^ 2 * Φ' r) = 1)
    (hinf : Filter.Tendsto Φ Filter.atTop (nhds 0)) (α κg g δQ M k ħ : ℝ) (hα : 0 < α)
    (hM : 0 < M) (hk : 0 < k) (hħ : 0 < ħ) (hδ : 0 < δQ) :
    let β := fun σ : ℝ => δQ * (M * (σ * k / M) ^ (1 / 2 : ℝ) / (2 * ħ)) ^ (1 / 2 : ℝ)
    let w := β (1 / 2) / β (3 / 5) * strength (Φ 1) α κg g transferData
    w = (5 / 6 : ℝ) ^ (1 / 4 : ℝ) * (α ^ 3 / (2 * π)) ∧
      0.955 * (α ^ 3 / (2 * π)) < w ∧ w < 0.956 * (α ^ 3 / (2 * π)) := by
  intro β w
  have hw : w = (5 / 6 : ℝ) ^ (1 / 4 : ℝ) * (α ^ 3 / (2 * π)) := by
    simp only [w, β]
    rw [QEG.PaperV.exterior_vertex δQ M k ħ hM hk hħ hδ, transfer_prim hd hflux hinf]
  have hp : 0 < α ^ 3 / (2 * π) := by have := Real.pi_pos; positivity
  obtain ⟨h1, h2⟩ := fifth_root_bounds
  refine ⟨hw, ?_, ?_⟩ <;> rw [hw] <;> nlinarith

end QEG.PaperVN.TransferStrength
