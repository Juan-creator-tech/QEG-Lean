module

public import Mathlib
public import QEG.Principle.SingleSubstrate
public import QEG.PaperV.DarkSector
public import QEG.Gravity.CarrierInputs

/-!
# Paper V: completion of partially formalized statements (fifth batch)

* Selection of the low-strain reading (Prop. `prop:v54lowstrainthreshold`): `OnsetReading`,
  `onsetNu`, `onsetExtra`, `onset_selected`, `onset_value`.
* Numerical margin at the carrier point (Supp. Cor. `cor:qeguvattractionmargin`):
  `carrier_scale_range`.
* Nonzero carrier degree (Prop. `prop:v63quantumgravity`(ii)): `nonzero_degree_cell`.
-/

@[expose] public section

namespace QEG.PaperV.Partials

open QEG.Principle QEG.PaperV Real

/-! ## Selection of the low-strain reading (Prop. `prop:v54lowstrainthreshold`) -/

/-- The candidate readings of the onset: the primitive reading (tail of one cell at the common
modulus), the scalar channel normalized by its own stiffness (`ν = 2`), the free-fall reading
(`ν = ½`, adds the motion of a test source), the division of the tail between two channels
(`ν = ½`), and the readings on a composite of `k ≥ 2` cells. -/
inductive OnsetReading
  | primitive
  | ownStiffness
  | freeFall
  | channelSplit
  | composite (k : ℕ)

/-- The numerical factor `ν` of each reading, `a = ν (1/c) /(8π L_cell)`. -/
noncomputable def onsetNu : OnsetReading → ℝ
  | .primitive => 1
  | .ownStiffness => 2
  | .freeFall => 1 / 2
  | .channelSplit => 1 / 2
  | .composite k => 1 / (k + 2)

/-- Data a reading adds to the static response of one cell at the common modulus: a sector weight
(excluded by the single modulus), the motion of a test source, a second channel that does not
exist, or the extra cells of a composite. -/
def onsetExtra : OnsetReading → ℕ
  | .primitive => 0
  | .ownStiffness => 1
  | .freeFall => 1
  | .channelSplit => 1
  | .composite k => k + 1

/-- **The primitive reading is selected** by the order of changes (clause (c)): it adds no datum
and it is the only one that adds none. -/
theorem onset_selected :
    Selected (fun r : OnsetReading => ∀ r', onsetExtra r ≤ onsetExtra r') .primitive := by
  refine ⟨fun r' => Nat.zero_le _, fun r h => ?_⟩
  have := h .primitive
  cases r <;> simp_all [onsetExtra]

/-- The selected onset is `a_low = 1/(8π c L_cell)`, `ν = 1`. -/
theorem onset_value (c L : ℝ) :
    onsetNu .primitive * (1 / c) * (1 / (8 * π * L)) = aLow c L := by
  simp only [onsetNu, aLow]; field_simp

/-! ## Numerical margin at the carrier point (Supp. Cor. `cor:qeguvattractionmargin`) -/

/-- **Scale range and higher-order threshold**: with `U₀ = 9γ₄`, `R₀ = 9`, `𝔍₁ = 7/512` and
`γ₄ ∈ [5.227, 5.228]·10⁻⁹⁶`, the scale range `1/(108 R₀² U₀ 𝔍₁)` lies in
`[1.775, 1.785]·10⁹²` (so `n_* = 1.78·10⁹²`, far above `143`), and the higher-order entry
`𝔎 R₀ U₀ 𝔍₁/27` is below one for every `𝔎 < 4.6·10⁹⁶`. -/
theorem carrier_scale_range (γ K : ℝ) (h1 : 5.227e-96 ≤ γ) (h2 : γ ≤ 5.228e-96)
    (hK0 : 0 ≤ K) (hK : K < 4.6e96) :
    1.775e92 ≤ 1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512)) ∧
    1 / (108 * 9 ^ 2 * (9 * γ) * (7 / 512)) ≤ 1.785e92 ∧
    K * (9 * (9 * γ) * (7 / 512) / 27) < 1 := by
  have hγ : 0 < γ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · nlinarith

/-! ## Nonzero carrier degree forces the edge bound (Prop. `prop:v63quantumgravity`(ii)) -/

/-- **Contrapositive of the degree statement**: if every configuration whose timelike lines all lie
within the angle `π/4` of that of `G_*` has degree zero (the interpolation then misses the
antipodal directions; degree of a non-surjective map, cited), a configuration of nonzero degree
has a cell at angle at least `π/4`, hence at `|·|_G`-distance at least `d_*`, and the edge bound
`E_edge ≥ d_*²/(4ℓ) · E_*/κ_g²` applies to it. -/
theorem nonzero_degree_cell {Config Cell : Type*} (deg : Config → ℤ) (angle : Config → Cell → ℝ)
    (hcited : ∀ X, (∀ c, angle X c < π / 4) → deg X = 0) (X : Config) (hX : deg X ≠ 0) :
    ∃ c, π / 4 ≤ angle X c := by
  by_contra h
  simp only [not_exists, not_le] at h
  exact hX (hcited X h)

end QEG.PaperV.Partials
