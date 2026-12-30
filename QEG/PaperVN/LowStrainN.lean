module

public import Mathlib
public import QEG.Principle.SingleSubstrate
public import QEG.PaperV.DarkSector

/-!
# Paper V, Propositions 12.1–12.2: selection of the low-strain reading (N layer)

The selection of `Partials5` restated on the N layer (that module sits on the old layer), and the
comparison pulls of Prop 12.2.

* `onset_selected`: the primitive reading (tail of one cell at the common modulus) adds no datum
  and is the only reading that adds none (order of changes, Paper I Prop 3.2 (c));
* `onset_value`: it gives `a_low = 1/(8π c L_cell)`, `ν = 1`;
* `things_pull`, `sparc_pull`: `(1.3272 − 1.22)/0.33 ∈ (0.32, 0.33)`, `(1.3272 − 1.20)/0.24 ∈ (0.52, 0.54)`.
-/

@[expose] public section

namespace QEG.PaperVN.LowStrain

open QEG.Principle QEG.PaperV Real

/-- Candidate readings: primitive; scalar channel at its own stiffness (`ν = 2`); free fall
(`ν = ½`, adds the motion of a test source); a split between two channels (`ν = ½`, no second
channel); a composite of `k + 2` cells. -/
inductive OnsetReading
  | primitive
  | ownStiffness
  | freeFall
  | channelSplit
  | composite (k : ℕ)

noncomputable def onsetNu : OnsetReading → ℝ
  | .primitive => 1
  | .ownStiffness => 2
  | .freeFall => 1 / 2
  | .channelSplit => 1 / 2
  | .composite k => 1 / (k + 2)

/-- Data that a reading adds to the static response of one cell at the common modulus. -/
def onsetExtra : OnsetReading → ℕ
  | .primitive => 0
  | .ownStiffness => 1
  | .freeFall => 1
  | .channelSplit => 1
  | .composite k => k + 1

theorem onset_selected :
    Selected (fun r : OnsetReading => ∀ r', onsetExtra r ≤ onsetExtra r') .primitive := by
  refine ⟨fun r' => Nat.zero_le _, fun r h => ?_⟩
  have := h .primitive
  cases r <;> simp_all [onsetExtra]

theorem onset_value (c L : ℝ) :
    onsetNu .primitive * (1 / c) * (1 / (8 * π * L)) = aLow c L := by
  simp only [onsetNu, aLow]; field_simp

theorem things_pull : 0.32 < (1.3272 - 1.22 : ℝ) / 0.33 ∧ (1.3272 - 1.22 : ℝ) / 0.33 < 0.33 := by
  constructor <;> norm_num

theorem sparc_pull : 0.52 < (1.3272 - 1.20 : ℝ) / 0.24 ∧ (1.3272 - 1.20 : ℝ) / 0.24 < 0.54 := by
  constructor <;> norm_num

end QEG.PaperVN.LowStrain
