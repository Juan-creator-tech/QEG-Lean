module

public import Mathlib
public import QEG.Principle.SingleSubstrate
public import QEG.PaperIV.NucleonCavity

/-!
# Paper IV: returned depth of the localized support

Supp. Prop. `prop:r26returneddepth`: the weighting of the scale-Haar depth by the returned character
is justified by contradiction (the unweighted reading would make the exchange trivial) and selected
by minimality (one exchanged mode): `depthReading`, `unweighted_contradiction`, `depthExtra`,
`returned_depth_selected`, `returned_depth_value`, `returned_character`.
-/

@[expose] public section

namespace QEG.PaperIV.ReturnedDepth

open QEG.Principle

/-! ## Returned depth of the localized support (Supp. Prop. `prop:r26returneddepth`) -/

/-- The candidate readings of the depth of the transverse shell: the scale-Haar depth `S₀` weighted
`k` times by the returned second-order character `1 − 7α²` of the exchanged axial datum. -/
noncomputable def depthReading (α S₀ : ℝ) (k : ℕ) : ℝ := (1 - 7 * α ^ 2) ^ k * S₀

/-- **The unweighted reading contradicts the exchange**: the exchange is an elimination on the same
transverse support, with character `1 − 7α²` (the second-order part of `q₃`, `q3_single_mode`);
a depth not returned by it would require that character to be one, i.e. `7α² = 0`. -/
theorem unweighted_contradiction (α S₀ : ℝ) (hα : α ≠ 0) (hS : S₀ ≠ 0) :
    depthReading α S₀ 1 ≠ depthReading α S₀ 0 := by
  unfold depthReading
  intro h
  have : (1 - 7 * α ^ 2 - 1) * S₀ = 0 := by simp only [pow_one, pow_zero, one_mul] at h; linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · have : α ^ 2 = 0 := by linarith
    exact hα (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this)
  · exact hS h1

/-- Number of insertions of the returned character a reading makes beyond the single exchanged mode
of coefficient `−7` (one exchanged mode, `stabilizer_multiplicities`). -/
def depthExtra (k : ℕ) : ℕ := k - 1

/-- **The returned depth is selected**: among the readings that the exchange returns (`k ≥ 1`, the
unweighted one being contradictory), the one with the fewest insertions (clause (c)) is `k = 1`,
and it is the only one; hence `S_ret = (1 − 7α²) S₀`. -/
theorem returned_depth_selected :
    Selected (fun k : ℕ => 1 ≤ k ∧ ∀ k', 1 ≤ k' → depthExtra k ≤ depthExtra k') 1 := by
  refine ⟨⟨le_rfl, fun k' _ => by simp [depthExtra]⟩, fun k hk => ?_⟩
  have h := hk.2 1 le_rfl
  simp [depthExtra] at h
  omega

theorem returned_depth_value (α S₀ : ℝ) : depthReading α S₀ 1 = (1 - 7 * α ^ 2) * S₀ := by
  simp [depthReading]

/-- The returned character is the second-order part of the single-mode response `q₃`, whose order-α
term is the traversal generator and not an exchange. -/
theorem returned_character (a : ℝ) (ha : 0 ≤ a) :
    (1 + 6 * a) * (1 + 2 * a) / ((1 + 3 * a) * (1 + 4 * a)) - a =
      (1 - 7 * a ^ 2) + 37 * a ^ 3 - a ^ 4 * (175 + 444 * a) / (1 + 7 * a + 12 * a ^ 2) := by
  rw [(QEG.PaperIV.NucleonCavity.q3_single_mode ha).2]; ring

end QEG.PaperIV.ReturnedDepth
