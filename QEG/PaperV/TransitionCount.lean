module

public import Mathlib

/-!
# Paper V: transition counting in the generated operators

Proposition `qeguvgeneratedbound`. The Neumann series of the fast resolvent and the bound of a
term with `r` fast excursions are `QEG.PaperV.resolvent_series` and
`QEG.Gravity.generated_term_bound`. This file adds the two combinatorial steps of the proof:

* `reach`, `Conn`, `reach_card_le`, `transitions_ge`: a connected word of interblock factors
  reaches at most one new block per factor, so a contribution spanning `r` additional blocks has at
  least `r` transitions;
* `slot_count`, `insertion_sum`, `generated_bound`: the `C(n + r, r)` placements of `n` fast–fast
  insertions in the `r + 1` gaps sum to `(η/(1-η))^r (1-η)⁻¹`, giving eq.
  `qeguvgeneratedlocality` with `C_b = C (1-η)⁻¹`.
-/

@[expose] public section

namespace QEG.PaperV.TransitionCount

open Finset

variable {β : Type*} [DecidableEq β]

/-- Blocks reached by a word of interblock factors (each factor an adjacent pair of blocks),
starting from the blocks `S`. -/
def reach : Finset β → List (β × β) → Finset β
  | S, [] => S
  | S, e :: l => reach (insert e.1 (insert e.2 S)) l

/-- A word is connected when every factor touches a block already reached: otherwise the term
factorizes and is not a connected contribution. -/
def Conn : Finset β → List (β × β) → Prop
  | _, [] => True
  | S, e :: l => (e.1 ∈ S ∨ e.2 ∈ S) ∧ Conn (insert e.1 (insert e.2 S)) l

/-- **Each factor adds at most one block**: a connected word of `k` interblock factors reaches at
most `k` blocks beyond those it starts from. -/
theorem reach_card_le (S : Finset β) (l : List (β × β)) (h : Conn S l) :
    (reach S l).card ≤ S.card + l.length := by
  induction l generalizing S with
  | nil => simp [reach]
  | cons e l ih =>
    obtain ⟨he, hl⟩ := h
    have step : (insert e.1 (insert e.2 S)).card ≤ S.card + 1 := by
      rcases he with h1 | h2
      · calc (insert e.1 (insert e.2 S)).card = (insert e.2 S).card := by
              rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h1)]
          _ ≤ S.card + 1 := Finset.card_insert_le _ _
      · rw [Finset.insert_eq_of_mem h2]; exact Finset.card_insert_le _ _
    have := ih _ hl
    simp only [reach, List.length_cons]
    omega

/-- **Transition counting** (Prop. `qeguvgeneratedbound`): a connected contribution that starts
on one block and spans `r` additional blocks contains at least `r` interblock (transition)
factors. -/
theorem transitions_ge (b₀ : β) (l : List (β × β)) (h : Conn {b₀} l) (r : ℕ)
    (hr : r + 1 ≤ (reach {b₀} l).card) : r ≤ l.length := by
  have := reach_card_le {b₀} l h
  simp at this
  omega

/-- The fast–fast insertions distributed among the `r + 1` gaps between `r` transitions: there are
`C(n + r, r)` ways to place `n` of them. -/
theorem slot_count (r n : ℕ) :
    #((Finset.range (r + 1)).finsuppAntidiag n) = (n + r).choose r := by
  rw [card_finsuppAntidiag_nat_eq_choose, Finset.card_range,
    show r + 1 + n - 1 = n + r by omega, Nat.choose_symm_add]

/-- **Summing the fast–fast insertions** (Prop. `qeguvgeneratedbound`): with each transition and
each insertion bounded by `η < 1`, the words with exactly `r` transitions sum to
`Σ_n C(n + r, r) η^{n + r} = (η/(1 - η))^r · (1 - η)⁻¹`. -/
theorem insertion_sum {η : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) (r : ℕ) :
    HasSum (fun n : ℕ => ((n + r).choose r : ℝ) * η ^ (n + r))
      ((η / (1 - η)) ^ r * (1 - η)⁻¹) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) r
    (by rw [Real.norm_eq_abs, abs_of_nonneg hη]; exact hη1)
  have h2 := h.mul_left (η ^ r)
  have hne : (1 - η) ≠ 0 := by linarith
  convert h2 using 1
  · funext n; rw [pow_add]; ring
  · rw [div_pow, pow_succ]; field_simp

/-- **Generated-operator bound** (eq. `qeguvgeneratedlocality`): if each word with `n` insertions
and `r` transitions is bounded by `C Δ η^{n+r}`, the `r`-block part is at most
`C (1 - η)⁻¹ Δ (η/(1-η))^r`, so it decays geometrically in the number of blocks it joins. -/
theorem generated_bound {η C Δ : ℝ} (hη : 0 ≤ η) (hη1 : η < 1) (r : ℕ) (Φ : ℕ → ℝ)
    (hΦ : ∀ n, |Φ n| ≤ ((n + r).choose r : ℝ) * (C * Δ * η ^ (n + r))) :
    |∑' n, Φ n| ≤ C * (1 - η)⁻¹ * Δ * (η / (1 - η)) ^ r := by
  have hs := insertion_sum hη hη1 r
  have hsum : Summable (fun n => ((n + r).choose r : ℝ) * (C * Δ * η ^ (n + r))) := by
    have := hs.summable.mul_left (C * Δ)
    convert this using 1; funext n; ring
  have hΦs : Summable Φ := Summable.of_norm_bounded hsum (fun n => by
    rw [Real.norm_eq_abs]; exact hΦ n)
  calc |∑' n, Φ n| ≤ ∑' n, |Φ n| := by
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hΦs.norm
    _ ≤ ∑' n, ((n + r).choose r : ℝ) * (C * Δ * η ^ (n + r)) :=
        hΦs.abs.tsum_le_tsum hΦ hsum
    _ = C * Δ * ∑' n, ((n + r).choose r : ℝ) * η ^ (n + r) := by
        rw [← tsum_mul_left]; congr 1; funext n; ring
    _ = C * (1 - η)⁻¹ * Δ * (η / (1 - η)) ^ r := by rw [hs.tsum_eq]; ring

end QEG.PaperV.TransitionCount
