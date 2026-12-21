module

public import QEG.PaperI.Locality
public import QEG.PaperI.HistoryReturn

/-!
# Paper I, Prop. «Formal content of the reflexive clause»: the history clause, derived

* `HistoryReturn.ofHistories`: the return along a segment is the transport of the datum along the
  history, `R_{[a,b]} w = q_{a,w}(b)`; the composite law and `R_{[a,a]} = I` are derived from the
  junction clause (at a junction the datum is the recorded datum of the same bearer, so the
  history continued from it is the same history), and the return is invertible;
* `additive_monotone_linear`, `coordinate_affine_unique`: the additive coordinate of the history is
  unique up to `t ↦ λt + c`, `λ > 0`.
-/

@[expose] public section

namespace QEG.PaperI

/-- **The return from the histories.** `hist a w` is the history of the retained datum that has the
datum `w` at the point `a`. The junction clause: the history continued from its datum at `b` is
the same history. Then `R_{[a,b]} w := hist a w b` satisfies the composite law, is the identity on
a degenerate segment and is invertible. -/
def HistoryReturn.ofHistories {W : Type*} [TopologicalSpace W] (hist : ℝ → W → ℝ → W)
    (hstart : ∀ a w, hist a w a = w) (hjunction : ∀ a b w, hist b (hist a w b) = hist a w)
    (hcont : ∀ w, Continuous fun p : ℝ × ℝ => hist p.1 w p.2) :
    HistoryReturn W where
  Ret a b :=
    { toFun := fun w => hist a w b
      invFun := fun w => hist b w a
      left_inv := fun w => by
        show hist b (hist a w b) a = w
        rw [hjunction, hstart]
      right_inv := fun w => by
        show hist a (hist b w a) b = w
        rw [hjunction, hstart] }
  comp a b c := by
    ext w
    show hist a w c = hist b (hist a w b) c
    rw [hjunction]
  cont w := hcont w

/-- A monotone additive map of the line is linear. -/
theorem additive_monotone_linear (A : ℝ → ℝ) (hadd : ∀ x y, A (x + y) = A x + A y)
    (hmono : Monotone A) (x : ℝ) : A x = A 1 * x := by
  have h0 : A 0 = 0 := by have := hadd 0 0; simp at this; linarith
  let Ah : ℝ →+ ℝ :=
    { toFun := A
      map_zero' := h0
      map_add' := hadd }
  have hq : ∀ q : ℚ, A q = A 1 * q := fun q => by
    have := map_ratCast_smul Ah ℝ ℝ q 1
    simpa [Ah, mul_comm] using this
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · -- `A x < A 1 x`: a rational `q < x` with `A x < A 1 q` contradicts monotonicity
    have h1 : 0 ≤ A 1 := by have := hmono (show (0 : ℝ) ≤ 1 by norm_num); linarith [h0]
    rcases h1.lt_or_eq with h1 | h1
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show A x / A 1 < x by
        rw [div_lt_iff₀ h1]; linarith)
      have := hmono hq2.le
      rw [hq] at this
      rw [div_lt_iff₀ h1] at hq1
      linarith
    · rw [← h1] at h
      have : A x ≥ 0 := by
        obtain ⟨q, -, hq2⟩ := exists_rat_btwn (show x - 1 < x by linarith)
        have := hmono hq2.le; rw [hq, ← h1, zero_mul] at this; linarith
      linarith
  · have h1 : 0 ≤ A 1 := by have := hmono (show (0 : ℝ) ≤ 1 by norm_num); linarith [h0]
    rcases h1.lt_or_eq with h1 | h1
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < A x / A 1 by
        rw [lt_div_iff₀ h1]; linarith)
      have := hmono hq1.le
      rw [hq] at this
      rw [lt_div_iff₀ h1] at hq2
      linarith
    · rw [← h1] at h
      have : A x ≤ 0 := by
        obtain ⟨q, hq1, -⟩ := exists_rat_btwn (show x < x + 1 by linarith)
        have := hmono hq1.le; rw [hq, ← h1, zero_mul] at this; linarith
      linarith

/-- **The additive coordinate is unique up to `λt + c`.** If two coordinates `φ, ψ` both turn the
transitive group of the history into translations, the change of coordinate `f = ψ ∘ φ⁻¹` satisfies
`f(x + c) = f(x) + A(c)` with `A` additive and monotone, hence `f(x) = λx + f(0)`. -/
theorem coordinate_affine_unique (f : ℝ → ℝ) (hf : Monotone f) (A : ℝ → ℝ)
    (htrans : ∀ x c, f (x + c) = f x + A c) : ∀ x, f x = A 1 * x + f 0 := by
  have hadd : ∀ c d, A (c + d) = A c + A d := fun c d => by
    have h1 := htrans 0 (c + d)
    have h2 := htrans c d
    have h3 := htrans 0 c
    rw [zero_add] at h1 h3
    linarith
  have hA : ∀ c, A c = f c - f 0 := fun c => by have := htrans 0 c; rw [zero_add] at this; linarith
  have hmono : Monotone A := fun c d hcd => by rw [hA, hA]; linarith [hf hcd]
  intro x
  rw [← additive_monotone_linear A hadd hmono x, hA]; ring

end QEG.PaperI
