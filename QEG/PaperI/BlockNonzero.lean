module

public import QEG.PaperI.AdaptedFrame

/-!
# Paper I, Lemma «The primitive block is nonzero», the dimension count (l. 3133-3135)

«For `d−1 ≤ 1`, `Sym²₀(ℝ^{d−1}) = 0`, so the block vanishes and carries no return.» Equivalently, a nonzero
tensor of the transverse traceless block `W_ξ` needs two transverse directions (`two_le_of_polT`).
-/

@[expose] public section

namespace QEG.PaperI.FieldBlock

open Matrix QEG.TT QEG.PaperI QEG.PaperI.Block

variable {n : ℕ}

/-- **A nonzero tensor of `W_ξ` needs two transverse directions.** -/
theorem two_le_of_polT {G : Matrix (Idx n) (Idx n) ℝ} (hG : Gᵀ = G) (hdet : G.det ≠ 0) {ds ξ : Idx n → ℝ}
    (hds : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0) (hξ : Transverse G ds ξ) {w : TI n} (hw : w ∈ polT G⁻¹ ds ξ) (hne : w ≠ 0) :
    2 ≤ n := by
  obtain ⟨f⟩ := exists_frame hG hdet hds hξ
  set P := f.Fᵀ * mI w * f.F with hP
  have hwP : w = f.lift P := (f.lift_back w).symm
  rw [hwP] at hw hne
  obtain ⟨-, h1, h2, h3⟩ := (f.lift_mem P).1 hw
  have hσ : ∀ μ, f.σ μ ≠ 0 := fun μ => by rcases f.σ_sign μ with h | h <;> rw [h] <;> norm_num
  have hs0 : f.s0 ≠ 0 := fun h0 => by
    have : ds = 0 := by rw [f.hds, h0]; funext i; rcases i with ⟨i, hi⟩ | i <;> [interval_cases i <;> simp [kv, mulVec, dotProduct]; simp [kv, mulVec, dotProduct]]
    exact hds (by rw [this]; simp)
  have ht0 : f.t0 ≠ 0 := fun h0 => by
    have : ξ = 0 := by rw [f.hξ, h0]; funext i; rcases i with ⟨i, hi⟩ | i <;> [interval_cases i <;> simp [kv, mulVec, dotProduct]; simp [kv, mulVec, dotProduct]]
    exact hξ.2 (by rw [this]; simp)
  have c0 : ∀ i, P i (.inl 0) = 0 := fun i => by
    have := congrFun h1 i
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, diagonal] at this
    rcases this with h | h | h
    · exact h
    · exact absurd h (hσ _)
    · exact absurd h hs0
  have c1 : ∀ i, P i (.inl 1) = 0 := fun i => by
    have := congrFun h2 i
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, kv, diagonal] at this
    rcases this with h | h | h
    · exact h
    · exact absurd h (hσ _)
    · exact absurd h ht0
  by_contra hn
  push_neg at hn
  apply hne
  have hP0 : P = 0 := by
    have hsym : Pᵀ = P := ((f.lift_mem P).1 hw).1
    ext i j
    rw [Matrix.zero_apply]
    rcases j with ⟨j, hj⟩ | j
    · interval_cases j
      · exact c0 i
      · exact c1 i
    · rcases i with ⟨i, hi⟩ | i
      · have := congrFun (congrFun hsym (.inr j)) (.inl ⟨i, hi⟩)
        simp only [transpose_apply] at this
        rw [this]; interval_cases i
        · exact c0 _
        · exact c1 _
      · have hij : i = j := Subsingleton.elim (h := ⟨fun a b => Fin.ext (by omega)⟩) i j
        subst hij
        have ht := h3
        simp only [trace, diag, diagonal_mul, Fintype.sum_sum_type, Fin.sum_univ_two] at ht
        rw [c0, c1] at ht
        have hsum : ∑ k : Fin n, f.σ (.inr k) * P (.inr k) (.inr k) = f.σ (.inr i) * P (.inr i) (.inr i) := by
          rw [Finset.sum_eq_single i (fun b _ hb => absurd (Fin.ext (by omega)) hb) (by simp)]
        rw [hsum] at ht
        simp at ht
        rcases ht with h | h
        · exact absurd h (hσ _)
        · simpa using h
  rw [hP0, map_zero]

end QEG.PaperI.FieldBlock

namespace QEG.PaperI.FieldBlock

open Matrix QEG.TT QEG.PaperI

variable {n : ℕ}

attribute [local instance] FieldReturn.ng FieldReturn.ns

/-- **The substrate changes along a history** (Paper I, after Principle «Single substrate»: the statements concern
the substrate that changes). Some mode of a transverse covector is not returned to itself along a segment of its
history. -/
def FieldReturn.Changes {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ} (R : FieldReturn Bearer G ds) : Prop :=
  ∃ ξ, Transverse G ds ξ ∧ ∃ (w : TI n) (u : R.E) (a b : ℝ), IsMode ξ w (R.ev u) ∧ R.BR.hist a u b ≠ u

/-- **Lemma «The primitive block is nonzero»**: if the substrate changes, the changing mode has a nonzero
polarization in `W_ξ` (`tt`), so there are two transverse directions. -/
theorem FieldReturn.two_le_of_changes {Bearer : Type} {G : Matrix (Idx n) (Idx n) ℝ} {ds : Idx n → ℝ}
    (R : FieldReturn Bearer G ds) (hG : Gᵀ = G) (hdet : G.det ≠ 0) (hds : ds ⬝ᵥ (G⁻¹ *ᵥ ds) ≠ 0)
    (h : R.Changes) : 2 ≤ n := by
  obtain ⟨ξ, hξ, w, u, a, b, hu, hne⟩ := h
  refine two_le_of_polT hG hdet hds hξ (R.tt ξ hξ w u hu) fun hw0 => hne ?_
  have hu0 : u = 0 := R.ev_inj (by
    rw [map_zero]; funext x p; rw [hu x p, hw0]; simp)
  obtain ⟨L, hL⟩ := R.BR.lin a b
  rw [hL, hu0, map_zero]

end QEG.PaperI.FieldBlock
