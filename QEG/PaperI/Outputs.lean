module

public import QEG.PaperI.Bridge
public import QEG.PaperI.Comparison

/-!
# Paper I: descriptions of histories and of pairs of increments

* What a history records is its initial state, its final state and the distinctions it traverses
  (`HistDesc`, `describe`). A history with distinct ends is oriented by them; a closed history and its
  reversal have one description (`describe_reverse_closed`).
* Under the ratio of two comparisons, two pairs of increments have one description when they differ by the sense of each increment and a
  common dilation (`pairSetoid`).
* `rot`: a continuous one-form, natural under every rotation, with nonzero circulation. Naturality alone
  does not make a response closed; the postulate excludes this one (`rot_not_single`, in
  `FirstCause.lean`).
-/

@[expose] public section

namespace QEG.PaperI.Outputs

open QEG

/-! ## Histories -/

section Histories

variable {P : Type*}

/-- What a history records: initial state, final state, distinctions traversed. -/
abbrev HistDesc (P : Type*) : Type _ := Option P × Option P × Multiset (Sym2 P)

/-- The description of a history. -/
def describe (l : List P) : HistDesc P := (l.head?, l.getLast?, ↑(Carrier.histDist l))

/-- A closed history and its reversal have the same description. -/
theorem describe_reverse_closed {l : List P} (h : l.head? = l.getLast?) :
    describe l.reverse = describe l := by
  unfold describe
  rw [List.head?_reverse, List.getLast?_reverse, h]
  exact Prod.ext rfl (Prod.ext rfl
    (Multiset.coe_eq_coe.mpr (Carrier.history_reverse_distinctions l)))

end Histories

/-! ## The response alone does not give it -/

section Rotation

/-- The one-form `x dy − y dx` on the plane. -/
noncomputable def rot (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem rot_apply (p h : ℝ × ℝ) : rot p h = p.1 * h.2 - p.2 * h.1 := by simp [rot]

theorem rot_continuous : Continuous rot := by unfold rot; fun_prop

/-- It is natural under every rotation (and every map of determinant one). -/
theorem rot_natural (a b c d : ℝ) (hdet : a * d - b * c = 1) (p h : ℝ × ℝ) :
    rot (a * p.1 + b * p.2, c * p.1 + d * p.2) (a * h.1 + b * h.2, c * h.1 + d * h.2) =
      rot p h := by
  rw [rot_apply, rot_apply]
  linear_combination (p.1 * h.2 - p.2 * h.1) * hdet

theorem rot_segInt (p q : ℝ × ℝ) : segInt rot p q = p.1 * q.2 - p.2 * q.1 := by
  have : ∀ t : ℝ, rot (p + t • (q - p)) (q - p) = p.1 * q.2 - p.2 * q.1 := by
    intro t; rw [rot_apply]; simp; ring
  simp [segInt, this]

theorem rot_circulation : polyInt rot [(0, 0), (1, 0), (0, 1), (0, 0)] = 1 := by
  simp [polyInt, rot_segInt]

end Rotation

/-! ## Comparisons -/

section Comparisons

variable (V : Type*) [AddCommGroup V] [Module ℝ V]

/-- The description of a ratio of two comparisons. Two pairs of increments have one description when they differ by the sense of each increment and
a common dilation: before any change neither is recorded. -/
def pairSetoid : Setoid (V × V) where
  r a b := ∃ e f : ℤˣ, ∃ t : ℝ, 0 < t ∧
    b = ((((e : ℤ) : ℝ) * t) • a.1, (((f : ℤ) : ℝ) * t) • a.2)
  iseqv := by
    have sq : ∀ e : ℤˣ, ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := fun e => by
      rcases Int.units_eq_one_or e with h | h <;> simp [h]
    refine ⟨fun a => ⟨1, 1, 1, one_pos, by simp⟩, ?_, ?_⟩
    · rintro a b ⟨e, f, t, ht, rfl⟩
      refine ⟨e, f, t⁻¹, inv_pos.mpr ht, Prod.ext ?_ ?_⟩
      · simp only [smul_smul]
        rw [show ((e : ℤ) : ℝ) * t⁻¹ * (((e : ℤ) : ℝ) * t) =
          (((e : ℤ) : ℝ) * ((e : ℤ) : ℝ)) * (t⁻¹ * t) by ring, sq, inv_mul_cancel₀ ht.ne', one_mul,
          one_smul]
      · simp only [smul_smul]
        rw [show ((f : ℤ) : ℝ) * t⁻¹ * (((f : ℤ) : ℝ) * t) =
          (((f : ℤ) : ℝ) * ((f : ℤ) : ℝ)) * (t⁻¹ * t) by ring, sq, inv_mul_cancel₀ ht.ne', one_mul,
          one_smul]
    · rintro a b c ⟨e, f, t, ht, rfl⟩ ⟨e', f', t', ht', rfl⟩
      refine ⟨e' * e, f' * f, t' * t, mul_pos ht' ht, Prod.ext ?_ ?_⟩ <;>
        · simp only [smul_smul]; push_cast; congr 1; ring

end Comparisons

end QEG.PaperI.Outputs
