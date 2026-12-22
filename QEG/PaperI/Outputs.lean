module

public import QEG.PaperI.Bridge
public import QEG.PaperI.Comparison

/-!
# Paper I: descriptions of histories

* What a history records is its initial state, its final state and the distinctions it traverses
  (`HistDesc`, `describe`). A history with distinct ends is oriented by them; a closed history and its
  reversal have one description (`describe_reverse_closed`).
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

end QEG.PaperI.Outputs
