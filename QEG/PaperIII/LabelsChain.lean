module

public import QEG.Unification.Chain.PhaseFast
public import QEG.PaperIII.DualResponse

/-!
# Paper III, Lemma 8.14 on the chain: the directed labels of the boundary pair

From the boundary pair of the retained channel (`BoundaryTransfer`, row 3471): the source datum is carried by the
incoming amplitude and the returned datum by the outgoing one (`carries`); the incoming amplitude is `a(x + y)` and the
outgoing one `a(x − y)` with `a² = 1/2` (`incoming_eq`), so the two labels `(a, a)` and `(a, −a)` in the plane of trace
and momentum are unit, orthogonal and exchanged by the QEG.Unification.Chain.reversal (`labels_chain`).
-/

@[expose] public section

open QEG.PaperI QEG.Unification.Chain

namespace QEG.PaperIII

theorem labels_chain {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {z : ℝ} {v : RetSp} (T : BoundaryTransfer 𝒲 z v) :
    ∃ a : ℝ, (∀ x y, T.incoming.L (x, y) = a • (x + y) ∧ T.incoming.L (QEG.Unification.Chain.reversal (x, y)) = a • (x - y)) ∧
      a ^ 2 + a ^ 2 = 1 ∧ a * a + a * (-a) = 0 ∧
      (∀ x, T.transfer (T.incoming.L (x, effort z v x)) = T.incoming.L (QEG.Unification.Chain.reversal (x, effort z v x))) := by
  obtain ⟨-, a, ha, hL⟩ := T.incoming_eq h𝒲
  refine ⟨a, fun x y => ⟨hL x y, ?_⟩, by linarith, by ring, T.carries⟩
  simp only [QEG.Unification.Chain.reversal, hL, sub_eq_add_neg]

end QEG.PaperIII
