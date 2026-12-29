module

public import Mathlib

/-!
# Regional mediation of the infinitesimal QEG response (Paper V, Corollary 14.12)

The infinitesimal response of a finite-range Hamiltonian at a site is a sum of contributions of the terms that meet
the site; each term depends only on the data on its support, and every support meeting the site lies within the
interaction range `R` of it. Hence (`finite_range_mediation`): if two configurations agree on the ball of radius `R`
around the site (the collar of the text), their responses at the site agree. This is regional mediation in the sense
of a previous manuscript of the author (Paper I, Definition 4.11, `QEG.PaperI.Reciprocity.RegionalMediation`); its
Theorem 4.12 (`mediation_germ_local`, `mediation_finite_order`, Paper I row 2017, F) then gives germ locality and the
locally finite-order continuum representative.
-/

@[expose] public section

namespace QEG.PaperVN.Mediation

variable {V D R' : Type*} [AddCommMonoid R']

/-- **Regional mediation of a finite-range response.** Let `T` be a finite family of term supports, `φ X G` the
contribution of the term on `X`, depending only on `G` on `X`, and suppose every support meeting `v` lies in the
set `B` (the collar around `v`). Two configurations agreeing on `B` have the same response at `v`. -/
theorem finite_range_mediation (T : Finset (Set V)) (φ : Set V → (V → D) → R') (v : V) (B : Set V)
    (hloc : ∀ X ∈ T, ∀ G G' : V → D, (∀ y ∈ X, G y = G' y) → φ X G = φ X G')
    (hrange : ∀ X ∈ T, v ∈ X → X ⊆ B) [DecidablePred (fun X : Set V => v ∈ X)] {G G' : V → D}
    (hGG' : ∀ y ∈ B, G y = G' y) :
    ∑ X ∈ T.filter (fun X => v ∈ X), φ X G = ∑ X ∈ T.filter (fun X => v ∈ X), φ X G' := by
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [Finset.mem_filter] at hX
  exact hloc X hX.1 G G' fun y hy => hGG' y (hrange X hX.1 hX.2 hy)

end QEG.PaperVN.Mediation
