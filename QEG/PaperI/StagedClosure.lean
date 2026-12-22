module

public import QEG.PaperI.Closure

@[expose] public section

/-!
# Paper I, Theorem «Minimal physical closure», part (ii), on the stages of the carrier

The proof of part (ii) excludes a realization above the first closed grade by the selector clause:
the extra coordinates are fixed by no recorded or generated datum. This file carries out that
argument on the stages of the `Carrier`.

* `StagedOperation`: a primitive operation whose candidates carry a canonical grading, read on the
  stages of the carrier. A candidate *realized at stage `n`* is a realization of the operation that
  is physical at that stage (fixed by the automorphisms of its complete recorded data) and whose
  grade is at most `n`. The grade counts the elementary changes that first generate it (clause (d)),
  so it requires that many recorded distinctions. Its clauses are:
  - closure: a closed level `j` has a realization physical at stage `j` (Definition «Φ-closed
    level»);
  - clause (b): two realizations of the operation at the same stage are related by an automorphism
    of the complete recorded data, so they are the same physical state;
  - the grading is canonical: invariant under the relabellings.
* `realizedAt_mono`: clause (c), a realization persists to every later stage (the automorphism
  groups decrease, `Carrier.aut_antitone`).
* `StagedOperation.first_closed`: a realization at a stage after the first closed grade is at that
  grade, so it is primitive unmarked (`primitiveUnmarked_of_realized`).
-/

namespace QEG.PaperI

open QEG

variable (C : Carrier) (A : Type*) [MulAction C.G A]

/-- **A primitive operation read on the stages of the carrier.** -/
structure StagedOperation where
  Gr : Graded A
  /-- The grading is canonical: invariant under the relabellings. -/
  gr_inv : ∀ (g : C.G) (a : A), Gr.gr (g • a) = Gr.gr a
  /-- The realizations of the operation. -/
  Real : Set A
  /-- Definition «Φ-closed level»: when the level `𝔉_j`, `j > 0`, is closed, the operation has a
  realization using the first `j` levels, physical at stage `j`: its grade is a closed positive grade
  at most `j`. -/
  closed_realized : ∀ j, 0 < j → Gr.closed j → ∃ a ∈ Real, Gr.gr a ≤ j ∧ 0 < Gr.gr a ∧
    Gr.closed (Gr.gr a) ∧ Physical (C.stage j) a
  /-- Clause (b): two realizations at one stage (physical there, of grade at most its count) are
  related by an automorphism of its complete recorded data. -/
  congruent : ∀ n a b, a ∈ Real → b ∈ Real → Physical (C.stage n) a → Physical (C.stage n) b →
    Gr.gr a ≤ n → Gr.gr b ≤ n → ∃ g ∈ C.Aut n, g • a = b

variable {C A}

namespace StagedOperation

variable (Op : StagedOperation C A)

/-- A candidate realized at stage `n`: a realization, physical at stage `n`, whose grade is at most
the number `n` of recorded distinctions (clause (d)). -/
def realizedAt (n : ℕ) (a : A) : Prop := a ∈ Op.Real ∧ Physical (C.stage n) a ∧ Op.Gr.gr a ≤ n

/-- **Clause (c): a realization persists to every later stage.** -/
theorem realizedAt_mono {m n : ℕ} (h : m ≤ n) {a : A} (ha : Op.realizedAt m a) :
    Op.realizedAt n a :=
  ⟨ha.1, fun g hg => ha.2.1 g (C.aut_antitone h hg), ha.2.2.trans h⟩

open Classical in
/-- **Theorem «Minimal physical closure», part (ii), on the stages.** If some level is closed, a
realization at a stage after the first closed grade `j_*` is at grade `j_*`. -/
theorem first_closed (hne : ∃ j, 0 < j ∧ Op.Gr.closed j) {n : ℕ}
    (hn : Nat.find hne ≤ n) {a : A} (ha : Op.realizedAt n a) :
    Op.Gr.gr a = Nat.find hne := by
  obtain ⟨hpos, hcl⟩ := Nat.find_spec hne
  obtain ⟨b, hbR, hble, hbpos, hbcl, hbph⟩ := Op.closed_realized _ hpos hcl
  have hbgr : Op.Gr.gr b = Nat.find hne :=
    le_antisymm hble (Nat.find_min' hne ⟨hbpos, hbcl⟩)
  have hb : Op.realizedAt (Nat.find hne) b := ⟨hbR, hbph, hble⟩
  have hb' := Op.realizedAt_mono hn hb
  obtain ⟨g, -, hg⟩ := Op.congruent n b a hb'.1 ha.1 hb'.2.1 ha.2.1 hb'.2.2 ha.2.2
  rw [← hg, Op.gr_inv, hbgr]

open Classical in
/-- **The realization is primitive unmarked**: it is at the first closed grade, so it is closed,
positive, and above no lower closed grade (Definition «Φ-closed level»). -/
theorem primitiveUnmarked_of_realized (hne : ∃ j, 0 < j ∧ Op.Gr.closed j) {n : ℕ}
    (hn : Nat.find hne ≤ n) {a : A} (ha : Op.realizedAt n a) : Op.Gr.PrimitiveUnmarked a := by
  have hgr := Op.first_closed hne hn ha
  obtain ⟨hpos, hcl⟩ := Nat.find_spec hne
  refine ⟨hgr ▸ hcl, hgr ▸ hpos, fun j hj hlt hjc => absurd hlt ?_⟩
  rw [hgr, not_lt]
  exact Nat.find_min' hne ⟨hj, hjc⟩

end StagedOperation

end QEG.PaperI
