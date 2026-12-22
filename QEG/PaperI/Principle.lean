module

public import QEG.Principle.SingleSubstrate
public import QEG.StaticReturn

/-!
# Paper I, §2: the single substrate and its consequences

Paper I has one principle, *there is exactly one substrate, prior to everything*. A description
of the substrate is a presentation of it, and a change is what makes two descriptions distinct.
The postulate itself is `World.SingleSubstrate` (`FirstCause.lean`). This module describes the record of
the successive changes and proves properties of it.

**The record.** A `Carrier` consists of a group `G` of relabellings of presentations, a
type `Dist` of recorded distinctions on which the relabellings act by transport, and the
sequence `chg : ℕ → Dist` of the distinctions produced by the successive changes. The principle
says that the substrate is the only bearer and that its data are the distinctions produced by
changes; so the complete data after `n` changes are the first `n` recorded distinctions, nothing
else (`record`), and the automorphisms of the stage are the relabellings that fix them
(`Aut`). The orientation of histories and the common dilation of increments act on presentations
and increments, not on recorded distinctions: a distinction records *that* two descriptions are
distinct, a datum that carries neither an orientation nor a scale. The symmetries of a stage are
therefore `G × ℤˣ × ℚˣ` (relabelling, orientation, dilation), acting on the record through `G`.

From this reading:

* (a) `aut_zero`: before any change every relabelling is an automorphism, and a physical function
  on presentations is constant (`uniform_presentations`);
* (b) `selector`, `physical_iff_generated`: primitive congruence and the selector clause;
* (c) `aut_antitone`, `descriptions_card`, `refinement_records_nothing`: the order of changes,
  `n + 1` descriptions after `n` changes, and exact refinement records no new distinction;
* (e) `history_reverse_distinctions`, `reversal_fixes`: a history and its reversal record the same
  distinctions, so reversal is unmarked;
* (f) `dilation_fixes`: a common dilation changes no recorded distinction (no dimensional ruler);
* `toSingleSubstrate`: the clauses of `Principle.SingleSubstrate` hold for this record. That
  orientation and dilation act trivially on recorded distinctions is part of the definition of the
  action, not a theorem.
-/

@[expose] public section

namespace QEG.PaperI

open QEG QEG.Readings QEG.Principle

/-- **The record of changes** of the substrate: a group of relabellings of its presentations, the type
of its recorded distinctions, and the distinction produced by each change. -/
structure Carrier where
  /-- The relabellings of presentations. -/
  G : Type
  [grp : Group G]
  /-- The presentations of the substrate. -/
  Pres : Type
  [actP : MulAction G Pres]
  /-- The recorded distinctions (relations internal to the substrate). -/
  Dist : Type
  [actD : MulAction G Dist]
  /-- The distinction produced by the `i`-th change. -/
  chg : ℕ → Dist

attribute [instance] Carrier.grp Carrier.actP Carrier.actD

namespace Carrier

variable (C : Carrier)

/-- **Recorded data only (a).** The complete data after `n` changes: the distinctions produced by
the first `n` changes, and nothing else. -/
def record (n : ℕ) : ℕ → Option C.Dist := fun i => if i < n then some (C.chg i) else none

/-- The automorphisms of the stage after `n` changes: the relabellings fixing its complete data. -/
def Aut (n : ℕ) : Subgroup C.G := MulAction.stabilizer C.G (C.record n)

/-- The stage after `n` changes. -/
def stage (n : ℕ) : Stage C.G := stageOf C.G (C.record n)

theorem mem_Aut (n : ℕ) (g : C.G) : g ∈ C.Aut n ↔ ∀ i < n, g • C.chg i = C.chg i := by
  unfold Aut
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h i hi
    have := congrFun h i
    simp only [record, Pi.smul_apply, hi, if_true, Option.smul_some] at this
    exact Option.some_injective _ this
  · intro h
    funext i
    simp only [record, Pi.smul_apply]
    split_ifs with hi
    · rw [Option.smul_some, h i hi]
    · rfl

/-! ## (a) Before any change the substrate is uniform -/

/-- **(a)** Before any change nothing is recorded: every relabelling is an automorphism. -/
theorem aut_zero : C.Aut 0 = ⊤ := by
  ext g; simp [mem_Aut]

/-- **(a)** Before any change, a physical object is fixed by every relabelling. -/
theorem physical_zero_iff {X : Type*} [MulAction C.G X] (x : X) :
    Physical (C.stage 0) x ↔ ∀ g : C.G, g • x = x := by
  have hS : (C.stage 0).Aut = ⊤ := C.aut_zero
  constructor
  · intro hx g; exact hx g (by rw [hS]; trivial)
  · intro hx g _; exact hx g

/-- **(a) Uniformity.** When the relabellings act transitively on presentations, a physical
function on presentations at the unmarked stage takes one value: no point is distinguished. -/
theorem uniform_presentations [MulAction.IsPretransitive C.G C.Pres] {Y : Type*}
    (f : C.Pres → Y) (hf : ∀ (g : C.G) (p : C.Pres), f (g • p) = f p) (p q : C.Pres) :
    f p = f q := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq C.G p q
  exact (hf g p).symm

/-! ## (b) Primitive congruence and the selector clause -/

/-- **(b)** The physical objects of a stage are exactly those generated from its record by a
label-free rule. -/
theorem physical_iff_generated {X : Type*} [MulAction C.G X] (n : ℕ) (x : X) :
    Physical (C.stage n) x ↔ Generated C.G (C.record n) x :=
  Readings.physical_iff_generated _ _

/-- **(b) Selector clause.** An invariant observable takes one value on a congruence class: a
purported selector that changes no recorded relation is physically redundant. -/
theorem selector {X Y : Type*} [MulAction C.G X] (n : ℕ) {h : X → Y}
    (hh : InvariantFun (C.stage n) h) {a b : X} (hab : Congruent (C.stage n) a b) : h a = h b :=
  invariant_congruent _ hh hab

/-! ## (c) Order of changes -/

/-- **(c)** Each change adds a description: the automorphism groups decrease. -/
theorem aut_antitone {m n : ℕ} (h : m ≤ n) : C.Aut n ≤ C.Aut m := fun g hg =>
  (C.mem_Aut m g).mpr fun i hi => (C.mem_Aut n g).mp hg i (lt_of_lt_of_le hi h)

/-- **(c)** After `n` changes the substrate admits `n + 1` descriptions: the records after
`0, 1, …, n` changes, which are pairwise distinct. -/
theorem descriptions_card (n : ℕ) :
    Set.InjOn C.record (Set.Iic n) ∧ (Finset.range (n + 1)).card = n + 1 := by
  refine ⟨fun a _ b _ hab => ?_, Finset.card_range _⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := congrFun hab a; simp [record, h] at this
  · have := congrFun hab b; simp [record, h] at this

/-- **(c)** The stages are well-ordered by the number of distinctions they record. -/
theorem stages_wellOrdered : WellFounded (fun m n : ℕ => m < n) := wellFounded_lt

/-- **(c) Exact refinement.** The composite of an increment with an equal copy of itself records
no independent distinction: every relabelling fixing the increment fixes the composite. -/
theorem refinement_records_nothing {V : Type*} [AddMonoid V] [DistribMulAction C.G V] (v : V) :
    MulAction.stabilizer C.G v ≤ MulAction.stabilizer C.G (v + v) := fun g hg => by
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  rw [smul_add, hg]

/-! ## (e) Reflexivity: reversal is unmarked -/

/-- The distinctions recorded along a history (a finite sequence of presentations): the unordered
pairs of consecutive presentations. -/
def histDist {P : Type*} : List P → List (Sym2 P)
  | [] => []
  | [_] => []
  | p :: q :: l => s(p, q) :: histDist (q :: l)

theorem histDist_append_pair {P : Type*} (l : List P) (p q : P) :
    histDist (l ++ [p, q]) = histDist (l ++ [p]) ++ [s(p, q)] := by
  induction l with
  | nil => simp [histDist]
  | cons a l ih =>
    cases l with
    | nil => simp [histDist]
    | cons b l => simp only [List.cons_append] at ih ⊢; simp [histDist, ih]

theorem histDist_reverse {P : Type*} (l : List P) : histDist l.reverse = (histDist l).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b rest =>
      rw [show (a :: b :: rest).reverse = rest.reverse ++ [b, a] by simp]
      rw [histDist_append_pair, show rest.reverse ++ [b] = (b :: rest).reverse by simp, ih]
      rw [show histDist (a :: b :: rest) = s(a, b) :: histDist (b :: rest) from rfl,
        List.reverse_cons, Sym2.eq_swap]

/-- **(e)** A history and its reversal record the same distinctions: the order of changes counts
distinctions and does not orient histories. -/
theorem history_reverse_distinctions {P : Type*} (l : List P) :
    (histDist l.reverse).Perm (histDist l) := by
  rw [histDist_reverse]; exact List.reverse_perm _

/-- The symmetries of a stage: relabelling, orientation of histories, dilation of increments. -/
abbrev Sym := C.G × ℤˣ × ℚˣ

/-- Recorded distinctions carry neither an orientation nor a scale: the symmetries act on them
through the relabelling. -/
instance : MulAction C.Sym C.Dist where
  smul s d := s.1 • d
  one_smul d := one_smul C.G d
  mul_smul s t d := mul_smul s.1 t.1 d

theorem sym_smul_dist (s : C.Sym) (d : C.Dist) : s • d = s.1 • d := rfl

/-- The unmarked reversal of histories. -/
def reversal : C.Sym := (1, -1, 1)

/-- A common dilation of increments by a nonzero rational factor. -/
def dilation : ℚˣ →* C.Sym := MonoidHom.inr _ _ |>.comp (MonoidHom.inr _ _)

/-- The complete data after `n` changes, acted on by the symmetries of a stage. -/
def symRecord (n : ℕ) : ℕ → Option C.Dist := C.record n

/-- **(e)** Reversal fixes every record. -/
theorem reversal_fixes (n : ℕ) : C.reversal • C.symRecord n = C.symRecord n := by
  funext i
  simp only [Pi.smul_apply, symRecord, record]
  split_ifs
  · rw [Option.smul_some, sym_smul_dist]; simp [reversal]
  · rfl

/-- **(f) No dimensional ruler.** A common dilation of increments fixes every record. -/
theorem dilation_fixes (n : ℕ) (c : ℚˣ) : C.dilation c • C.symRecord n = C.symRecord n := by
  funext i
  simp only [Pi.smul_apply, symRecord, record]
  split_ifs
  · rw [Option.smul_some, sym_smul_dist]; simp [dilation]
  · rfl

/-- **The clauses of the principle are derived.** The record tower of a carrier satisfies every
clause of `Principle.SingleSubstrate`: uniformity (a), accumulation (c), unmarked reversal (e) and
the absence of a dimensional ruler (f). -/
def toSingleSubstrate : SingleSubstrate C.Sym (ℕ → Option C.Dist) where
  record := C.symRecord
  uniform g := by
    funext i; simp [symRecord, record]
  accumulate n g h := by
    funext i
    have hi := congrFun h i
    simp only [Pi.smul_apply, symRecord, record] at hi ⊢
    split_ifs with h1
    · have h2 : i < n + 1 := by omega
      simp only [h2, if_true] at hi
      exact hi
    · rfl
  reversal := C.reversal
  reversal_fixes := C.reversal_fixes
  dilation := C.dilation
  dilation_fixes := C.dilation_fixes

/-! ## Primitive internality and congruence (Prop. «Primitive internality and congruence»,
Corollaries on admissible weights and on primitive extensions, «Stage-wise naturality») -/

variable {n : ℕ}

/-- A constructed operation is a datum of the stage; it is physical (generated from the record)
exactly when it is equivariant under the automorphisms of the stage. Relabellings act on
operations by conjugation. -/
theorem operation_physical_iff {X Y : Type*} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y) :
    (∀ g ∈ (C.stage n).Aut, (fun x => g • Φ (g⁻¹ • x)) = Φ) ↔
      ∀ g ∈ (C.stage n).Aut, ∀ x, Φ (g • x) = g • Φ x := by
  constructor
  · intro h g hg x
    have := congrFun (h g hg) (g • x)
    simp only [inv_smul_smul] at this
    exact this.symm
  · intro h g hg
    funext x
    rw [h g⁻¹ (inv_mem hg) x, smul_inv_smul]

/-- **Primitive internality and congruence.** A physical (equivariant) operation sends complete
input tuples related by an automorphism of all data to outputs related by the same automorphism;
in particular congruent inputs give congruent outputs. -/
theorem internality {X Y : Type*} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y)
    (hΦ : ∀ g ∈ (C.stage n).Aut, ∀ x, Φ (g • x) = g • Φ x) {x y : X}
    (hxy : Congruent (C.stage n) x y) : Congruent (C.stage n) (Φ x) (Φ y) := by
  obtain ⟨g, hg, rfl⟩ := hxy
  exact ⟨g, hg, (hΦ g hg x).symm⟩

/-- The componentwise case: the product of relabellings acts diagonally on tuples. -/
theorem internality_tuple {ι X Y : Type*} [MulAction C.G X] [MulAction C.G Y]
    (Φ : (ι → X) → Y) (hΦ : ∀ g ∈ (C.stage n).Aut, ∀ x, Φ (g • x) = g • Φ x) {x y : ι → X}
    (hxy : ∃ g ∈ (C.stage n).Aut, ∀ i, g • x i = y i) :
    Congruent (C.stage n) (Φ x) (Φ y) := by
  obtain ⟨g, hg, h⟩ := hxy
  refine ⟨g, hg, ?_⟩
  rw [← hΦ g hg x]; congr 1; funext i; exact h i

/-- **Corollary (admissible primitive weights descend).** A scalar weight is an operation with
values in recorded scalars, on which relabellings act trivially; it takes one value on a
congruence class. -/
theorem weight_descends {X : Type*} [MulAction C.G X] (w : X → ℝ)
    (hw : ∀ g ∈ (C.stage n).Aut, ∀ x, w (g • x) = w x) {x y : X}
    (hxy : Congruent (C.stage n) x y) : w x = w y :=
  invariant_congruent _ hw hxy

/-- **Corollary (every primitive extension is recorded carrier data).** A coordinate that is not
fixed by the automorphisms of the complete data either takes two values on one congruence class,
and then it is not physical (it would be an external datum), or it is fixed, and then it is
generated from the record. -/
theorem extension_recorded {X : Type*} [MulAction C.G X] (x : X) :
    (∃ g ∈ (C.stage n).Aut, g • x ≠ x) ∨ Generated C.G (C.record n) x := by
  by_cases h : Physical (C.stage n) x
  · exact Or.inr ((C.physical_iff_generated n x).mp h)
  · left
    unfold Physical at h
    push Not at h
    exact h

/-- **Corollary (stage-wise naturality is derived).** A coefficient, tensor or projector built at
a stage is a datum of the stage; it is fixed by the automorphisms acting by conjugation exactly
when it is equivariant. -/
theorem naturality {X Y : Type*} [MulAction C.G X] [MulAction C.G Y] (Φ : X → Y) :
    (∀ g ∈ (C.stage n).Aut, (fun x => g • Φ (g⁻¹ • x)) = Φ) ↔
      ∀ g ∈ (C.stage n).Aut, ∀ x, Φ (g • x) = g • Φ x :=
  C.operation_physical_iff Φ

end Carrier

end QEG.PaperI
