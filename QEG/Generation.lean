module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Section 3: the principle of generation

The single-substrate principle of the paper is read as one formal principle:

* **Principle of generation (PG).** The physical data of a stage are its recorded
  data, and every physical object of the stage (a comparison, a response, the
  realization of an operation, a choice between realizations) is fixed by every
  automorphism of those recorded data.

This file proves, from PG alone, the consequences of Section 3 of the paper:
uniformity before any change (Prop. 3.2), primitive congruence and the selector
lemma (Prop. 3.3), economy (Prop. 3.4), parity under unmarked reversal
(Prop. 3.6) and minimal physical closure (Thm. 3.8).
-/

namespace QEG

open Function

/-! ## Stages and the principle of generation -/

/-- The recorded data of a stage, seen through its automorphism group acting on
a space `X` of objects (presentations, increments, candidate realizations, ...).
The only thing PG uses is which transformations of `X` preserve every recorded
relation. -/
structure Stage (G : Type*) [Group G] where
  /-- The automorphisms of the complete recorded data. -/
  Aut : Subgroup G

variable {G : Type*} [Group G]

/-- **Principle of generation.** An object of `X` is *physical* at a stage when
every automorphism of the recorded data fixes it. -/
def Physical {X : Type*} [MulAction G X] (S : Stage G) (x : X) : Prop :=
  ∀ g ∈ S.Aut, g • x = x

/-! ## Proposition 3.2: before any change the substrate is uniform -/

section Uniform

variable {P : Type*}

/-- A function on presentations, acted on by relabellings of the presentations. -/
instance {Y : Type*} : MulAction (Equiv.Perm P) (P → Y) where
  smul g f := fun p => f (g⁻¹ p)
  one_smul f := by funext p; rfl
  mul_smul g h f := by funext p; simp [HSMul.hSMul, SMul.smul, mul_inv_rev, Equiv.Perm.mul_apply]

/-- Before any change nothing is recorded, so every relabelling of the
presentations is an automorphism of the (empty) recorded data. -/
def initialStage (P : Type*) : Stage (Equiv.Perm P) := ⟨⊤⟩

/-- **Proposition 3.2 (uniformity).** Before any change, every physical
function on the presentations is constant: no point is distinguished from
another. -/
theorem physical_initial_const [DecidableEq P] {Y : Type*} (f : P → Y)
    (hf : Physical (initialStage P) f) (p q : P) : f p = f q := by
  have h := hf (Equiv.swap p q) (Subgroup.mem_top _)
  have := congrFun h q
  simpa [HSMul.hSMul, SMul.smul, Equiv.swap_inv, Equiv.swap_apply_right] using this

end Uniform

/-! ## Proposition 3.3: primitive congruence and selectors -/

section Congruence

variable {X Y : Type*} [MulAction G X]

/-- Two candidates are *congruent* at a stage when an automorphism of the
recorded data carries one to the other. -/
def Congruent (S : Stage G) (a b : X) : Prop := ∃ g ∈ S.Aut, g • a = b

/-- A physical observable, i.e. an invariant function on the candidates, cannot
tell congruent candidates apart. -/
def InvariantFun (S : Stage G) (h : X → Y) : Prop := ∀ g ∈ S.Aut, ∀ a, h (g • a) = h a

/-- **Proposition 3.3 (selector lemma).** A purported selector between two
congruent realizations changes no recorded relation: every invariant observable
takes the same value on both. -/
theorem invariant_congruent (S : Stage G) {h : X → Y} (hh : InvariantFun S h)
    {a b : X} (hab : Congruent S a b) : h a = h b := by
  obtain ⟨g, hg, rfl⟩ := hab
  exact (hh g hg a).symm

/-- **Proposition 3.3 (realization).** A physical realization is a fixed point of
the automorphisms; if the candidates of an operation carry no fixed point, the
operation has no realization at that stage, and realizing it requires a new
change. -/
theorem no_physical_of_no_fixed (S : Stage G)
    (hfix : ∀ x : X, ∃ g ∈ S.Aut, g • x ≠ x) (x : X) : ¬ Physical S x := by
  intro hx
  obtain ⟨g, hg, hne⟩ := hfix x
  exact hne (hx g hg)

end Congruence

/-! ## Proposition 3.6: unmarked reversal makes the comparison even -/

section Parity

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Increments form a real vector space (composition of changes and exact refinement) and are acted on by its automorphisms; comparisons
`F : V → ℝ` are acted on by precomposition. -/
instance : MulAction (V ≃ₗ[ℝ] V) (V → ℝ) where
  smul g F := fun v => F (g.symm v)
  one_smul F := by funext v; rfl
  mul_smul g h F := by funext v; rfl

/-- Reversal of every increment, `v ↦ -v`. -/
def reversal : V ≃ₗ[ℝ] V := LinearEquiv.neg ℝ

/-- **Proposition 3.6 (parity).** If the count of distinctions does not orient
histories, reversal is an automorphism of the recorded data, and every physical
comparison is even. -/
theorem physical_even (S : Stage (V ≃ₗ[ℝ] V)) (hrev : (reversal : V ≃ₗ[ℝ] V) ∈ S.Aut)
    (F : V → ℝ) (hF : Physical S F) (v : V) : F (-v) = F v := by
  have h := congrFun (hF _ hrev) v
  simpa [HSMul.hSMul, SMul.smul, reversal] using h

end Parity

/-! ## Proposition 3.4: economy -/

section Economy

/-- A history of recorded data: the data recorded after `n` changes. Recorded
data accumulate: a change adds distinctions and removes none. -/
structure History (D : Type*) where
  recorded : ℕ → Set D
  mono : Monotone recorded

variable {D A : Type*}

/-- An operation with a finite set of recorded inputs. By PG its realization is
a function of those inputs alone: a dependence on any other datum would make that
datum an input. -/
structure Operation (D A : Type*) where
  inputs : Set D
  realize : A

/-- The operation is available at stage `n` when all its inputs are recorded. -/
def Operation.Available (H : History D) (Φ : Operation D A) (n : ℕ) : Prop :=
  Φ.inputs ⊆ H.recorded n

/-- Once available, an operation stays available. -/
theorem Operation.available_mono (H : History D) (Φ : Operation D A) {n m : ℕ}
    (hnm : n ≤ m) (h : Φ.Available H n) : Φ.Available H m :=
  h.trans (H.mono hnm)

open Classical in
/-- **Proposition 3.4 (economy).** If an operation is ever available, there is a
first stage at which it is, and its realization is the same at every later
stage: the structure is realized at the lowest order at which it is nontrivial. -/
theorem economy (H : History D) (Φ : Operation D A) (h : ∃ n, Φ.Available H n) :
    ∃ n₀, Φ.Available H n₀ ∧ (∀ m, Φ.Available H m → n₀ ≤ m) := by
  refine ⟨Nat.find h, Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩


/-- A rule of realization applied to the recorded data. A set `I` of data is a
*support* of the rule when the realization depends only on the recorded data in
`I`. By PG the inputs of an operation are a support: a dependence on any other
recorded datum would make that datum an input. -/
def IsSupport (real : Set D → A) (I : Set D) : Prop :=
  ∀ S T : Set D, S ∩ I = T ∩ I → real S = real T

/-- **Proposition 3.4 (economy, stability).** If a rule of realization has a
support `I`, then from the first stage at which `I` is recorded on, the
realization at every later stage is the one at that first stage: later
distinctions that are not inputs do not change it. -/
theorem economy_stable (H : History D) (real : Set D → A) {I : Set D}
    (hI : IsSupport real I) {n₀ : ℕ} (h₀ : I ⊆ H.recorded n₀) {m : ℕ} (hm : n₀ ≤ m) :
    real (H.recorded m) = real (H.recorded n₀) := by
  apply hI
  rw [Set.inter_eq_right.mpr (h₀.trans (H.mono hm)), Set.inter_eq_right.mpr h₀]

end Economy

/-! ## Theorem 3.8: minimal physical closure -/

section MinimalClosure

variable {A : Type*} [MulAction G A]

/-- Candidate realizations of an operation, graded (by number of changes, number
of poles, ...). A grade is *closed* when it realizes the operation. A grade is
*determined* when its closed candidates form a single congruence class: no
continuous invariant (coupling) is left that the recorded inputs do not fix. -/
structure GradedCandidates (S : Stage G) (A : Type*) [MulAction G A] where
  grade : A → ℕ
  closed : ℕ → Prop
  /-- Factor property: every candidate of a grade above a closed grade is a
  candidate of that closed grade together with independently selectable
  coordinates, so it is not determined by the recorded inputs. -/
  factor : ∀ k k', closed k → k < k' →
    ∀ a, grade a = k' → ∃ b, grade b = k' ∧ ¬ Congruent S a b

/-- A candidate is *primitive* when it is of a closed grade and every
other candidate of its grade is congruent to it. -/
def Primitive {S : Stage G} (C : GradedCandidates S A) (a : A) : Prop :=
  C.closed (C.grade a) ∧ ∀ b, C.grade b = C.grade a → Congruent S a b

/-- **Theorem 3.8 (minimal physical closure).** A primitive realization lies in
the first closed grade: no candidate of a grade above a closed grade is
determined by the recorded inputs. -/
theorem primitive_grade_le {S : Stage G} (C : GradedCandidates S A) {a : A}
    (ha : Primitive C a) {k : ℕ} (hk : C.closed k) : C.grade a ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b, hb, hnc⟩ := C.factor k (C.grade a) hk hlt a rfl
  exact hnc (ha.2 b hb)


/-! ## Theorem 3.8, determined grades

A grade is *determined* when its realizations carry no continuous invariant
(finitely many congruence classes, as the quadratic level by Sylvester's law of
inertia). This is the form used in the applications: a primitive realization lies
in a closed, determined grade, and the factor property makes every grade above a
closed grade undetermined. -/

/-- A grading of candidate realizations, with closed and determined grades and the
factor property. -/
structure ClosureGrading (A : Type*) where
  grade : A → ℕ
  closed : ℕ → Prop
  determined : ℕ → Prop
  /-- Factor property: above a closed grade, independently selectable coordinates
  leave a continuous invariant, so the grade is not determined. -/
  factor : ∀ k k', closed k → k < k' → ¬ determined k'

/-- A realization is primitive when its grade is closed and determined. -/
def ClosureGrading.Primitive {A : Type*} (C : ClosureGrading A) (a : A) : Prop :=
  C.closed (C.grade a) ∧ C.determined (C.grade a)

/-- **Theorem 3.8 (minimal physical closure).** A primitive realization lies at or
below every closed grade: it is in the first closed grade. -/
theorem ClosureGrading.primitive_le {A : Type*} (C : ClosureGrading A) {a : A}
    (ha : C.Primitive a) {k : ℕ} (hk : C.closed k) : C.grade a ≤ k := by
  by_contra hlt
  rw [not_le] at hlt
  exact C.factor k (C.grade a) hk hlt ha.2

end MinimalClosure

end QEG
