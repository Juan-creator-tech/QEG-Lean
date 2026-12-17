module

public import QEG.Readings

/-!
# Paper I: the single-substrate principle as a structure

Paper I has one postulate, *there is exactly one substrate, prior to everything*, and derives
from it the clauses (a)–(f) of its Proposition on the consequences of the single substrate. This
module bundles those clauses into the structure `SingleSubstrate` and reads every physical
identification as a forced choice.

The structure. A group `G` of relabellings of presentations acts on the space `R` of complete
records. After `n` changes the complete record is `record n` (order of changes, (c)); before any
change every relabelling fixes it (uniformity, (a)); an automorphism of a later record is an
automorphism of every earlier one, since each change adds a description to those already admitted
(c); the unmarked reversal of histories (e) and the common dilation of increments (no dimensional
ruler, (f)) change no recorded relation. The stage after `n` changes is the stabilizer of its
complete record (recorded data only, (a)), and an object is physical at that stage when every
automorphism fixes it (primitive congruence and the selector clause, (b)); by
`Readings.physical_iff_generated` this is the same as being generated from the record by a
label-free rule.

Consequences (`SingleSubstrate.*`): the initial stage has every relabelling as automorphism and
its physical objects are fixed by all of `G`; the automorphism groups decrease and physical
objects persist; an invariant selector takes one value on a congruence class; an object on which
the reversal acts as `-1` is zero; an object on which dilations act with a nonzero weight is zero.

Forced identifications. `Forced S Compat a₀` says that `a₀` is physical at `S`, satisfies the
compatibility conditions `Compat`, and is the only candidate that does both; it is proved by
contradiction (`forced_of_contradiction`) and is generated from the record (`Forced.generated`).
`MinimallyForced` adds a grade: `a₀` has the least grade among physical compatible candidates and
is the only one at that grade (minimality, clause (c)).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Readings

/-- The single-substrate principle: clauses (a), (c), (e), (f) on the tower of complete records;
clause (b) is the definition of `Physical` at the stages `stageOf G (record n)`. -/
structure SingleSubstrate (G : Type*) [Group G] (R : Type*) [MulAction G R] where
  /-- (c) The complete record after `n` changes. -/
  record : ℕ → R
  /-- (a) Before any change nothing is recorded: every relabelling fixes the initial record. -/
  uniform : ∀ g : G, g • record 0 = record 0
  /-- (c) Each change adds a description: an automorphism of a later record fixes the earlier. -/
  accumulate : ∀ n (g : G), g • record (n + 1) = record (n + 1) → g • record n = record n
  /-- (e) The unmarked reversal of histories. -/
  reversal : G
  /-- (e) The order of changes counts distinctions and does not orient histories. -/
  reversal_fixes : ∀ n, reversal • record n = record n
  /-- (f) The common dilation of increments by a nonzero rational factor. -/
  dilation : ℚˣ →* G
  /-- (f) No dimensional ruler: a common dilation changes no recorded relation. -/
  dilation_fixes : ∀ n c, dilation c • record n = record n

namespace SingleSubstrate

variable {G : Type*} [Group G] {R : Type*} [MulAction G R] (U : SingleSubstrate G R)

/-- The stage after `n` changes: its automorphisms are the stabilizer of the complete record. -/
def stage (n : ℕ) : Stage G := stageOf G (U.record n)

theorem mem_stage (n : ℕ) (g : G) : g ∈ (U.stage n).Aut ↔ g • U.record n = U.record n :=
  MulAction.mem_stabilizer_iff

/-- (a) Before any change every relabelling is an automorphism. -/
theorem stage_zero : (U.stage 0).Aut = ⊤ := by
  ext g; simp [mem_stage, U.uniform]

/-- (c) The automorphism groups decrease along the order of changes. -/
theorem stage_antitone {m n : ℕ} (h : m ≤ n) : (U.stage n).Aut ≤ (U.stage m).Aut := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact fun g hg => ih ((U.mem_stage _ g).mpr (U.accumulate _ g hg))

variable {X : Type*} [MulAction G X]

/-- A physical object stays physical at every later stage. -/
theorem physical_persists {m n : ℕ} (h : m ≤ n) {x : X} (hx : Physical (U.stage m) x) :
    Physical (U.stage n) x := fun g hg => hx g (U.stage_antitone h hg)

/-- (a) The physical objects of the initial stage are fixed by every relabelling. -/
theorem physical_zero_iff (x : X) : Physical (U.stage 0) x ↔ ∀ g : G, g • x = x := by
  constructor
  · intro hx g; exact hx g (by rw [U.stage_zero]; trivial)
  · intro hx g _; exact hx g

/-- (b) The physical objects of a stage are exactly those generated from its record. -/
theorem physical_iff_generated' (n : ℕ) (x : X) :
    Physical (U.stage n) x ↔ Generated G (U.record n) x :=
  physical_iff_generated _ _

/-- (b) Selector clause: an invariant selector takes one value on a congruence class. -/
theorem selector {Y : Type*} (n : ℕ) {h : X → Y} (hh : InvariantFun (U.stage n) h) {a b : X}
    (hab : Congruent (U.stage n) a b) : h a = h b :=
  invariant_congruent _ hh hab

/-- (e) An object on which the unmarked reversal acts as `-1` is not physical unless it is `0`. -/
theorem reversal_odd_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [MulAction G V] (n : ℕ)
    (hrev : ∀ v : V, U.reversal • v = -v) {v : V} (hv : Physical (U.stage n) v) : v = 0 := by
  have h := hv U.reversal ((U.mem_stage n _).mpr (U.reversal_fixes n))
  rw [hrev] at h
  have : (2 : ℝ) • v = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
  exact (smul_eq_zero.mp this).resolve_left two_ne_zero

/-- (f) No dimensional ruler: an object on which dilations act with weight `k ≠ 0` is not
physical unless it is `0`. -/
theorem dilation_weight_zero {V : Type*} [AddCommGroup V] [Module ℝ V] [MulAction G V] (n : ℕ)
    {k : ℤ} (hk : k ≠ 0)
    (hdil : ∀ (c : ℚˣ) (v : V), U.dilation c • v = (((c : ℚ) : ℝ) ^ k) • v)
    {v : V} (hv : Physical (U.stage n) v) : v = 0 := by
  let c : ℚˣ := Units.mk0 2 two_ne_zero
  have h := hv (U.dilation c) ((U.mem_stage n _).mpr (U.dilation_fixes n c))
  rw [hdil] at h
  have hne : (((c : ℚ) : ℝ) ^ k) ≠ 1 := by
    simp only [c, Units.val_mk0]
    push_cast
    intro h1
    have := (zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).mp h1
    exact hk this
  have : (((c : ℚ) : ℝ) ^ k - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

end SingleSubstrate

/-! ## Forced identifications -/

section Forced

variable {G : Type*} [Group G] {A : Type*} [MulAction G A]

/-- An identification is *forced* at a stage when `a₀` is physical, satisfies the compatibility
conditions, and is the only candidate that does both. -/
def Forced (S : Stage G) (Compat : A → Prop) (a₀ : A) : Prop :=
  Physical S a₀ ∧ Compat a₀ ∧ ∀ a, Physical S a → Compat a → a = a₀

/-- Proof by contradiction: a physical compatible candidate different from `a₀` is impossible. -/
theorem forced_of_contradiction {S : Stage G} {Compat : A → Prop} {a₀ : A}
    (h₀ : Physical S a₀) (hc : Compat a₀)
    (h : ∀ a, Physical S a → Compat a → a ≠ a₀ → False) : Forced S Compat a₀ :=
  ⟨h₀, hc, fun a ha hca => by by_contra hne; exact h a ha hca hne⟩

theorem Forced.unique {S : Stage G} {Compat : A → Prop} {a₀ a₁ : A} (h₀ : Forced S Compat a₀)
    (h₁ : Forced S Compat a₁) : a₀ = a₁ :=
  h₀.2.2 a₁ h₁.1 h₁.2.1 |>.symm

/-- A forced object is generated from the complete record by a label-free rule. -/
theorem Forced.generated {R : Type*} [MulAction G R] {r : R} {Compat : A → Prop} {a₀ : A}
    (h : Forced (stageOf G r) Compat a₀) : Generated G r a₀ :=
  (physical_iff_generated r a₀).mp h.1

/-- A forced identification stays forced at a later stage of a single substrate when the later
stage admits no new physical compatible candidate. -/
theorem Forced.persists {R : Type*} [MulAction G R] (U : SingleSubstrate G R) {m n : ℕ}
    (hmn : m ≤ n) {Compat : A → Prop} {a₀ : A} (h : Forced (U.stage m) Compat a₀)
    (hnew : ∀ a, Physical (U.stage n) a → Compat a → Physical (U.stage m) a) :
    Forced (U.stage n) Compat a₀ :=
  ⟨U.physical_persists hmn h.1, h.2.1, fun a ha hca => h.2.2 a (hnew a ha hca) hca⟩

/-- Minimality (clause (c)): `a₀` has the least grade among physical compatible candidates and
is the only one at that grade. -/
def MinimallyForced (S : Stage G) (Compat : A → Prop) (grade : A → ℕ) (a₀ : A) : Prop :=
  Physical S a₀ ∧ Compat a₀ ∧
    ∀ a, Physical S a → Compat a → grade a₀ ≤ grade a ∧ (grade a = grade a₀ → a = a₀)

/-- A candidate forced at the least grade carrying a physical compatible candidate is minimally
forced. -/
theorem minimallyForced_of_forced_at {S : Stage G} {Compat : A → Prop} {grade : A → ℕ}
    {a₀ : A} {n : ℕ} (h : Forced S (fun a => Compat a ∧ grade a = n) a₀)
    (hlow : ∀ a, Physical S a → Compat a → n ≤ grade a) :
    MinimallyForced S Compat grade a₀ := by
  obtain ⟨h₀, ⟨hc, hg⟩, hu⟩ := h
  refine ⟨h₀, hc, fun a ha hca => ⟨hg ▸ hlow a ha hca, fun hga => hu a ha ⟨hca, hga.trans hg⟩⟩⟩

end Forced

/-! ## Selection among candidates

Several identifications are selected by closure predicates that already encode the clauses of
the principle (determination by records, primitivity, persistence); for them the identification
is the unique candidate satisfying the predicate. -/

section Selected

variable {A : Type*}

/-- `a₀` is the only candidate satisfying `Compat`. -/
def Selected (Compat : A → Prop) (a₀ : A) : Prop := Compat a₀ ∧ ∀ a, Compat a → a = a₀

theorem selected_of_contradiction {Compat : A → Prop} {a₀ : A} (hc : Compat a₀)
    (h : ∀ a, Compat a → a ≠ a₀ → False) : Selected Compat a₀ :=
  ⟨hc, fun a ha => by by_contra hne; exact h a ha hne⟩

theorem forced_iff_selected {G : Type*} [Group G] [MulAction G A] (S : Stage G)
    (Compat : A → Prop) (a₀ : A) :
    Forced S Compat a₀ ↔ Selected (fun a => Physical S a ∧ Compat a) a₀ :=
  ⟨fun ⟨h₀, hc, hu⟩ => ⟨⟨h₀, hc⟩, fun a ha => hu a ha.1 ha.2⟩,
    fun ⟨⟨h₀, hc⟩, hu⟩ => ⟨h₀, hc, fun a ha hca => hu a ⟨ha, hca⟩⟩⟩

end Selected

end QEG.Principle
