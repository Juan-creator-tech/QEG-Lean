module

public import QEG.PaperI.FirstCause

/-!
# Paper I, Theorem «Minimal physical closure selects the rigid first closed level» (l. 824), part (i)

All candidates of an operation share the stage data. In a level that carries a coupling, realizing the
operation «requires a choice within a continuum of inequivalent realizations that `𝔇` does not make»; the
choice is a supplied continuous datum, and the principle supplies none. What is left to a candidate of the
level of the realization is «only the discrete label» of its orbit: this is the description of a candidate in
`candidateWorld`, and the quantity read is its physical state. From the postulate:

* `PrimitiveOperation.same_label`: candidates of the level with the same discrete label are the same physical state;
* `coupling_not_discrete`: in a level that carries a coupling no discrete label separates the states: a continuous
  invariant that is not locally constant takes a continuum of values;
* `PrimitiveOperation.no_coupling`: the realization lies in a level that carries no coupling;
* `PrimitiveOperation.rigid_level_selected`: if every nontrivial level other than the rigid one carries a coupling,
  the realization lies in the rigid level, and is fixed by the discrete label of its orbit.
-/

@[expose] public section

namespace QEG.PaperI

open Set Topology

open Classical in
/-- The candidates of a level `L` of an operation. The stage data are common to all of them, so what describes a
candidate is a discrete label (that no continuous datum is supplied is clause (f), read here in the type of the
description, not derived); the quantity read is the physical state, the candidate up to the automorphisms of
the stage data. -/
noncomputable def candidateWorld (Bearer : Type) {A : Type} (same : A → A → Prop) (L : Set A) (label : A → ℕ) :
    World where
  B := Bearer
  ι := L
  X _ := L
  D _ := ℕ
  desc _ b := label b
  O r b := if same r b then 1 else 0

/-- **Candidates with the same discrete label are the same physical state**, from the postulate. -/
theorem candidate_same {Bearer A : Type} {same : A → A → Prop} (hrefl : ∀ a, same a a) {L : Set A} {label : A → ℕ}
    (h : (candidateWorld Bearer same L label).SingleSubstrate) {a b : A} (ha : a ∈ L) (hb : b ∈ L)
    (hl : label a = label b) : same a b := by
  classical
  have h1 := World.no_uncaused_difference h (⟨a, ha⟩ : L) (x := (⟨a, ha⟩ : L)) (y := (⟨b, hb⟩ : L)) hl
  by_contra hne
  simp only [candidateWorld, if_pos (hrefl a), if_neg hne] at h1
  exact one_ne_zero h1

section

variable {G : Type*} [Group G] {A : Type} [MulAction G A] [TopologicalSpace A]

/-- **In a level that carries a coupling no discrete label separates the states.** -/
theorem coupling_not_discrete [LocallyConnectedSpace A] {L : Set A} (hL : CarriesCoupling G L) (label : A → ℕ) :
    ∃ a ∈ L, ∃ b ∈ L, label a = label b ∧ b ∉ MulAction.orbit G a := by
  obtain ⟨U, hUL, hUo, -, c, hc, hcinv, hnl⟩ := hL
  by_contra hall
  push Not at hall
  apply hnl
  intro x hx
  -- a connected neighbourhood of `x` in `U`
  obtain ⟨V, ⟨hVo, hxV, hVc⟩, hVU⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 (hUo.mem_nhds hx)
  refine Filter.eventually_of_mem (hVo.mem_nhds hxV) fun y hy => ?_
  by_contra hne
  -- `c` takes a continuum of values on `V`, one for each label at most
  have hpc : IsPreconnected (c '' V) := hVc.isPreconnected.image c (hc.mono hVU)
  have hcount : (c '' V).Countable := by
    have h1 : ∀ t : c '' V, ∃ v ∈ V, c v = t := fun t => t.2
    choose f hf hfc using h1
    have hinj : Function.Injective fun t => label (f t) := fun s t hst => by
      obtain ⟨g, hg⟩ := hall _ (hUL (hVU (hf s))) _ (hUL (hVU (hf t))) hst
      have h2 := hcinv g (f s) (hVU (hf s))
      rw [show g • f s = f t from hg, hfc, hfc] at h2
      exact Subtype.ext h2.symm
    exact Set.countable_coe_iff.1 hinj.countable
  have hsub : Icc (min (c x) (c y)) (max (c x) (c y)) ⊆ c '' V := by
    rcases le_total (c x) (c y) with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hpc.Icc_subset ⟨x, hxV, rfl⟩ ⟨y, hy, rfl⟩
    · rw [min_eq_right h, max_eq_left h]; exact hpc.Icc_subset ⟨y, hy, rfl⟩ ⟨x, hxV, rfl⟩
  have h0 := (hcount.mono hsub).measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at h0
  have hlt : min (c x) (c y) < max (c x) (c y) := min_lt_max.mpr (Ne.symm hne)
  exact absurd h0 (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- **A primitive operation and its realization.** The candidates of the operation form a space `A` acted on by
the automorphisms of the stage data, graded by `gr`; the primitive unmarked realization is `a`. -/
structure PrimitiveOperation (Bearer : Type) (G : Type*) [Group G] (A : Type) [MulAction G A] where
  gr : A → ℕ
  a : A
  /-- The discrete label left to the candidates of the level of the realization. -/
  label : A → ℕ
  /-- The postulate for the candidates of that level: nothing is supplied besides the stage data. -/
  single : (candidateWorld Bearer (fun x y => y ∈ MulAction.orbit G x) (gr ⁻¹' {gr a}) label).SingleSubstrate

variable {Bearer : Type} (Op : PrimitiveOperation Bearer G A)

theorem PrimitiveOperation.same_label {x y : A} (hx : Op.gr x = Op.gr Op.a) (hy : Op.gr y = Op.gr Op.a)
    (h : Op.label x = Op.label y) : y ∈ MulAction.orbit G x :=
  candidate_same (fun a => MulAction.mem_orbit_self a) Op.single hx hy h

/-- **Theorem «Minimal physical closure», (i): the primitive unmarked realization lies in a level that carries no
coupling.** -/
theorem PrimitiveOperation.no_coupling [LocallyConnectedSpace A] : ¬ CarriesCoupling G (Op.gr ⁻¹' {Op.gr Op.a}) :=
  fun hc => by
    obtain ⟨x, hx, y, hy, hl, hne⟩ := coupling_not_discrete hc Op.label
    exact hne (Op.same_label hx hy hl)

/-- **Theorem «Minimal physical closure», (i), the rigid level.** If exactly one nontrivial level `r` is rigid and
every other nontrivial level carries a coupling, the realization lies in the rigid level and is congruent to one of
finitely many representatives (the discrete label of its orbit). -/
theorem PrimitiveOperation.rigid_level_selected [LocallyConnectedSpace A] (N : Set ℕ) (r : ℕ)
    (hr : Rigid G (Op.gr ⁻¹' {r})) (hothers : ∀ k ∈ N, k ≠ r → CarriesCoupling G (Op.gr ⁻¹' {k}))
    (haN : Op.gr Op.a ∈ N) :
    Op.gr Op.a = r ∧ ∃ s : Finset A, ∃ b ∈ s, Op.a ∈ MulAction.orbit G b := by
  have hgr : Op.gr Op.a = r := by
    by_contra hne
    exact Op.no_coupling (hothers _ haN hne)
  refine ⟨hgr, ?_⟩
  obtain ⟨s, hs⟩ := hr
  have := hs (show Op.a ∈ Op.gr ⁻¹' {r} by simp [hgr])
  simp only [mem_iUnion] at this
  obtain ⟨b, hb, hab⟩ := this
  exact ⟨s, b, hb, hab⟩

end

end QEG.PaperI
