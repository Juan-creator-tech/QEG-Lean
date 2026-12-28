module

public import Mathlib

/-!
# Paper V, Section 3: finite-resolution kinematics (neutral, Mathlib only)

* `transport_telescope` (Thm 3.1): along a refined chain whose segments compose to the parent
  transports, the ordered product of the refined chain is the product of the parent transports.
* `fiber_sum` (Thm 3.1, Thm 3.5): natural volume and local action are additive under subdivision.
* `acyclic_of_label`, `label_of_acyclic` (Prop 3.9): a finite relation is acyclic iff it admits a
  strictly increasing integer label; `label_relabel` (Prop 3.9): two labels of one order induce the
  same order.
* `glue_acyclic` (Prop 3.15): two acyclic precedence relations glued along a boundary, with every
  cross edge from the first slab to the second, give an acyclic relation.
-/

@[expose] public section

namespace QEG.PaperV.KinematicsN

/-- **Comparison transports telescope** (Thm 3.1): if each parent incidence `i` is refined into the
chain `L i` whose ordered product is the parent transport `C i`, the refined chain composes to the
parent chain. -/
theorem transport_telescope {G : Type*} [Monoid G] (L : List (List G)) (C : List G)
    (h : L.map List.prod = C) : L.flatten.prod = C.prod := by
  rw [← h, List.prod_flatten]

/-- **Additivity under subdivision** (Thms 3.1, 3.5): if the refined cells over each parent carry
the parent's value, the totals agree, independently of the order of summation. -/
theorem fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] (r : β → α)
    (s : α → ℝ) (s' : β → ℝ) (h : ∀ a, ∑ b ∈ Finset.univ.filter (fun b => r b = a), s' b = s a) :
    ∑ b, s' b = ∑ a, s a := by
  rw [← Finset.sum_fiberwise Finset.univ r s']
  exact Finset.sum_congr rfl fun a _ => h a

/-- A strictly increasing label forbids directed cycles. -/
theorem acyclic_of_label {α : Type*} (r : α → α → Prop) (τ : α → ℤ)
    (hτ : ∀ a b, r a b → τ a < τ b) : ∀ a, ¬ Relation.TransGen r a a := by
  have key : ∀ a b, Relation.TransGen r a b → τ a < τ b := by
    intro a b h
    induction h with
    | single hab => exact hτ _ _ hab
    | tail _ hbc ih => exact ih.trans (hτ _ _ hbc)
  exact fun a h => lt_irrefl _ (key a a h)

/-- **Topological-order chart** (Prop 3.9): a finite acyclic relation admits a strictly increasing
integer label (the number of strict predecessors). -/
theorem label_of_acyclic {α : Type*} [Fintype α] (r : α → α → Prop)
    (hacyc : ∀ a, ¬ Relation.TransGen r a a) :
    ∃ τ : α → ℤ, ∀ a b, r a b → τ a < τ b := by
  classical
  refine ⟨fun a => ((Finset.univ.filter fun b => Relation.TransGen r b a).card : ℤ),
    fun a b hab => ?_⟩
  have hsub : (Finset.univ.filter fun c => Relation.TransGen r c a) ⊂
      (Finset.univ.filter fun c => Relation.TransGen r c b) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, by simp [Relation.TransGen.single hab], by simpa using hacyc a⟩
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact hc.tail hab
  dsimp only
  exact_mod_cast Finset.card_lt_card hsub

/-- **Relabelling** (Prop 3.9): the precedence read from any strictly increasing label contains the
transitive order, so two labels of one order differ only by a relabelling of that order. -/
theorem label_relabel {α : Type*} (r : α → α → Prop) (τ τ' : α → ℤ)
    (hτ : ∀ a b, r a b → τ a < τ b) (hτ' : ∀ a b, r a b → τ' a < τ' b) {a b : α}
    (h : Relation.TransGen r a b) : τ a < τ b ∧ τ' a < τ' b := by
  have key : ∀ (σ : α → ℤ), (∀ a b, r a b → σ a < σ b) → ∀ a b,
      Relation.TransGen r a b → σ a < σ b := by
    intro σ hσ a b h
    induction h with
    | single hab => exact hσ _ _ hab
    | tail _ hbc ih => exact ih.trans (hσ _ _ hbc)
  exact ⟨key τ hτ a b h, key τ' hτ' a b h⟩

/-- **Gluing preserves acyclicity** (Prop 3.15): on the glued vertex set `α ⊕ β`, edges inside each
slab come from acyclic relations and every cross edge runs from the first slab to the second; the
glued precedence relation has no directed cycle. -/
theorem glue_acyclic {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (r₁ : α → α → Prop) (r₂ : β → β → Prop) (x : α → β → Prop)
    (h₁ : ∀ a, ¬ Relation.TransGen r₁ a a) (h₂ : ∀ b, ¬ Relation.TransGen r₂ b b) :
    let R : α ⊕ β → α ⊕ β → Prop := fun u v =>
      match u, v with
      | .inl a, .inl a' => r₁ a a'
      | .inr b, .inr b' => r₂ b b'
      | .inl a, .inr b => x a b
      | .inr _, .inl _ => False
    ∀ u, ¬ Relation.TransGen R u u := by
  intro R
  obtain ⟨τ₁, hτ₁⟩ := label_of_acyclic r₁ h₁
  obtain ⟨τ₂, hτ₂⟩ := label_of_acyclic r₂ h₂
  set M : ℤ := Finset.univ.sup' Finset.univ_nonempty τ₁
  set m : ℤ := Finset.univ.inf' Finset.univ_nonempty τ₂
  let τ : α ⊕ β → ℤ := Sum.elim τ₁ (fun b => τ₂ b + (M - m + 1))
  apply acyclic_of_label R τ
  intro u v huv
  rcases u with a | b <;> rcases v with a' | b'
  · exact hτ₁ _ _ huv
  · have h1 : τ₁ a ≤ M := Finset.le_sup' τ₁ (Finset.mem_univ a)
    have h2 : m ≤ τ₂ b' := Finset.inf'_le τ₂ (Finset.mem_univ b')
    simp only [τ, Sum.elim_inl, Sum.elim_inr]; linarith
  · exact absurd huv (by simp [R])
  · simp only [τ, Sum.elim_inr]; linarith [hτ₂ _ _ huv]

end QEG.PaperV.KinematicsN
