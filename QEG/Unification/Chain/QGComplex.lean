module

public import Mathlib
public import QEG.PaperV.Resolution

/-!
# Finite causal cell complexes (CJP, Section «Finite resolution», previous result of Paper V)

Transcription of Paper V, Thm. «Finite kinematical well-posedness», Prop. «Associative QEG gluing» and Prop.
«derived time chart», as used by the CJP block «Previous [Paper V]».

* `symForm`, `symForm_dim`: the carrier form of a cell, a symmetric form on `ℝ⁴`, ranges over a space of dimension
  `10`; `transport_dim`: a comparison transport ranges over `Hom(ℝ⁴, ℝ⁴)`, of dimension `16`.
* `ambient_dim`: the ambient space of a complex with `N₄` cells and `N₃` internal faces has dimension `10N₄ + 16N₃`
  (Paper V, eq. `qeguvambientdimension`): the kinematics is finite-dimensional.
* `frame_invariants`: frame changes act on the relative distortions and holonomies by similarity, so their traces and
  determinants are observables (`PaperV.similarity_invariants`, `PaperV.holonomy_frame`).
* `time_labels`: discrete time labels are charts of the topological order (`PaperV.time_chart`).
* `gluing_assoc`: gluing of slabs is the pushout along the common boundary, associative up to canonical isomorphism
  (Mathlib `CategoryTheory.Limits.pushoutAssoc`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix

/-- the symmetric forms on `ℝ⁴`, the values of the carrier form of a cell -/
def symForm : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) where
  carrier := {A | Aᵀ = A}
  add_mem' := by intro a b ha hb; simp only [Set.mem_setOf_eq] at *; rw [transpose_add, ha, hb]
  zero_mem' := by simp
  smul_mem' := by intro c a ha; simp only [Set.mem_setOf_eq] at *; rw [transpose_smul, ha]

/-- the index pairs `i ≤ j` -/
abbrev UpperIdx := {p : Fin 4 × Fin 4 // p.1 ≤ p.2}

/-- a symmetric form is fixed by its entries on and above the diagonal -/
noncomputable def symFormEquiv : symForm ≃ₗ[ℝ] (UpperIdx → ℝ) where
  toFun A := fun p => (A : Matrix (Fin 4) (Fin 4) ℝ) p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩, by
    ext i j
    simp only [transpose_apply, of_apply]
    by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
    · have : i = j := le_antisymm h1 h2
      subst this; rfl
    · simp [h1, h2]
    · simp [h1, h2]
    · exact absurd (le_total i j) (by tauto)⟩
  left_inv A := by
    ext i j
    simp only [of_apply]
    split_ifs with h
    · rfl
    · have hs : (A : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = A := A.2
      exact (congrFun (congrFun hs i) j)
  right_inv f := by
    funext p
    simp only [of_apply, dif_pos p.2]

theorem symForm_dim : Module.finrank ℝ symForm = 10 := by
  rw [symFormEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
  decide

theorem transport_dim : Module.finrank ℝ (Matrix (Fin 4) (Fin 4) ℝ) = 16 := by
  simp [Module.finrank_matrix]

/-- **The ambient configuration space of a finite complex** (Paper V, Thm. «Finite kinematical well-posedness» (i)):
one carrier form per four-cell and one transport per internal three-face, of dimension `10N₄ + 16N₃`. -/
theorem ambient_dim (N₄ N₃ : ℕ) :
    Module.finrank ℝ ((Fin N₄ → symForm) × (Fin N₃ → Matrix (Fin 4) (Fin 4) ℝ)) = 10 * N₄ + 16 * N₃ := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [symForm_dim, transport_dim, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- **Frame changes act by similarity** (Paper V, Thm. «Finite kinematical well-posedness» (ii)): the trace and the
determinant of a relative distortion or of a holonomy are invariant. -/
theorem frame_invariants (A M Mi : Matrix (Fin 4) (Fin 4) ℝ) (hM : M * Mi = 1) :
    (Mi * A * M).trace = A.trace ∧ (Mi * A * M).det = A.det :=
  QEG.PaperV.similarity_invariants A M Mi hM

/-- **Time labels are derived charts of the topological order** (Paper V, Prop. «derived time chart»). -/
theorem time_labels {α : Type*} [Fintype α] (r : α → α → Prop) (hacyc : ∀ a, ¬ Relation.TransGen r a a) :
    ∃ τ : α → ℤ, ∀ a b, r a b → τ a < τ b :=
  QEG.PaperV.time_chart r hacyc

open CategoryTheory CategoryTheory.Limits in
/-- **Gluing of slabs is associative** (Paper V, Prop. «Associative QEG gluing»): gluing is the pushout that
identifies the common boundary, and iterated pushouts along the same boundaries are canonically isomorphic. -/
theorem gluing_assoc {C : Type*} [Category C] [HasPushouts C] {X₁ X₂ X₃ Z₁ Z₂ : C}
    (g₁ : Z₁ ⟶ X₁) (g₂ : Z₁ ⟶ X₂) (g₃ : Z₂ ⟶ X₂) (g₄ : Z₂ ⟶ X₃) :
    Nonempty (pushout (g₃ ≫ pushout.inr g₁ g₂) g₄ ≅ pushout g₁ (g₂ ≫ pushout.inl g₃ g₄)) :=
  ⟨pushoutAssoc g₁ g₂ g₃ g₄⟩

end QEG.Unification.Chain
