module

public import QEG.Orbits
public import QEG.Master

@[expose] public section

/-!
# Forms of any degree: meaning of the action and the factor property

A form of degree `d` in `n` variables is given by one coefficient for each
monomial of degree `d`, i.e. each multiset of size `d` of variables; its symmetric
tensor is `T(i₁,…,i_d) = q({i₁,…,i_d})` and its value at `x` is
`∑_i T(i) x_{i₁} ⋯ x_{i_d}`.

* `evalForm_formAct`: the action `formAct g` is the substitution `x ↦ g x`, i.e.
  the transformed form takes at `x` the value of the original form at `g x`.
* `formN_not_determined`: when `n² < C(n+d-1, d)` no countable family of orbits
  covers the forms of degree `d` in `n` variables (orbit counting, from Sard).
* `not_determined_of_three_le`: every degree `d ≥ 3` is undetermined (`n = 3`).
* `formClosure`, `chainA_closed`: the comparison grading with `determined` the
  orbit-cover property, its factor property derived, and chain A with no grading
  hypothesis.
-/

namespace QEG.Forms

open Set Module Finset

variable {n d : ℕ}

/-- Coefficients of a form of degree `d` in `n` variables. -/
abbrev FormN (n d : ℕ) := Sym (Fin n) d → ℝ

/-- The monomial (multiset) of an ordered tuple of indices. -/
def symOfD (i : Fin d → Fin n) : Sym (Fin n) d :=
  ⟨Multiset.ofList (List.ofFn i), by simp⟩

/-- A fixed ordering of the variables of a monomial. -/
noncomputable def repD (m : Sym (Fin n) d) (k : Fin d) : Fin n :=
  m.1.toList.get (Fin.cast (by simp) k)

/-- The substitution `x ↦ g x` acting on coefficients: the tensor contracted with
`d` copies of `g`, read at an ordering of the monomial. -/
noncomputable def formAct (g : Fin n → Fin n → ℝ) (q : FormN n d) : FormN n d :=
  fun m => ∑ i : Fin d → Fin n, q (symOfD i) * ∏ k, g (i k) (repD m k)

/-- The value of the form at a point. -/
noncomputable def evalForm (q : FormN n d) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin d → Fin n, q (symOfD j) * ∏ k, x (j k)

/-- The monomial of a reordered tuple is the same monomial. -/
theorem symOfD_comp_perm (i : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    symOfD (i ∘ σ) = symOfD i := by
  apply Subtype.ext
  show (Multiset.ofList (List.ofFn (i ∘ σ))) = Multiset.ofList (List.ofFn i)
  exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm σ i)

/-- The fixed ordering of the monomial of `j` is a reordering of `j`. -/
theorem exists_perm_repD (j : Fin d → Fin n) :
    ∃ σ : Equiv.Perm (Fin d), ∀ k, repD (symOfD j) k = j (σ k) := by
  set l := (symOfD j).1.toList with hl_def
  have hp : l.Perm (List.ofFn j) := by
    rw [← Multiset.coe_eq_coe, hl_def, Multiset.coe_toList]; rfl
  have hl : l.length = d := by simp [hl_def]
  have hl' : (List.ofFn j).length = d := by simp
  let τ : Fin d → Fin d := fun k => Fin.cast hl' (hp.idxBij (Fin.cast hl.symm k))
  have hinj : Function.Injective τ := by
    intro a b hab
    have h1 := Fin.cast_injective hl' hab
    have h2 := hp.idxBij_injective h1
    exact Fin.cast_injective hl.symm h2
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective τ hbij, fun k => ?_⟩
  have key := hp.getElem_idxBij_eq_getElem (Fin.cast hl.symm k)
  simp only [Equiv.ofBijective_apply, τ]
  unfold repD
  rw [List.get_eq_getElem]
  simp only [Fin.val_cast] at key ⊢
  rw [← key, List.getElem_ofFn]
  rfl

/-- The coefficient of the monomial of `j` in the transformed form does not depend
on the ordering chosen. -/
theorem formAct_symOfD (g : Fin n → Fin n → ℝ) (q : FormN n d) (j : Fin d → Fin n) :
    formAct g q (symOfD j) = ∑ i : Fin d → Fin n, q (symOfD i) * ∏ k, g (i k) (j k) := by
  obtain ⟨σ, hσ⟩ := exists_perm_repD j
  unfold formAct
  simp only [hσ]
  let e : (Fin d → Fin n) ≃ (Fin d → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  have he : ∀ k, e i k = i (σ k) := by
    intro k; simp [e, Equiv.arrowCongr_apply]
  have hsym : symOfD (e i) = symOfD i := by
    have : e i = i ∘ σ := funext he
    rw [this, symOfD_comp_perm]
  rw [hsym]
  congr 1
  simp only [he]
  exact Equiv.prod_comp σ (fun k => g (i k) (j k))

/-- **The action is the substitution.** The transformed form takes at `x` the value
of the original form at `g x`. -/
theorem evalForm_formAct (g : Fin n → Fin n → ℝ) (q : FormN n d) (x : Fin n → ℝ) :
    evalForm (formAct g q) x = evalForm q (fun a => ∑ b, g a b * x b) := by
  unfold evalForm
  simp only [formAct_symOfD]
  have hexp : ∀ i : Fin d → Fin n, ∏ k, (∑ b, g (i k) b * x b) =
      ∑ j : Fin d → Fin n, ∏ k, (g (i k) (j k) * x (j k)) := by
    intro i
    rw [Finset.prod_univ_sum (fun _ => (univ : Finset (Fin n))) (fun k b => g (i k) b * x b),
      Fintype.piFinset_univ]
  simp only [hexp, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

theorem formAct_differentiable (q : FormN n d) :
    Differentiable ℝ (fun g : Fin n → Fin n → ℝ => formAct g q) := by
  rw [differentiable_pi]
  intro m
  unfold formAct
  fun_prop

theorem finrank_formN : finrank ℝ (FormN n d) = (n + d - 1).choose d := by
  rw [Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Forms of degree `d` in `n` variables are covered by countably many orbits. -/
def CountablyCovered (n d : ℕ) : Prop :=
  ∃ s : Set (FormN n d), s.Countable ∧ ∀ y, ∃ x ∈ s, ∃ g, formAct g x = y

/-- A degree is determined when, in every number of variables, countably many
congruence classes (orbits of the substitution action) cover its forms. -/
def Determined (d : ℕ) : Prop := ∀ n, CountablyCovered n d

/-- Orbit counting: more coefficients than substitution parameters leaves a
continuum of congruence classes. -/
theorem formN_not_determined (h : n * n < (n + d - 1).choose d) : ¬ CountablyCovered n d := by
  apply QEG.Orbits.no_countable_orbit_cover formAct (formAct_differentiable)
  rw [finrank_formN, QEG.Orbits.finrank_matrix_params]
  exact h

/-- In three variables a form of degree `d ≥ 3` has `C(d+2, 2) ≥ 10 > 9` coefficients. -/
theorem three_vars_count (hd : 3 ≤ d) : 3 * 3 < (3 + d - 1).choose d := by
  have h1 : (3 + d - 1) = d + 2 := by omega
  rw [h1, Nat.choose_symm_add]
  have h2 : (5 : ℕ).choose 2 ≤ (d + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
  have h3 : (5 : ℕ).choose 2 = 10 := by decide
  omega

/-- **Every degree `d ≥ 3` is undetermined.** -/
theorem not_determined_of_three_le (hd : 3 ≤ d) : ¬ Determined d :=
  fun h => formN_not_determined (three_vars_count hd) (h 3)

end QEG.Forms

namespace QEG.Forms

open QEG.Master

/-- **The comparison grading, with its factor property derived.** Grades are those of
`compGrade`; the pair grade is closed, and a grade is determined when its forms are
covered by countably many congruence classes in every number of variables. Above
the pair grade every grade is undetermined (`not_determined_of_three_le`). -/
noncomputable def formClosure (W : Type*) [AddCommGroup W] [Module ℚ W] :
    ClosureGrading (W → ℝ) where
  grade := compGrade
  closed := fun k => k = 2
  determined := Determined
  factor := by
    intro k k' hk hlt
    exact not_determined_of_three_le (by omega)

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- **Master theorem A, with no grading hypothesis.** A comparison that is primitive
for the comparison grading (closed and determined grade), physical under an
automorphism group containing the reversal, and vanishing at zero, is the diagonal
of a symmetric `ℚ`-bilinear form whose polarization is the metric. -/
theorem chainA_closed (S : Stage (W ≃ₗ[ℚ] W)) (hrev : (LinearEquiv.neg ℚ : W ≃ₗ[ℚ] W) ∈ S.Aut)
    (F : W → ℝ) (hprim : (formClosure W).Primitive F) (hF : Physical S F) (h0 : F 0 = 0) :
    ∃ B : W →ₗ[ℚ] W →ₗ[ℚ] ℝ, (∀ u v, B u v = B v u) ∧ (∀ v, F v = B v v) ∧
      (∀ u v, (F (u + v) - F (u - v)) / 4 = B u v) :=
  chainA_derived S hrev (formClosure W) rfl rfl F hprim hF h0

end QEG.Forms
