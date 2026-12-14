module

public import QEG.Forms

@[expose] public section

/-!
# Coefficients are recovered from the form; the pair grade is determined

* `evalForm_injective`: a form is determined by its values: the coefficients of
  the symmetric tensor are recovered from the polynomial function (identity
  theorem for polynomials over an infinite field). So orbits of coefficients and
  congruence classes of functions are the same thing.
* `determined_two`: the pair grade is determined. By Sylvester's law of inertia
  every quadratic form is congruent to a diagonal form with weights in
  `{-1, 0, 1}`, a finite family.
* `chainA_closed_witness`: the closed chain A is not vacuous.
-/

namespace QEG.Forms

open Finset MvPolynomial

variable {n d : ℕ}

/-! ## Every monomial comes from a tuple -/

theorem symOfD_repD (m : Sym (Fin n) d) : symOfD (repD m) = m := by
  apply Subtype.ext
  show Multiset.ofList (List.ofFn (repD m)) = m.1
  have hl : m.1.toList.length = d := by simp
  have : List.ofFn (repD m) = m.1.toList := by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      simp [repD, List.getElem_ofFn]
      rfl
  rw [this, Multiset.coe_toList]

/-! ## Exponent of a tuple -/

/-- The exponent vector of the monomial `x_{j 0} ⋯ x_{j (d-1)}`. -/
noncomputable def expo (j : Fin d → Fin n) : Fin n →₀ ℕ := ∑ k, Finsupp.single (j k) 1

theorem expo_apply (j : Fin d → Fin n) (a : Fin n) :
    expo j a = (univ.filter (fun k => a = j k)).card := by
  classical
  simp [expo, Finsupp.single_apply, Finset.sum_boole]
  congr 1; ext k; simp [eq_comm]

theorem symOfD_eq_of_expo {j j' : Fin d → Fin n} (h : expo j = expo j') :
    symOfD j = symOfD j' := by
  classical
  apply Subtype.ext
  show Multiset.ofList (List.ofFn j) = Multiset.ofList (List.ofFn j')
  rw [← Fin.univ_val_map, ← Fin.univ_val_map]
  ext a
  rw [Multiset.count_map, Multiset.count_map]
  have h1 := expo_apply j a
  have h2 := expo_apply j' a
  rw [h] at h1
  have : (univ.filter (fun k => a = j k)).card = (univ.filter (fun k => a = j' k)).card := by
    rw [← h1, h2]
  simpa [Finset.card, Finset.filter_val] using this

theorem prod_X_eq (j : Fin d → Fin n) :
    (∏ k, X (j k) : MvPolynomial (Fin n) ℝ) = monomial (expo j) 1 := by
  rw [expo, monomial_sum_one]
  rfl

/-- The polynomial of a form. -/
noncomputable def polyOf (q : FormN n d) : MvPolynomial (Fin n) ℝ :=
  ∑ j : Fin d → Fin n, C (q (symOfD j)) * ∏ k, X (j k)

theorem eval_polyOf (q : FormN n d) (x : Fin n → ℝ) : eval x (polyOf q) = evalForm q x := by
  simp [polyOf, evalForm, map_sum, map_prod]

theorem coeff_polyOf (q : FormN n d) (j₀ : Fin d → Fin n) :
    (polyOf q).coeff (expo j₀) =
      ((univ.filter (fun j : Fin d → Fin n => expo j = expo j₀)).card : ℝ) * q (symOfD j₀) := by
  classical
  simp only [polyOf, coeff_sum, prod_X_eq, coeff_C_mul, coeff_monomial]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j => expo j = expo j₀)]
  have h0 : ∑ j ∈ univ.filter (fun j => ¬ expo j = expo j₀),
      q (symOfD j) * (if expo j = expo j₀ then (1 : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_filter] at hj
    simp [hj.2]
  rw [h0, add_zero]
  have h1 : ∀ j ∈ univ.filter (fun j => expo j = expo j₀),
      q (symOfD j) * (if expo j = expo j₀ then (1 : ℝ) else 0) = q (symOfD j₀) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [if_pos hj.2, mul_one, symOfD_eq_of_expo hj.2]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]

/-- **A form is determined by its values.** -/
theorem evalForm_injective {q q' : FormN n d} (h : evalForm q = evalForm q') : q = q' := by
  have hp : polyOf q = polyOf q' := by
    apply MvPolynomial.funext
    intro x
    rw [eval_polyOf, eval_polyOf, h]
  funext m
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff (expo (repD m))) hp
  rw [coeff_polyOf, coeff_polyOf, symOfD_repD] at hc
  have hpos : (0 : ℝ) < ((univ.filter (fun j : Fin d → Fin n => expo j = expo (repD m))).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨repD m, by simp⟩
  exact mul_left_cancel₀ hpos.ne' hc

/-- Orbits of coefficients are congruence classes of forms: `y` is in the orbit of
`x` exactly when the form `y` is the form `x` composed with the substitution. -/
theorem formAct_eq_iff (g : Fin n → Fin n → ℝ) (x y : FormN n d) :
    formAct g x = y ↔ ∀ z, evalForm y z = evalForm x (fun a => ∑ b, g a b * z b) := by
  constructor
  · rintro rfl z; exact evalForm_formAct g x z
  · intro h
    apply evalForm_injective
    funext z
    rw [evalForm_formAct, h]

/-! ## The pair grade is determined (Sylvester) -/

/-- The diagonal quadratic form `∑ w i x_i²`. -/
noncomputable def diagForm (w : Fin n → ℝ) : FormN n 2 :=
  fun m => by classical exact ∑ i, if m = symOfD (fun _ => i) then w i else 0

theorem symOfD_eq_const_iff (j : Fin d → Fin n) (i : Fin n) :
    symOfD j = symOfD (fun _ => i) ↔ j = fun _ => i := by
  constructor
  · intro h
    funext k
    have hk : j k ∈ (symOfD j).1 := by
      show j k ∈ Multiset.ofList (List.ofFn j)
      rw [Multiset.mem_coe, List.mem_ofFn]; exact ⟨k, rfl⟩
    rw [h] at hk
    change j k ∈ Multiset.ofList (List.ofFn (fun _ : Fin d => i)) at hk
    rw [Multiset.mem_coe, List.mem_ofFn] at hk
    obtain ⟨_, hk⟩ := hk
    exact hk.symm
  · rintro rfl; rfl

theorem evalForm_diagForm (w : Fin n → ℝ) (z : Fin n → ℝ) :
    evalForm (diagForm w) z = ∑ i, w i * (z i * z i) := by
  classical
  unfold evalForm diagForm
  simp only [symOfD_eq_const_iff, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_ite_eq']
  simp [pow_two]

/-- The bilinear form of a quadratic coefficient vector. -/
noncomputable def bilinOf (y : FormN n 2) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (fun x z => ∑ j : Fin 2 → Fin n, y (symOfD j) * (x (j 0) * z (j 1)))
    (by intros; simp [Finset.sum_add_distrib, mul_add, add_mul])
    (by intros; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [Finset.sum_add_distrib, mul_add, add_mul])
    (by intros; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)

theorem quadOf_apply (y : FormN n 2) (x : Fin n → ℝ) :
    (bilinOf y).toQuadraticMap x = evalForm y x := by
  simp [bilinOf, evalForm, Fin.prod_univ_two]

/-- **The pair grade is determined.** In every number of variables, the quadratic
forms are covered by the orbits of the finitely many diagonal forms with weights
in `{-1, 0, 1}` (Sylvester's law of inertia). -/
theorem determined_two : Determined 2 := by
  intro n
  classical
  refine ⟨Set.range (fun w : Fin n → SignType => diagForm (fun i => (w i : ℝ))),
    Set.countable_range _, fun y => ?_⟩
  obtain ⟨w, ⟨f⟩⟩ := QuadraticForm.equivalent_signType_weighted_sum_squared (bilinOf y).toQuadraticMap
  have hr : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  let c : Fin n ≃ Fin (Module.finrank ℝ (Fin n → ℝ)) := finCongr hr.symm
  refine ⟨diagForm (fun i => (w (c i) : ℝ)), ⟨fun i => w (c i), rfl⟩,
    fun a b => f (fun j => if b = j then 1 else 0) (c a), ?_⟩
  rw [formAct_eq_iff]
  intro z
  rw [← quadOf_apply, ← f.map_app, QuadraticMap.weightedSumSquares_apply, evalForm_diagForm]
  have hlin : ∀ a, ∑ b, f (fun j => if b = j then 1 else 0) (c a) * z b = f z (c a) := by
    intro a
    have := LinearMap.pi_apply_eq_sum_univ (R := ℝ)
      (f.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ (Fin n → ℝ)) → ℝ)) z
    rw [show f z = (f.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] _) z from rfl, this]
    simp [Finset.sum_apply, mul_comm]
  simp only [hlin, smul_eq_mul]
  exact (Fintype.sum_equiv c (fun i => (w (c i) : ℝ) * (f z (c i) * f z (c i)))
    (fun i => (w i : ℝ) * (f z i * f z i)) (fun _ => rfl)).symm

/-- **The closed chain A is not vacuous**: on `W = ℚ`, `F v = v²` is primitive for
the comparison grading (closed and determined grade) and physical under the
reversal stage. -/
theorem chainA_closed_witness :
    (formClosure ℚ).Primitive (fun v : ℚ => (v : ℝ) ^ 2) ∧
    QEG.Physical (QEG.Master.reversalStage ℚ) (fun v : ℚ => (v : ℝ) ^ 2) := by
  obtain ⟨h1, h2⟩ := QEG.Master.chainA_witness
  refine ⟨⟨?_, ?_⟩, h2⟩
  · exact h1.1
  · have hg : (formClosure ℚ).grade (fun v : ℚ => (v : ℝ) ^ 2) = 2 := h1.1
    show Determined ((formClosure ℚ).grade (fun v : ℚ => (v : ℝ) ^ 2))
    rw [hg]; exact determined_two

end QEG.Forms
