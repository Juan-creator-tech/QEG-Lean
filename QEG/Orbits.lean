module

public import QEG.Quadratic

@[expose] public section

/-!
# Orbit counting: the factor property of the comparison grading

Rosenlicht's theorem says that when the generic orbits of an algebraic group
acting on a space have smaller dimension than the space, the orbit space carries
continuous invariants. The form needed here is proved below from Sard's theorem
as available in Mathlib (`Differentiable.dimH_range_le`): if the acting parameters
form a space of smaller dimension than the space acted on, and every orbit map is
differentiable, then no countable family of orbits covers the space. So the
realizations carry a continuum of congruence classes, that is, a continuous
invariant, and the grade is not determined.

The binary quartic forms give the instance relevant to the comparison grading:
`GL(2)` (four parameters) acting on quartic forms in two variables (five
coefficients). In general `C(n+3, 4) > n²` for `n ≥ 2` (`quartic_dim_gt`).
-/

namespace QEG.Orbits

open Set Module

/-- ^Orbit counting (Rosenlicht's theorem in the form used, proved from Sard).^
If the parameters `E` of an action have smaller dimension than the space `F` it
acts on, and every orbit map `e ↦ act e x` is differentiable, then no countable
family of orbits covers `F`. -/
theorem no_countable_orbit_cover {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (act : E → F → F) (hdiff : ∀ x, Differentiable ℝ (fun e => act e x))
    (hdim : finrank ℝ E < finrank ℝ F) :
    ¬ ∃ s : Set F, s.Countable ∧ ∀ y, ∃ x ∈ s, ∃ e, act e x = y := by
  rintro ⟨s, hs, hcover⟩
  have hsub : (univ : Set F) ⊆ ⋃ x ∈ s, range (fun e => act e x) := by
    intro y _
    obtain ⟨x, hx, e, rfl⟩ := hcover y
    exact mem_biUnion hx ⟨e, rfl⟩
  have h1 : dimH (univ : Set F) ≤ finrank ℝ E := by
    calc dimH (univ : Set F) ≤ dimH (⋃ x ∈ s, range (fun e => act e x)) := dimH_mono hsub
      _ = ⨆ x ∈ s, dimH (range (fun e => act e x)) := dimH_bUnion hs _
      _ ≤ finrank ℝ E := iSup₂_le fun x _ => (hdiff x).dimH_range_le
  rw [Real.dimH_univ_eq_finrank] at h1
  have := Nat.cast_le.mp h1
  omega

/-! ## Binary quartic forms -/

/-- The action of a `2 × 2` matrix `g = (g 0, g 1; g 2, g 3)` on the coefficients
`q` of the quartic form `∑ q i x^(4-i) y^i`, by substitution
`x ↦ g 0 x + g 1 y`, `y ↦ g 2 x + g 3 y`. -/
def quarticAct (g : Fin 4 → ℝ) (q : Fin 5 → ℝ) : Fin 5 → ℝ := ![
      g 0^4*q 0 + g 0^3*g 2*q 1 + g 0^2*g 2^2*q 2 + g 0*g 2^3*q 3 + g 2^4*q 4,
      4*g 0^3*g 1*q 0 + g 0^3*g 3*q 1 + 3*g 0^2*g 1*g 2*q 1 + 2*g 0^2*g 2*g 3*q 2 + 2*g 0*g 1*g 2^2*q 2 + 3*g 0*g 2^2*g 3*q 3 + g 1*g 2^3*q 3 + 4*g 2^3*g 3*q 4,
      6*g 0^2*g 1^2*q 0 + 3*g 0^2*g 1*g 3*q 1 + g 0^2*g 3^2*q 2 + 3*g 0*g 1^2*g 2*q 1 + 4*g 0*g 1*g 2*g 3*q 2 + 3*g 0*g 2*g 3^2*q 3 + g 1^2*g 2^2*q 2 + 3*g 1*g 2^2*g 3*q 3 + 6*g 2^2*g 3^2*q 4,
      4*g 0*g 1^3*q 0 + 3*g 0*g 1^2*g 3*q 1 + 2*g 0*g 1*g 3^2*q 2 + g 0*g 3^3*q 3 + g 1^3*g 2*q 1 + 2*g 1^2*g 2*g 3*q 2 + 3*g 1*g 2*g 3^2*q 3 + 4*g 2*g 3^3*q 4,
      g 1^4*q 0 + g 1^3*g 3*q 1 + g 1^2*g 3^2*q 2 + g 1*g 3^3*q 3 + g 3^4*q 4]

/-- Each orbit map of the action on binary quartic forms is differentiable
(it is polynomial in the entries of `g`). -/
theorem quarticAct_differentiable (q : Fin 5 → ℝ) :
    Differentiable ℝ (fun g : Fin 4 → ℝ => quarticAct g q) := by
  rw [differentiable_pi]
  intro i
  fin_cases i <;> simp [quarticAct] <;> fun_prop

/-- **The binary quartic level is not determined.** No countable family of
`GL(2)`-orbits covers the binary quartic forms: they carry a continuum of
congruence classes, i.e. a continuous invariant (a coupling). This is the factor
property of the comparison grading above the pair grade, in two variables. -/
theorem quartic_not_determined :
    ¬ ∃ s : Set (Fin 5 → ℝ), s.Countable ∧ ∀ y, ∃ x ∈ s, ∃ g, quarticAct g x = y :=
  no_countable_orbit_cover quarticAct quarticAct_differentiable (by simp)

end QEG.Orbits

namespace QEG.Orbits

open Module

/-! ## Quartic forms in `n` variables -/

variable (n : ℕ)

/-- A quartic form in `n` variables, by its coefficients: one real number for each
monomial of degree four, i.e. each multiset of size four of variables. The
corresponding symmetric tensor is `T(i₁,i₂,i₃,i₄) = q({i₁,i₂,i₃,i₄})`. -/
abbrev QuarticN := Sym (Fin n) 4 → ℝ

/-- The multiset `{i₀, i₁, i₂, i₃}` of an ordered tuple of indices. -/
def symOf {n : ℕ} (i : Fin 4 → Fin n) : Sym (Fin n) 4 :=
  ⟨Multiset.ofList (List.ofFn i), by simp⟩

/-- A fixed ordering of the variables of a monomial. -/
noncomputable def rep {n : ℕ} (m : Sym (Fin n) 4) (k : Fin 4) : Fin n :=
  m.1.toList.get (Fin.cast (by simp [m.2]) k)

/-- The substitution `x ↦ g x` acting on a quartic form: the coefficient of the
monomial `m` in `Q ∘ g` is the symmetric tensor of `Q` contracted with four copies
of `g`, read at an ordering of `m`. It is polynomial in the entries of `g`. -/
noncomputable def quarticNAct {n : ℕ} (g : Fin n → Fin n → ℝ) (q : QuarticN n) : QuarticN n :=
  fun m => ∑ i : Fin 4 → Fin n, q (symOf i) *
    (g (i 0) (rep m 0) * g (i 1) (rep m 1) * g (i 2) (rep m 2) * g (i 3) (rep m 3))

theorem quarticNAct_differentiable (q : QuarticN n) :
    Differentiable ℝ (fun g : Fin n → Fin n → ℝ => quarticNAct g q) := by
  rw [differentiable_pi]
  intro m
  unfold quarticNAct
  fun_prop

theorem finrank_quarticN : finrank ℝ (QuarticN n) = (n + 3).choose 4 := by
  rw [Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1

theorem finrank_matrix_params : finrank ℝ (Fin n → Fin n → ℝ) = n * n := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_fintype_fun_eq_card]

/-- **The quartic level is not determined, in every dimension `n ≥ 2`.** No
countable family of orbits of the substitution action covers the quartic forms in
`n` variables: they carry a continuum of congruence classes, i.e. continuous
invariants (couplings). This is the factor property of the comparison grading
above the pair grade. -/
theorem quarticN_not_determined (hn : 2 ≤ n) :
    ¬ ∃ s : Set (QuarticN n), s.Countable ∧ ∀ y, ∃ x ∈ s, ∃ g, quarticNAct g x = y := by
  apply no_countable_orbit_cover quarticNAct (quarticNAct_differentiable n)
  rw [finrank_quarticN, finrank_matrix_params]
  have := QEG.quartic_dim_gt n hn
  nlinarith [this]

end QEG.Orbits
