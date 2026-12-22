module

public import QEG.PaperI.Closure
public import QEG.PaperI.FirstCause

/-!
# Paper I, §6: the Heisenberg extension and Lemma «Internal return requires a nontrivial central
character»

A regular representation `π` of the Heisenberg group `H(Z, Ω)` on a Hilbert space, with central
character `χ` and faithful on the Cauchy data (distinct data are distinct recorded data, clause (a)).

* `commutation`: `π(x)π(y) = χ(Ω(x,y)) π(y)π(x)`.
* (i) `trivial_not_implements`: with `χ` trivial, the bicommutant of the represented data is
  commutative on them and implements no symplectic map other than the identity.
* (iii) `trivial_forgets_form`: with `χ` trivial the represented relations hold for every
  antisymmetric form, so they do not record `Ω`; `nontrivial_records_form`: with `χ = χ_ħ` they
  determine `Ω`.
* `internal_return_nontrivial`: «at the represented stage the data of the retained block are the operators `π(H)`
  and the relations among them. The symplectic form is a recorded datum of the block, so it is recorded by the
  represented data.» With `χ` trivial the product records no relation, and `Ω` would require «a second operation on
  the same data», which is not supplied. Hence `χ` is nontrivial, and (continuous characters of `ℝ`, cited)
  `χ = χ_ħ` with `ħ ≠ 0`.
-/

@[expose] public section

namespace QEG.PaperI.Heisenberg

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A representation of the Heisenberg group `H(Z, Ω)` with group law
`(x, A)(y, B) = (x + y, A + B + ½ Ω(x, y))`, unitary, with central character `χ`, and faithful on
the Cauchy data. -/
structure Rep (Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  π : Z → ℝ → H →L[ℂ] H
  mul : ∀ x A y B, π x A * π y B = π (x + y) (A + B + (1 / 2) * Ω x y)
  unit : ∀ x A, π x A ∈ unitary (H →L[ℂ] H)
  χ : ℝ → ℂ
  central : ∀ A, π 0 A = χ A • (1 : H →L[ℂ] H)
  faithful : ∀ x y, π x 0 = π y 0 → x = y

variable {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ}

/-- Shifting the central coordinate multiplies by the character. -/
theorem Rep.shift (ρ : Rep Ω H) (x : Z) (A B : ℝ) : ρ.π x (A + B) = ρ.χ B • ρ.π x A := by
  have h := ρ.mul x A 0 B
  rw [ρ.central] at h
  simp only [add_zero, map_zero, mul_zero] at h
  rw [← h, mul_smul_comm, mul_one]

/-- The central character is multiplicative. -/
theorem Rep.character_mul [Nontrivial H] (ρ : Rep Ω H) (a b : ℝ) : ρ.χ (a + b) = ρ.χ a * ρ.χ b := by
  have h := ρ.shift 0 a b
  rw [ρ.central, ρ.central, smul_smul] at h
  have h1 := sub_eq_zero.2 h
  rw [← sub_smul, smul_eq_zero] at h1
  rw [sub_eq_zero.1 (h1.resolve_right one_ne_zero), mul_comm]

/-- The central character is unitary. -/
theorem Rep.character_norm [Nontrivial H] (ρ : Rep Ω H) (a : ℝ) : ‖ρ.χ a‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h := Unitary.norm_map (⟨ρ.π 0 a, ρ.unit 0 a⟩ : unitary (H →L[ℂ] H)) v
  have h1 : ρ.π 0 a v = ρ.χ a • v := by rw [ρ.central]; rfl
  change ‖ρ.π 0 a v‖ = ‖v‖ at h
  rw [h1, norm_smul] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv) (h.trans (one_mul _).symm)

/-- **The commutation relation of the represented data.** -/
theorem Rep.commutation (ρ : Rep Ω H) (hanti : ∀ x y, Ω y x = -Ω x y) (x y : Z) :
    ρ.π x 0 * ρ.π y 0 = ρ.χ (Ω x y) • (ρ.π y 0 * ρ.π x 0) := by
  rw [ρ.mul, ρ.mul, add_comm y x, hanti x y]
  have := ρ.shift (x + y) (0 + 0 + 1 / 2 * -Ω x y) (Ω x y)
  rw [show 0 + 0 + 1 / 2 * -Ω x y + Ω x y = 0 + 0 + 1 / 2 * Ω x y by ring] at this
  exact this

/-- **(i) With a trivial central character no nontrivial symplectic map is implemented** by a unitary
of the bicommutant of the represented data. -/
theorem trivial_not_implements (ρ : Rep Ω H) (hanti : ∀ x y, Ω y x = -Ω x y)
    (htriv : ∀ A, ρ.χ A = 1) (S : Z → Z) (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (hUmem : U ∈ Set.centralizer (Set.centralizer (Set.range fun p : Z × ℝ => ρ.π p.1 p.2)))
    (himpl : ∀ x, U * ρ.π x 0 * star U = ρ.π (S x) 0) : ∀ x, S x = x := by
  set D := Set.range fun p : Z × ℝ => ρ.π p.1 p.2
  -- the represented data commute
  have hcomm : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := by
    rintro _ ⟨⟨x, A⟩, rfl⟩ _ ⟨⟨y, B⟩, rfl⟩
    have hx : ρ.π x A = ρ.π x 0 := by
      have := ρ.shift x 0 A; rw [zero_add, htriv, one_smul] at this; exact this
    have hy : ρ.π y B = ρ.π y 0 := by
      have := ρ.shift y 0 B; rw [zero_add, htriv, one_smul] at this; exact this
    simp only [hx, hy]
    rw [ρ.commutation hanti, htriv, one_smul]
  have hsub : D ⊆ Set.centralizer D := fun a ha b hb => (hcomm a ha b hb).symm
  have hU' : U ∈ Set.centralizer D := Set.centralizer_subset hsub hUmem
  intro x
  apply ρ.faithful
  rw [← himpl x]
  have hc : ρ.π x 0 * U = U * ρ.π x 0 := hU' _ ⟨(x, 0), rfl⟩
  rw [← hc, mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]

/-- **(iii), trivial character: the relations do not record the form.** With `χ` trivial the
represented relations hold with every antisymmetric form in place of `Ω`. -/
theorem trivial_forgets_form (ρ : Rep Ω H) (hanti : ∀ x y, Ω y x = -Ω x y)
    (htriv : ∀ A, ρ.χ A = 1) (Ω' : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (x y : Z) :
    ρ.π x 0 * ρ.π y 0 = ρ.χ (Ω' x y) • (ρ.π y 0 * ρ.π x 0) := by
  rw [ρ.commutation hanti, htriv, htriv]

/-- **(iii), nontrivial character: the relations record the form.** If `χ(A) = exp(i A/ħ)` with
`ħ ≠ 0`, the commutation factor along `t ↦ t x` is `exp(i t Ω(x,y)/ħ)`, whose derivative at `0`
returns `Ω(x,y)`. -/
theorem nontrivial_records_form (ρ : Rep Ω H) (hanti : ∀ x y, Ω y x = -Ω x y) {ħ : ℝ}
    (hħ : ħ ≠ 0) (hχ : ∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ))) (x y : Z) :
    (∀ t : ℝ, ρ.π (t • x) 0 * ρ.π y 0 =
      Complex.exp (Complex.I * (t * Ω x y / ħ : ℝ)) • (ρ.π y 0 * ρ.π (t • x) 0)) ∧
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t * Ω x y / ħ : ℝ)))
      (Complex.I * ((Ω x y / ħ : ℝ) : ℂ)) 0 := by
  refine ⟨fun t => by
    rw [ρ.commutation hanti, hχ, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc], ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((t * Ω x y / ħ : ℝ) : ℂ))
      (Complex.I * ((Ω x y / ħ : ℝ) : ℂ)) 0 := by
    have : HasDerivAt (fun t : ℝ => ((t * (Ω x y / ħ) : ℝ) : ℂ)) ((Ω x y / ħ : ℝ) : ℂ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (Ω x y / ħ)).ofReal_comp
      simpa using this
    have := this.const_mul Complex.I
    simpa [mul_div_assoc] using this
  have := h1.cexp
  simpa using this

/-- **The primitive realization of the represented data.** The data are the operators `π(x, 0)` and the relations
among them, `π(x)π(y) = χ(Ω'(x, y)) π(y)π(x)`; no other operation (a Poisson bracket) is supplied. The presentations
are the antisymmetric forms with which these relations hold; they have one description, the represented data, and
what is read is the value of the form. The text compares this realization with the one that adds a second operation and
excludes the latter as the one with more distinctions (clause (c)); here that comparison is in the definition: the
description contains the represented data only. -/
noncomputable def formWorld (Bearer : Type) {Z H : Type} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ} (ρ : Rep Ω H) : World where
  B := Bearer
  ι := Z × Z
  X _ := {Ω' : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ // (∀ x y, Ω' y x = -Ω' x y) ∧
    ∀ x y, ρ.π x 0 * ρ.π y 0 = ρ.χ (Ω' x y) • (ρ.π y 0 * ρ.π x 0)}
  D _ := Unit
  desc _ _ := ()
  O p Ω' := Ω'.1 p.1 p.2

/-- **The symplectic form is recorded by the represented data**, from the postulate: an antisymmetric form with
which the represented relations hold is `Ω`. -/
theorem form_recorded {Bearer Z H : Type} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ} {ρ : Rep Ω H}
    (h : (formWorld Bearer ρ).SingleSubstrate) (hanti : ∀ x y, Ω y x = -Ω x y) (Ω' : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ)
    (h1 : ∀ x y, Ω' y x = -Ω' x y) (h2 : ∀ x y, ρ.π x 0 * ρ.π y 0 = ρ.χ (Ω' x y) • (ρ.π y 0 * ρ.π x 0)) (x y : Z) :
    Ω' x y = Ω x y :=
  World.no_uncaused_difference h (x, y) (x := ⟨Ω', h1, h2⟩) (y := ⟨Ω, hanti, ρ.commutation hanti⟩) rfl

/-- **Lemma «Internal return requires a nontrivial central character».** In the primitive realization, whose data are
the represented operators and their product, the central character is nontrivial: with `χ` trivial the relations
hold with the form `0` as well (`trivial_forgets_form`), and `Ω ≠ 0` would not be recorded. With the continuous
unitary characters of `ℝ` (cited), `χ_ħ(A) = exp(i A/ħ)` with `ħ ≠ 0`. -/
theorem internal_return_nontrivial {Bearer Z H : Type} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ} (hRC : Cited.RealCharacters) (ρ : Rep Ω H)
    (hanti : ∀ x y, Ω y x = -Ω x y) (hΩ : ∃ x y, Ω x y ≠ 0) (hχc : Continuous ρ.χ)
    (single : (formWorld Bearer ρ).SingleSubstrate) :
    ∃ ħ : ℝ, ħ ≠ 0 ∧ ∀ A, ρ.χ A = Complex.exp (Complex.I * (A / ħ : ℝ)) := by
  have hnt : Nontrivial H := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    obtain ⟨x, y, hxy⟩ := hΩ
    have := ρ.faithful x 0 (Subsingleton.elim _ _)
    rw [this, map_zero, LinearMap.zero_apply] at hxy
    exact hxy rfl
  obtain ⟨lam, hlam⟩ := hRC ρ.χ hχc ρ.character_mul ρ.character_norm
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    have htriv : ∀ A, ρ.χ A = 1 := fun A => by simp [hlam]
    obtain ⟨x, y, hxy⟩ := hΩ
    exact hxy (form_recorded single hanti 0 (by simp) (trivial_forgets_form ρ hanti htriv 0) x y).symm
  refine ⟨lam⁻¹, inv_ne_zero hlam0, fun A => ?_⟩
  rw [hlam, div_inv_eq_mul, mul_comm A lam]

/-! ## The Heisenberg group of the Cauchy space -/

/-- The Heisenberg product `(x, A)(y, B) = (x + y, A + B + ½ Ω(x, y))`. -/
noncomputable def hmul (Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (a b : Z × ℝ) : Z × ℝ :=
  (a.1 + b.1, a.2 + b.2 + (1 / 2) * Ω a.1 b.1)

/-- **The group law is associative** (the cocycle identity of a bilinear form). -/
theorem hmul_assoc (a b c : Z × ℝ) : hmul Ω (hmul Ω a b) c = hmul Ω a (hmul Ω b c) := by
  simp only [hmul, map_add, LinearMap.add_apply, Prod.mk.injEq]
  exact ⟨add_assoc _ _ _, by ring⟩

theorem hmul_one (a : Z × ℝ) : hmul Ω a (0, 0) = a ∧ hmul Ω (0, 0) a = a := by
  simp [hmul]

theorem hmul_inv (hanti : ∀ x y, Ω y x = -Ω x y) (a : Z × ℝ) :
    hmul Ω a (-a.1, -a.2) = (0, 0) := by
  have h0 : Ω a.1 a.1 = 0 := by have := hanti a.1 a.1; linarith
  simp [hmul, h0]

/-- **The centre is the action line** when `Ω` is nondegenerate: `(z, C)` commutes with every
element exactly when `z = 0`. -/
theorem centre_action_line (hanti : ∀ x y, Ω y x = -Ω x y) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (z : Z) (C : ℝ) : (∀ b : Z × ℝ, hmul Ω (z, C) b = hmul Ω b (z, C)) ↔ z = 0 := by
  constructor
  · intro h
    apply hnd
    intro y
    have := congrArg Prod.snd (h (y, 0))
    simp only [hmul, add_zero, zero_add] at this
    rw [hanti z y] at this
    linarith
  · rintro rfl b
    simp [hmul, add_comm]

/-- **Restriction to a symplectic subspace** (a helicity plane) is a subgroup with the same centre
coordinate. -/
theorem hmul_restrict (Γ : Submodule ℝ Z) (a b : Z × ℝ) (ha : a.1 ∈ Γ) (hb : b.1 ∈ Γ) :
    (hmul Ω a b).1 ∈ Γ ∧ (hmul Ω a b).2 = a.2 + b.2 + (1 / 2) * Ω a.1 b.1 :=
  ⟨Γ.add_mem ha hb, rfl⟩

/-- The pullback of a representation by a symplectic map. -/
def Rep.comp (ρ : Rep Ω H) (S : Z ≃ₗ[ℝ] Z) (hS : ∀ x y, Ω (S x) (S y) = Ω x y) : Rep Ω H where
  π x A := ρ.π (S x) A
  mul x A y B := by rw [ρ.mul, map_add, hS]
  unit x A := ρ.unit _ _
  χ := ρ.χ
  central A := by rw [map_zero, ρ.central]
  faithful x y h := S.injective (ρ.faithful _ _ h)

/-- Irreducibility: no closed invariant subspace other than `⊥` and `⊤`. -/
def Rep.Irreducible (ρ : Rep Ω H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ x A, ∀ v ∈ K, ρ.π x A v ∈ K) → K = ⊥ ∨ K = ⊤

/-- **The Stone–von Neumann theorem** (cited): on a finite-dimensional symplectic space, two
irreducible strongly continuous representations with the same nontrivial central character are
unitarily equivalent. -/
def Cited.StoneVonNeumann (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ ρ ρ' : Rep Ω H, ρ.Irreducible → ρ'.Irreducible →
    (∀ v, Continuous fun x : Z => ρ.π x 0 v) → (∀ v, Continuous fun x : Z => ρ'.π x 0 v) →
    ρ.χ = ρ'.χ → (∃ A, ρ.χ A ≠ 1) →
    ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ ∀ x A, U * ρ.π x A = ρ'.π x A * U

/-- **Theorem «Carrier Heisenberg extension», (iv): symplectic covariance.** Every symplectic map
is implemented by a unitary: the pulled-back representation has the same central character and is
irreducible, so Stone–von Neumann gives the implementer. -/
theorem symplectic_implemented {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {Ω : Z →ₗ[ℝ] Z →ₗ[ℝ] ℝ} (hSvN : Cited.StoneVonNeumann Z Ω H)
    (ρ : Rep Ω H) (hirr : ρ.Irreducible) (hcont : ∀ v, Continuous fun x : Z => ρ.π x 0 v)
    (hχ : ∃ A, ρ.χ A ≠ 1) (S : Z ≃ₗ[ℝ] Z) (hS : ∀ x y, Ω (S x) (S y) = Ω x y) :
    ∃ U : H →L[ℂ] H, U ∈ unitary (H →L[ℂ] H) ∧ ∀ x, U * ρ.π x 0 * star U = ρ.π (S x) 0 := by
  have hirr' : (ρ.comp S hS).Irreducible := fun K hK hinv => hirr K hK fun x A v hv => by
    have := hinv (S.symm x) A v hv
    simpa [Rep.comp] using this
  have hcont' : ∀ v, Continuous fun x : Z => (ρ.comp S hS).π x 0 v := fun v =>
    (hcont v).comp (LinearMap.continuous_of_finiteDimensional S.toLinearMap)
  obtain ⟨U, hU, hUπ⟩ := hSvN ρ (ρ.comp S hS) hirr hirr' hcont hcont' rfl hχ
  refine ⟨U, hU, fun x => ?_⟩
  have := hUπ x 0
  simp only [Rep.comp] at this
  rw [this, mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]

end QEG.PaperI.Heisenberg
