module

public import QEG.Commutant

@[expose] public section

/-!
# Standard results used by the formalization and not in Mathlib

Each statement below is a published theorem of the mathematical literature, given with its
reference. All of them are proved in this project (the commutant in `QEG.Commutant`, the Weyl
system by explicit construction below): no `axiom` is declared here or anywhere else, and
`#print axioms` lists only Lean's three foundational axioms.
-/

namespace QEG.Std

open Matrix

/-- **Commutant of `SO(n)` on traceless symmetric tensors (Schur's lemma for an
absolutely irreducible real representation).** For `n ≥ 3`, a linear map that
preserves the traceless symmetric `n × n` matrices and commutes with conjugation
by every rotation acts on them as a real scalar.

References: H. Weyl, *The Classical Groups* (Princeton, 1939), Ch. V;
W. Fulton and J. Harris, *Representation Theory*, GTM 129 (Springer, 1991),
§19.5 (irreducibility of `Sym²₀`) and §3.5 (real type); T. Bröcker and
T. tom Dieck, *Representations of Compact Lie Groups*, GTM 98 (Springer, 1985),
Prop. II.6.7 (Schur's lemma over `ℝ`). Derived in `QEG.Commutant`; no longer an axiom. -/
theorem commutant_sym_traceless (n : ℕ) (hn : 3 ≤ n)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ)
    (hpres : ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
      (T h)ᵀ = T h ∧ (T h).trace = 0)
    (hcomm : ∀ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 →
        T (R * h * Rᵀ) = R * T h * Rᵀ) :
    ∃ c : ℝ, ∀ h : Matrix (Fin n) (Fin n) ℝ, hᵀ = h → h.trace = 0 → T h = c • h :=
  QEG.Commutant.commutant (by simpa using hn) hpres hcomm

/-- A Weyl system for a biadditive form `Ω` at a nonzero central action element
`ħ`: units of a nontrivial complex algebra with
`W z * W z' = exp(i Ω(z, z') / (2ħ)) • W (z + z')`. -/
structure WeylSystem (Z : Type) [AddCommGroup Z] (Ω : Z → Z → ℝ) (ħ : ℝ) where
  A : Type
  [ring : Ring A]
  [alg : Algebra ℂ A]
  [nontriv : Nontrivial A]
  W : Z → Aˣ
  rel : ∀ z z', (W z : A) * W z' =
    Complex.exp (Complex.I * ((Ω z z' / (2 * ħ) : ℝ) : ℂ)) • (W (z + z') : A)

/-! ## Construction of the Weyl system: operators on functions `Z → ℂ`,
`(W z f)(x) = exp(i Ω(x, z) / 2ħ) f(x + z)`. -/


section WeylConstruction
variable {Z : Type} [AddCommGroup Z] (Ω : Z → Z → ℝ) (ħ : ℝ)

/-- The phase `χ(x, z) = exp(i Ω(x, z) / (2ħ))`. -/
noncomputable def chi (x z : Z) : ℂ := Complex.exp (Complex.I * ((Ω x z / (2 * ħ) : ℝ) : ℂ))

/-- The Weyl operator `(W z f)(x) = χ(x, z) f(x + z)`. -/
noncomputable def wop (z : Z) : Module.End ℂ (Z → ℂ) where
  toFun f x := chi Ω ħ x z * f (x + z)
  map_add' f g := by funext x; simp [mul_add]
  map_smul' c f := by funext x; simp; ring

variable {Ω}

theorem chi_add_left (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z) (x y z : Z) :
    chi Ω ħ (x + y) z = chi Ω ħ x z * chi Ω ħ y z := by
  simp only [chi, ← Complex.exp_add, hΩl]; congr 1; push_cast; ring

theorem chi_add_right (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (x y z : Z) :
    chi Ω ħ x (y + z) = chi Ω ħ x y * chi Ω ħ x z := by
  simp only [chi, ← Complex.exp_add, hΩr]; congr 1; push_cast; ring

theorem wop_mul (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
    (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (z z' : Z) :
    wop Ω ħ z * wop Ω ħ z' = chi Ω ħ z z' • wop Ω ħ (z + z') := by
  apply LinearMap.ext; intro f; funext x
  simp only [Module.End.mul_apply, wop, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [chi_add_left ħ hΩl, chi_add_right ħ hΩr, add_assoc]
  ring

theorem omega_zero_right (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (x : Z) : Ω x 0 = 0 := by
  have := hΩr x 0 0; simp at this; linarith

theorem wop_zero (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) : wop Ω ħ 0 = 1 := by
  apply LinearMap.ext; intro f; funext x
  simp [wop, chi, omega_zero_right hΩr]




theorem chi_ne_zero (x z : Z) : chi Ω ħ x z ≠ 0 := Complex.exp_ne_zero _

theorem chi_neg (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
    (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (z : Z) :
    chi Ω ħ (-z) z = chi Ω ħ z (-z) := by
  have h1 : Ω (-z) z = -Ω z z := by
    have := hΩl (-z) z z; rw [neg_add_cancel] at this
    have h0 : Ω 0 z = 0 := by have := hΩl 0 0 z; simp at this; linarith
    linarith
  have h2 : Ω z (-z) = -Ω z z := by
    have := hΩr z (-z) z; rw [neg_add_cancel, omega_zero_right hΩr] at this; linarith
  simp only [chi, h1, h2]

/-- The Weyl operator as a unit. -/
noncomputable def wunit (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
    (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (z : Z) : (Module.End ℂ (Z → ℂ))ˣ where
  val := wop Ω ħ z
  inv := (chi Ω ħ z (-z))⁻¹ • wop Ω ħ (-z)
  val_inv := by
    rw [mul_smul_comm, wop_mul ħ hΩl hΩr, add_neg_cancel, wop_zero ħ hΩr, smul_smul,
      inv_mul_cancel₀ (chi_ne_zero ħ z (-z)), one_smul]
  inv_val := by
    rw [smul_mul_assoc, wop_mul ħ hΩl hΩr, neg_add_cancel, wop_zero ħ hΩr, smul_smul,
      chi_neg ħ hΩl hΩr, inv_mul_cancel₀ (chi_ne_zero ħ z (-z)), one_smul]


end WeylConstruction

/-- **Existence of the Weyl realization.** For every biadditive form `Ω` and every
`ħ ≠ 0` a Weyl system exists. It is constructed above on the linear operators of
`Z → ℂ`, `(W z f)(x) = exp(i Ω(x, z) / 2ħ) f(x + z)`; it is no longer an axiom.

References: H. Weyl, *Gruppentheorie und Quantenmechanik* (Hirzel, 1928);
M. H. Stone, Proc. Natl. Acad. Sci. USA 16 (1930) 172–175; J. von Neumann,
Math. Ann. 104 (1931) 570–578; O. Bratteli and D. W. Robinson, *Operator Algebras
and Quantum Statistical Mechanics 2* (Springer, 1997), §5.2.2. -/
theorem weyl_exists (Z : Type) [AddCommGroup Z] (Ω : Z → Z → ℝ)
    (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
    (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z)
    (ħ : ℝ) (_hħ : ħ ≠ 0) : Nonempty (WeylSystem Z Ω ħ) := by
  haveI : Nonempty Z := ⟨0⟩
  exact ⟨{ A := Module.End ℂ (Z → ℂ)
           W := wunit ħ hΩl hΩr
           rel := fun z z' => wop_mul ħ hΩl hΩr z z' }⟩

end QEG.Std
