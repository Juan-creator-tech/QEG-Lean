module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Proposition 8.1: the algebraic core of `ħ ≠ 0`

The proposition compares two realizations of the reduced Cauchy data and their
returns. This file proves the two algebraic facts the comparison rests on:

* in a commutative realization every conjugation is the identity, so the product
  alone implements no nontrivial return (a second operation, the Poisson bracket,
  is needed to carry the symplectic flows);
* with Weyl relations whose commutation factor is nontrivial, conjugation by a
  Weyl element multiplies another Weyl element by that factor, so the product
  alone implements the returns, and the realization is not commutative.
-/

namespace QEG

/-- **Commutative realization.** Conjugation by a unit is the identity. -/
theorem conj_trivial_of_comm {M : Type*} [CommMonoid M] (u : Mˣ) (x : M) :
    (u : M) * x * ↑u⁻¹ = x := by
  rw [mul_comm (u : M) x, mul_assoc, Units.mul_inv, mul_one]

section Weyl

variable {A Z : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup Z]

/-- **Weyl realization.** If `W z * W z' = c z z' • W (z + z')`, conjugation by
`W z` multiplies `W z'` by the commutation factor `c z z' / c z' z`. -/
theorem weyl_conj (Wf : Z → Aˣ) (c : Z → Z → ℂ)
    (hW : ∀ z z', (Wf z : A) * Wf z' = c z z' • (Wf (z + z') : A))
    (z z' : Z) (hc : c z' z ≠ 0) :
    (Wf z : A) * Wf z' * ↑(Wf z)⁻¹ = (c z z' / c z' z) • (Wf z' : A) := by
  have h1 := hW z z'
  have h2 := hW z' z
  rw [add_comm z' z] at h2
  -- W z W z' = (c z z' / c z' z) • (W z' W z)
  have key : (Wf z : A) * Wf z' = (c z z' / c z' z) • ((Wf z' : A) * Wf z) := by
    rw [h1, h2, smul_smul, div_mul_cancel₀ _ hc]
  rw [key, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

/-- **Nontrivial factor ⇒ nontrivial return.** If the commutation factor differs
from `1`, conjugation by `W z` moves `W z'`: the product implements a nontrivial
return. -/
theorem weyl_conj_ne [Nontrivial A] (Wf : Z → Aˣ) (c : Z → Z → ℂ)
    (hW : ∀ z z', (Wf z : A) * Wf z' = c z z' • (Wf (z + z') : A))
    (z z' : Z) (hc : c z' z ≠ 0) (hne : c z z' / c z' z ≠ 1) :
    (Wf z : A) * Wf z' * ↑(Wf z)⁻¹ ≠ (Wf z' : A) := by
  rw [weyl_conj Wf c hW z z' hc]
  intro h
  set r := c z z' / c z' z
  have h0 : (r - 1) • (Wf z' : A) = 0 := by rw [sub_smul, one_smul, h, sub_self]
  have h1 : algebraMap ℂ A (r - 1) * (Wf z' : A) = 0 := by
    rw [← Algebra.smul_def]; exact h0
  have h2 : algebraMap ℂ A (r - 1) = 0 := by
    have := congrArg (· * ((Wf z')⁻¹ : Aˣ).val) h1
    simpa [mul_assoc] using this
  have h3 : r - 1 = 0 := by
    have hinj := (algebraMap ℂ A).injective
    exact hinj (by rw [h2, map_zero])
  exact hne (sub_eq_zero.mp h3)

/-- **A commutative realization cannot carry a nontrivial Weyl factor.** -/
theorem weyl_not_comm [Nontrivial A] (Wf : Z → Aˣ) (c : Z → Z → ℂ)
    (hW : ∀ z z', (Wf z : A) * Wf z' = c z z' • (Wf (z + z') : A))
    (z z' : Z) (hc : c z' z ≠ 0) (hne : c z z' / c z' z ≠ 1) :
    ¬ ∀ a b : A, a * b = b * a := by
  intro hcomm
  apply weyl_conj_ne Wf c hW z z' hc hne
  rw [hcomm (Wf z : A) (Wf z'), mul_assoc, Units.mul_inv, mul_one]


/-- **Trivial factor ⇒ no return.** If every commutation factor is `1`,
conjugation by any Weyl element fixes every Weyl element: the product implements
no return on the Weyl elements. Together with `weyl_conj_ne`, the product alone
implements a nontrivial return exactly when the central character is
nontrivial, that is `ħ ≠ 0`. -/
theorem weyl_conj_trivial (Wf : Z → Aˣ) (c : Z → Z → ℂ)
    (hW : ∀ z z', (Wf z : A) * Wf z' = c z z' • (Wf (z + z') : A))
    (hc : ∀ z z', c z' z ≠ 0) (h1 : ∀ z z', c z z' / c z' z = 1) (z z' : Z) :
    (Wf z : A) * Wf z' * ↑(Wf z)⁻¹ = (Wf z' : A) := by
  rw [weyl_conj Wf c hW z z' (hc z z'), h1, one_smul]

end Weyl

end QEG

namespace QEG

/-! ## Proposition 8.1 as a theorem of the principle of generation -/

section HbarEconomy

variable {A Z : Type*} [Ring A] [Algebra ℂ A] [AddCommGroup Z] [Nontrivial A]

/-- The product alone implements a nontrivial return on the Weyl elements. -/
def ProductImplements (Wf : Z → Aˣ) : Prop :=
  ∃ z z', (Wf z : A) * Wf z' * ↑(Wf z)⁻¹ ≠ (Wf z' : A)

/-- A commutative product implements no return. -/
theorem comm_not_implements (Wf : Z → Aˣ) (hcomm : ∀ a b : A, a * b = b * a) :
    ¬ ProductImplements Wf := by
  rintro ⟨z, z', h⟩
  apply h
  rw [hcomm (Wf z : A) (Wf z'), mul_assoc, Units.mul_inv, mul_one]

/-- The product implements a nontrivial return exactly when the central character
is nontrivial. -/
theorem implements_iff_nontrivial (Wf : Z → Aˣ) (c : Z → Z → ℂ)
    (hW : ∀ z z', (Wf z : A) * Wf z' = c z z' • (Wf (z + z') : A))
    (hc : ∀ z z', c z' z ≠ 0) :
    ProductImplements Wf ↔ ∃ z z', c z z' / c z' z ≠ 1 := by
  constructor
  · rintro ⟨z, z', h⟩
    by_contra hall
    push Not at hall
    exact h (weyl_conj_trivial Wf c hW hc hall z z')
  · rintro ⟨z, z', hne⟩
    exact ⟨z, z', weyl_conj_ne Wf c hW z z' (hc z z') hne⟩

end HbarEconomy

/-- A candidate realization of the reduced Cauchy data and their returns: the
number of independent operations it uses on the data, whether its product is
commutative, and whether it implements the recorded returns. -/
structure CauchyRealization where
  ops : ℕ
  commutative : Prop
  implements : Prop

/-- **Proposition 8.1 (`ħ ≠ 0`) from economy.** Suppose
* every realization that implements the returns uses at least one operation;
* a one-operation realization with commutative product implements no return
  (`comm_not_implements`);
* a one-operation Weyl realization implements them (`implements_iff_nontrivial`
  with a nontrivial character).

Then a primitive realization, i.e. one that implements the returns with the fewest
operations (economy, Prop. 3.4), uses one operation and is not commutative: its
central character is nontrivial. -/
theorem primitive_noncommutative (q : CauchyRealization) (hq1 : q.ops = 1)
    (hq : q.implements)
    (hpos : ∀ r : CauchyRealization, r.implements → 1 ≤ r.ops)
    (hcomm1 : ∀ r : CauchyRealization, r.ops = 1 → r.commutative → ¬ r.implements)
    (p : CauchyRealization) (hp : p.implements)
    (hmin : ∀ r : CauchyRealization, r.implements → p.ops ≤ r.ops) :
    p.ops = 1 ∧ ¬ p.commutative := by
  have h1 : p.ops = 1 := le_antisymm (hq1 ▸ hmin q hq) (hpos p hp)
  exact ⟨h1, fun hc => hcomm1 p h1 hc hp⟩

end QEG
