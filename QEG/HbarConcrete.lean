module

public import QEG.Master

@[expose] public section

/-!
# QEG, Paper I, Proposition 8.1 (`ħ ≠ 0`) on the actual realizations

The Weyl realizations of the reduced Cauchy data `(Z, Ω)` form one family indexed by
`ħ`; `ħ = 0` is the commutative (classical) one, whose relations are
`W z W z' = W (z + z')`. With the Weyl system now constructed (`Std.weyl_exists` is a
theorem):

* `factor_ratio`: the commutation factor of the family is `exp(i Ω(z, z') / ħ)`.
* `classical_not_implements`: in the classical realization the product implements no
  return, so a second operation (the Poisson bracket) is needed to carry the flows.
* `hbar_ne_zero_of_implements`: a realization in which the product alone implements
  the returns has `ħ ≠ 0`.
* `prop81`: for a nonzero `Ω`, the one-operation realization exists (some `ħ ≠ 0`), and
  every one-operation realization has `ħ ≠ 0`. By economy (Prop. 3.4) the primitive
  realization is this one.
-/

namespace QEG

open Std

variable {Z : Type} [AddCommGroup Z] {Ω : Z → Z → ℝ}

/-- The commutation factor of the Weyl family. -/
theorem factor_ratio (hanti : ∀ x y, Ω y x = -Ω x y) (ħ : ℝ) (z z' : Z) :
    Complex.exp (Complex.I * ((Ω z z' / (2 * ħ) : ℝ) : ℂ)) /
      Complex.exp (Complex.I * ((Ω z' z / (2 * ħ) : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((Ω z z' / ħ : ℝ) : ℂ)) := by
  rw [← Complex.exp_sub, hanti z z']
  congr 1
  push_cast
  by_cases hħ : ħ = 0
  · subst hħ; simp
  · field_simp; ring

/-- **Classical realization.** For `ħ = 0` the product implements no return. -/
theorem classical_not_implements (ws : WeylSystem Z Ω 0) :
    letI := ws.ring; letI := ws.alg; letI := ws.nontriv
    ¬ ProductImplements ws.W := by
  letI := ws.ring; letI := ws.alg; letI := ws.nontriv
  intro h
  have hrel : ∀ x y, (ws.W x : ws.A) * ws.W y =
      Complex.exp (Complex.I * ((Ω x y / (2 * 0) : ℝ) : ℂ)) • (ws.W (x + y) : ws.A) := ws.rel
  have h1 : ∀ x y : Z, Complex.exp (Complex.I * ((Ω x y / (2 * 0) : ℝ) : ℂ)) /
      Complex.exp (Complex.I * ((Ω y x / (2 * 0) : ℝ) : ℂ)) = 1 := by
    intro x y; simp
  obtain ⟨z, z', hne⟩ := h
  exact hne (weyl_conj_trivial ws.W _ hrel (fun _ _ => Complex.exp_ne_zero _) h1 z z')

/-- **A one-operation realization has `ħ ≠ 0`.** -/
theorem hbar_ne_zero_of_implements {ħ : ℝ} (ws : WeylSystem Z Ω ħ) :
    letI := ws.ring; letI := ws.alg; letI := ws.nontriv
    ProductImplements ws.W → ħ ≠ 0 := by
  intro h hħ
  subst hħ
  exact classical_not_implements ws h

/-- **Proposition 8.1.** For biadditive antisymmetric `Ω` with some `Ω(z, z') ≠ 0`:
the classical realization implements no return with its product; some realization with
`ħ ≠ 0` implements the returns with its product alone; and every realization that does
has `ħ ≠ 0`. -/
theorem prop81 (hΩl : ∀ x y z, Ω (x + y) z = Ω x z + Ω y z)
    (hΩr : ∀ x y z, Ω x (y + z) = Ω x y + Ω x z) (hanti : ∀ x y, Ω y x = -Ω x y)
    (hnd : ∃ z z', Ω z z' ≠ 0) :
    (∀ ws : WeylSystem Z Ω 0,
      letI := ws.ring; letI := ws.alg; letI := ws.nontriv; ¬ ProductImplements ws.W) ∧
    (∃ ħ : ℝ, ħ ≠ 0 ∧ ∃ ws : WeylSystem Z Ω ħ,
      letI := ws.ring; letI := ws.alg; letI := ws.nontriv; ProductImplements ws.W) ∧
    (∀ (ħ : ℝ) (ws : WeylSystem Z Ω ħ),
      letI := ws.ring; letI := ws.alg; letI := ws.nontriv; ProductImplements ws.W → ħ ≠ 0) := by
  refine ⟨classical_not_implements, ?_, fun ħ ws => hbar_ne_zero_of_implements ws⟩
  obtain ⟨z, z', hzz⟩ := hnd
  set ħ : ℝ := Ω z z' / Real.pi with hħdef
  have hħ : ħ ≠ 0 := div_ne_zero hzz Real.pi_ne_zero
  refine ⟨ħ, hħ, ?_⟩
  obtain ⟨ws⟩ := weyl_exists Z Ω hΩl hΩr ħ hħ
  refine ⟨ws, ?_⟩
  letI := ws.ring; letI := ws.alg; letI := ws.nontriv
  have hrel : ∀ x y, (ws.W x : ws.A) * ws.W y =
      Complex.exp (Complex.I * ((Ω x y / (2 * ħ) : ℝ) : ℂ)) • (ws.W (x + y) : ws.A) := ws.rel
  refine ⟨z, z', weyl_conj_ne ws.W _ hrel z z' (Complex.exp_ne_zero _) ?_⟩
  rw [factor_ratio hanti ħ z z']
  have : Ω z z' / ħ = Real.pi := by
    rw [hħdef]; field_simp
  rw [this, mul_comm, Complex.exp_pi_mul_I]
  norm_num

end QEG
