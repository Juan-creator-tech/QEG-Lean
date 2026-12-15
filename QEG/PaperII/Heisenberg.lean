module

public import Mathlib

@[expose] public section

/-!
# Paper II, Section 7: the Heisenberg extension and the restriction of the action character

`Z` is a space of Cauchy data with an antisymmetric biadditive form `Ω` (the carrier
boundary form) taking values in the action line `ℝ`.

* `heis_assoc`, `heis_one`, `heis_inv`: the product
  `(x, A)(y, B) = (x + y, A + B + ½ Ω(x, y))` is a group law.
* `heis_central_iff`: for a nondegenerate `Ω`, an element is central exactly when its
  data part vanishes: the centre is the action line.
* `heis_restrict_mul`: restricting to a subgroup of data (the TT block) is a homomorphism
  that is the identity on the action line, so the restricted extension carries the same
  central line.
* `hbar_unique`: two action units whose characters `A ↦ exp(iA/ħ)` agree on the action
  line are equal. A sector cannot carry an action unit of its own.
-/

namespace QEG.PaperII

variable {Z : Type*} [AddCommGroup Z]

/-- The Heisenberg product. -/
noncomputable def heisMul (Ω : Z →+ Z →+ ℝ) (p q : Z × ℝ) : Z × ℝ :=
  (p.1 + q.1, p.2 + q.2 + (1 / 2) * Ω p.1 q.1)

theorem heis_assoc (Ω : Z →+ Z →+ ℝ) (p q r : Z × ℝ) :
    heisMul Ω (heisMul Ω p q) r = heisMul Ω p (heisMul Ω q r) := by
  simp only [heisMul, map_add, AddMonoidHom.add_apply, Prod.mk.injEq]
  constructor
  · abel
  · ring

theorem heis_one (Ω : Z →+ Z →+ ℝ) (p : Z × ℝ) :
    heisMul Ω (0, 0) p = p ∧ heisMul Ω p (0, 0) = p := by
  simp [heisMul]

theorem heis_inv (Ω : Z →+ Z →+ ℝ) (hΩ : ∀ x y, Ω x y = -Ω y x) (p : Z × ℝ) :
    heisMul Ω p (-p.1, -p.2) = (0, 0) := by
  have h0 : Ω p.1 p.1 = 0 := by have := hΩ p.1 p.1; linarith
  simp [heisMul, h0]

/-- **The centre is the action line.** -/
theorem heis_central_iff (Ω : Z →+ Z →+ ℝ) (hΩ : ∀ x y, Ω x y = -Ω y x)
    (hnd : ∀ x, x ≠ 0 → ∃ y, Ω x y ≠ 0) (p : Z × ℝ) :
    (∀ q, heisMul Ω p q = heisMul Ω q p) ↔ p.1 = 0 := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨y, hy⟩ := hnd p.1 hp
    have := congrArg Prod.snd (h (y, 0))
    simp only [heisMul] at this
    rw [hΩ y p.1] at this
    exact hy (by linarith)
  · intro h q
    simp [heisMul, h, add_comm]

/-- **Restriction to a block of data keeps the action line.** -/
theorem heis_restrict_mul (Ω : Z →+ Z →+ ℝ) (V : AddSubgroup Z) (p q : V × ℝ) :
    heisMul Ω ((p.1 : Z), p.2) ((q.1 : Z), q.2) =
      (((p.1 + q.1 : V) : Z), p.2 + q.2 + (1 / 2) * Ω p.1 q.1) := by
  simp [heisMul]

/-- **One action unit.** Two positive action units whose characters agree on the whole
action line coincide. -/
theorem hbar_unique (ħ ħ' : ℝ) (hħ : 0 < ħ) (hħ' : 0 < ħ')
    (h : ∀ A : ℝ, Complex.exp (Complex.I * ((A / ħ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((A / ħ' : ℝ) : ℂ))) : ħ = ħ' := by
  by_contra hne
  set c := 1 / ħ - 1 / ħ' with hc
  have hc0 : c ≠ 0 := by
    intro h0; apply hne
    have : 1 / ħ = 1 / ħ' := by linarith
    field_simp at this; linarith
  have hA := h (Real.pi / c)
  have key : Complex.exp (Complex.I * ((Real.pi / c / ħ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi / c / ħ' : ℝ) : ℂ)) * (-1) := by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    have : Real.pi / c / ħ = Real.pi / c / ħ' + Real.pi := by
      rw [hc]; field_simp; ring
    rw [this]; push_cast; ring
  rw [hA] at key
  have hne0 : Complex.exp (Complex.I * ((Real.pi / c / ħ' : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have : (1 : ℂ) = -1 := by
    have := mul_left_cancel₀ hne0 (key.symm.trans (mul_one _).symm).symm
    exact this
  norm_num at this

end QEG.PaperII
