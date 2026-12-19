module

public import Mathlib

/-!
# Paper IV: characteristic classes of the triplet bundle

Theorem `thm:qegIVtripletBundleTopology` and Corollary `cor:qegIVchargePlaneWhitneyComplement`, the
computation in `H^*(ℝP²; ℤ₂) = ℤ₂[a]/(a³)` (the bundle identifications, the Whitney formula,
`w(L) = 1 + a` and the Pin criteria are cited):

* `triplet_sw`: `w(E₃) = (1 + a)³ = 1 + a + a²`;
* `pin_minus`: `w₂ + w₁² = 0`, for `E₃` and every pullback;
* `a_sq_ne_zero`: `w₂(E₃) = a² ≠ 0` (no `Pin⁺(3)`, no spin structure);
* `pin_count`: two `Pin⁻(3)` structures;
* `plane_inverse`, `plane_classes`: `w(Π) = (1 + a + a²)⁻¹ = 1 + a`, so `w₁(Π) = a`, `w₂(Π) = 0`.
-/

@[expose] public section

namespace QEG.PaperIV.TripletClasses
open Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

/-- **Stiefel–Whitney class of the triplet bundle** (Thm. `thm:qegIVtripletBundleTopology`): with
`E₃ ≃ ℝ ⊕ TℝP²` and `TℝP² ⊕ ℝ ≃ 3L` (Whitney formula and `w(L) = 1 + a`, cited), in
`ℤ₂[a]/(a³)` one has `w(E₃) = (1 + a)³ = 1 + a + a²`. -/
theorem triplet_sw (a : R) (ha : a ^ 3 = 0) : (1 + a) ^ 3 = 1 + a + a ^ 2 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination (a + a ^ 2) * h2 + ha

/-- **Pin criteria**: `w₂ + w₁² = a² + a² = 0`, so `Pin⁻(3)` structures exist; the same holds for every
pullback `d^*E₃` by naturality (`b = d^*a`). -/
theorem pin_minus (b : R) : b ^ 2 + b ^ 2 = 0 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination b ^ 2 * h2

/-- **The charged plane** (Cor. `cor:qegIVchargePlaneWhitneyComplement`): `E₃ ⊕ Π` is trivial, and
`(1 + a + a²)(1 + a) = 1` in `ℤ₂[a]/(a³)`, so `w(Π) = 1 + a`. -/
theorem plane_inverse (a : R) (ha : a ^ 3 = 0) : (1 + a + a ^ 2) * (1 + a) = 1 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  linear_combination (a + a ^ 2) * h2 + ha

/-- In `ℤ₂[a]`, `a² ∉ (a³)`: `w₂(E₃) = a² ≠ 0`, so `Pin⁺(3)` is obstructed and `E₃` is not spin. -/
theorem a_sq_ne_zero : ¬ ((X : (ZMod 2)[X]) ^ 3 ∣ X ^ 2) := by
  intro h
  have := Polynomial.natDegree_le_of_dvd h (pow_ne_zero 2 X_ne_zero)
  simp at this

/-- **Uniqueness of the plane classes**: if `w(Π) = 1 + c₁a + c₂a²` with `(1 + a + a²)w(Π) ≡ 1`
modulo `a³` in `ℤ₂[a]`, then `c₁ = 1` and `c₂ = 0`: `w₁(Π) = a`, `w₂(Π) = 0`. -/
theorem plane_classes (c₁ c₂ : ZMod 2)
    (h : (X : (ZMod 2)[X]) ^ 3 ∣ (1 + X + X ^ 2) * (1 + C c₁ * X + C c₂ * X ^ 2) - 1) :
    c₁ = 1 ∧ c₂ = 0 := by
  obtain ⟨q, hq⟩ := h
  have e : (1 + X + X ^ 2) * (1 + C c₁ * X + C c₂ * X ^ 2) - 1 =
      C (1 + c₁) * X + C (1 + c₁ + c₂) * X ^ 2 + C (c₁ + c₂) * X ^ 3 + C c₂ * X ^ 4 := by
    simp only [map_add, map_one]; ring
  rw [e] at hq
  have k1 := congrArg (fun p : (ZMod 2)[X] => p.coeff 1) hq
  have k2 := congrArg (fun p : (ZMod 2)[X] => p.coeff 2) hq
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_X_pow_mul'] at k1 k2
  norm_num at k1 k2
  clear hq e q
  revert k1 k2; revert c₁ c₂; decide

/-- `H¹(ℝP²; ℤ₂) = ℤ₂` has two elements: `Pin⁻(3)` structures, a torsor under it (cited), number two. -/
theorem pin_count : Fintype.card (ZMod 2) = 2 := ZMod.card 2

end QEG.PaperIV.TripletClasses
