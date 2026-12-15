module

public import QEG.Unification.Independence

@[expose] public section

/-!
# Gravity and electromagnetism: the invariant quadratic forms of the radiative content

The radiative content at a null momentum is the weight-two strain plane plus the weight-one
connection plane (Theorem 4.1). Every real bilinear form on it that is invariant under the
rotations about the momentum is fixed by two numbers:

* `cross_invariant_zero`: an invariant bilinear pairing between the weight-two and the
  weight-one plane vanishes, so the invariant form has no mixed block;
* `block_invariant_scalar`: an invariant symmetric bilinear form on a plane of nonzero
  weight is a multiple of the Euclidean form;
* `invariant_two_parameters`: hence an invariant symmetric form on the radiative content is
  `κ₂ ⟨·,·⟩ ⊕ κ₁ ⟨·,·⟩`; with the common modulus `κ = κ₂`, the only dimensionless parameter
  left is the ratio `κ₁ / κ₂` of the two blocks.
-/

namespace QEG.Unification

open Complex

/-- The Euclidean form on a plane identified with `ℂ`. -/
def eucl (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

theorem rot_quarter (n : ℤ) (hn : n ≠ 0) (z : ℂ) :
    rot n (Real.pi / (2 * n)) z = I * z := by
  unfold rot
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have : ((n : ℝ) * (Real.pi / (2 * n)) : ℝ) = Real.pi / 2 := by
    field_simp
  rw [this]
  have h : exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    rw [show (((Real.pi / 2 : ℝ) : ℂ) * I) = (Real.pi / 2 : ℂ) * I by push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  rw [h]

/-- An invariant pairing between the weight-two and the weight-one plane vanishes. -/
theorem cross_invariant_zero (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)
    (hB : ∀ θ z w, B (rot 2 θ z) (rot 1 θ w) = B z w) : B = 0 := by
  ext z w
  have h := hB Real.pi z w
  rw [rot_pi_two, rot_pi_one, map_neg] at h
  simp only [LinearMap.zero_apply]
  linarith

theorem bilin_expand (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ) (z w : ℂ) :
    B z w = z.re * w.re * B 1 1 + z.re * w.im * B 1 I + z.im * w.re * B I 1
      + z.im * w.im * B I I := by
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hw : w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, hw]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- An invariant symmetric bilinear form on a plane of nonzero weight is a multiple of the
Euclidean form. -/
theorem block_invariant_scalar (n : ℤ) (hn : n ≠ 0) (B : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)
    (hsymm : ∀ z w, B z w = B w z)
    (hB : ∀ θ z w, B (rot n θ z) (rot n θ w) = B z w) :
    ∃ c : ℝ, ∀ z w, B z w = c * eucl z w := by
  have hq : ∀ z w, B (I * z) (I * w) = B z w := fun z w => by
    have := hB (Real.pi / (2 * n)) z w
    rwa [rot_quarter n hn, rot_quarter n hn] at this
  have h11 : B I I = B 1 1 := by simpa using hq 1 1
  have h1I : B I (-1) = B 1 I := by
    have := hq 1 I
    simpa [Complex.I_mul_I] using this
  have hneg : B I (-1) = - B I 1 := by rw [map_neg]
  have hsym := hsymm 1 I
  have h0 : B 1 I = 0 := by linarith
  have h0' : B I 1 = 0 := by linarith
  refine ⟨B 1 1, fun z w => ?_⟩
  rw [bilin_expand, h0, h0', h11]
  unfold eucl
  ring

/-- **Invariant forms of the radiative content.** A rotation-invariant symmetric form on the
weight-two plane plus the weight-one plane is fixed by two numbers, one for each block, and
has no mixed term. -/
theorem invariant_two_parameters (B₂ B₁ X : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ)
    (h₂s : ∀ z w, B₂ z w = B₂ w z) (h₁s : ∀ z w, B₁ z w = B₁ w z)
    (h₂ : ∀ θ z w, B₂ (rot 2 θ z) (rot 2 θ w) = B₂ z w)
    (h₁ : ∀ θ z w, B₁ (rot 1 θ z) (rot 1 θ w) = B₁ z w)
    (hX : ∀ θ z w, X (rot 2 θ z) (rot 1 θ w) = X z w) :
    X = 0 ∧ ∃ κ₂ κ₁ : ℝ, (∀ z w, B₂ z w = κ₂ * eucl z w) ∧ (∀ z w, B₁ z w = κ₁ * eucl z w) :=
  ⟨cross_invariant_zero X hX, by
    obtain ⟨κ₂, hκ₂⟩ := block_invariant_scalar 2 (by norm_num) B₂ h₂s h₂
    obtain ⟨κ₁, hκ₁⟩ := block_invariant_scalar 1 (by norm_num) B₁ h₁s h₁
    exact ⟨κ₂, κ₁, hκ₂, hκ₁⟩⟩

/-- With the common modulus factored out, the two blocks differ by one dimensionless
number, the ratio of their coefficients. -/
theorem one_relative_parameter (κ κ₂ κ₁ : ℝ) (hκ : κ ≠ 0) (h₂ : κ₂ = κ) :
    ∃ r : ℝ, κ₂ = κ * 1 ∧ κ₁ = κ * r :=
  ⟨κ₁ / κ, by rw [h₂, mul_one], by field_simp⟩

end QEG.Unification
