module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Section 6: one pole, constant `U`, one normalization, DeWitt

* `quadratic_rigid`: every real quadratic form is congruent to one of the finitely
  many sign normal forms (Sylvester). The quadratic level carries no continuous
  invariant, so it is a determined closed grade (Theorem 3.8 with Theorem 4.1).
* Proposition 6.1 (pole-count grading): with one zero, all nonzero zeros of one
  sign are congruent under dilation (no continuous invariant); with two zeros the
  ratio of the zeros is a dilation-invariant taking every real value, a continuous
  invariant, i.e. a coupling. So the first closed grade is one simple zero.
* Theorem 6.2 (constancy of `U`): a polynomial symbol homogeneous under dilation
  is a single monomial.
* Proposition 6.3: the bare return `D Φ = I` forces `h = κ g`; inversion gives
  `κ⁻¹`.
* DeWitt form: on the transversal `k^μ h_{μν} = -b k_ν tr h` a relabelling
  `δh = k ⊗ ξ + ξ ⊗ k` lies inside the transversal only for `ξ = 0` when
  `b = -1/2`, while for `b = -1` the relabelling along `ξ = k` does. So
  `b = -1/2`.
-/

namespace QEG.Pole

/-! ## Rigidity of the quadratic level -/

/-- **The quadratic level is rigid (Sylvester).** Every real quadratic form on a
finite-dimensional space is congruent to `∑ wᵢ xᵢ²` with signs `wᵢ ∈ {-1, 0, 1}`:
finitely many congruence classes, hence no continuous invariant. -/
theorem quadratic_rigid {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Q : QuadraticForm ℝ M) :
    ∃ w : Fin (Module.finrank ℝ M) → SignType,
      QuadraticMap.Equivalent Q (QuadraticMap.weightedSumSquares ℝ fun i ↦ (w i : ℝ)) :=
  Q.equivalent_signType_weighted_sum_squared

/-! ## Proposition 6.1: one simple zero -/

/-- **One zero: no continuous invariant.** Two nonzero zeros of the same sign are
related by a dilation `z ↦ λ z`, `λ > 0`. -/
theorem one_zero_congruent (z w : ℝ) (hz : 0 < z * w) :
    ∃ l : ℝ, 0 < l ∧ l * z = w := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  refine ⟨w / z, ?_, by field_simp⟩
  rcases lt_or_gt_of_ne hz0 with h | h
  · have : w < 0 := by nlinarith
    exact div_pos_of_neg_of_neg this h
  · have : 0 < w := by nlinarith
    exact div_pos this h

/-- **Two zeros: a continuous invariant.** The ratio of the two zeros is invariant
under every dilation and takes every nonzero real value: a continuum of
inequivalent realizations, i.e. a coupling, which Proposition 3.7 excludes. -/
theorem two_zeros_invariant :
    (∀ (l z₁ z₂ : ℝ), l ≠ 0 → z₁ ≠ 0 → (l * z₂) / (l * z₁) = z₂ / z₁) ∧
    (∀ r : ℝ, ∃ z₁ z₂ : ℝ, z₁ ≠ 0 ∧ z₂ / z₁ = r) := by
  refine ⟨fun l z₁ z₂ hl hz => by field_simp, fun r => ⟨1, r, one_ne_zero, by simp⟩⟩

/-! ## Theorem 6.2: a homogeneous symbol is a monomial -/

open Polynomial in
/-- **Constancy of `U`.** If a polynomial symbol satisfies
`p(λ q) = λ^m p(q)` for every `λ > 0` and every `q`, all its coefficients except
the one of degree `m` vanish. With the nonzero term `q U(0)`, `m = 1` and `U` is
constant: a nonconstant `U` would compare different powers of `q` and record a
length. -/
theorem homogeneous_monomial (p : ℝ[X]) (m : ℕ)
    (h : ∀ l : ℝ, 0 < l → ∀ x : ℝ, p.eval (l * x) = l ^ m * p.eval x) (n : ℕ) (hn : n ≠ m) :
    p.coeff n = 0 := by
  -- compare coefficients of `p.comp (C 2 * X)` and `2^m • p`
  have hpoly : p.comp (C 2 * X) = C (2 ^ m) * p := by
    apply Polynomial.funext
    intro x
    simp [eval_comp, h 2 two_pos]
  have hc := congrArg (fun q => q.coeff n) hpoly
  simp only [coeff_C_mul] at hc
  rw [show p.comp (C 2 * X) = p.comp (C 2 * X) from rfl] at hc
  have hcomp : (p.comp (C 2 * X)).coeff n = 2 ^ n * p.coeff n := by
    rw [comp_C_mul_X_coeff, mul_comm]
  rw [hcomp] at hc
  have h2 : (2 : ℝ) ^ n ≠ 2 ^ m := by
    intro he
    exact hn (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast he))
  have : (2 ^ n - 2 ^ m) * p.coeff n = 0 := by rw [sub_mul]; linarith
  rcases mul_eq_zero.mp this with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) h2
  · exact h3

/-! ## Proposition 6.3: one normalization -/

/-- **One normalization of the carrier response.** If the bare source
`J = -κ g v` is answered by `Φ v = -h⁻¹ J` and the bare return reads the same
datum, `Φ = id`, then the Hessian is `h = κ g`. -/
theorem one_normalization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h g : V ≃ₗ[ℝ] V) (κ : ℝ)
    (hret : ∀ v, h.symm (κ • g v) = v) : ∀ v, h v = κ • g v := by
  intro v
  have := congrArg h (hret v)
  simpa using this.symm

/-- Inversion inherits `κ⁻¹`: `(κ K)⁻¹ = κ⁻¹ K⁻¹`. -/
theorem normalization_inverse (κ k : ℝ) : (κ * k)⁻¹ = κ⁻¹ * k⁻¹ := mul_inv κ k

/-! ## The DeWitt form: `b = -1/2` -/

section DeWitt

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)

/-- The relabelling `δh = k ⊗ ξ + ξ ⊗ k` lies in the transversal
`k^μ h_{μν} = -b k_ν tr h` exactly when
`B(k,k) ξ + B(k,ξ) k = -2 b B(k,ξ) k`. -/
def GaugeInTransversal (b : ℝ) (k ξ : V) : Prop :=
  B k k • ξ + B k ξ • k = (-2 * b * B k ξ) • k

/-- **`b = -1/2`: the transversal contains no relabelling direction** at a
non-null `k`. -/
theorem dewitt_half (k ξ : V) (hk : B k k ≠ 0) :
    GaugeInTransversal B (-1/2) k ξ ↔ ξ = 0 := by
  constructor
  · intro h
    unfold GaugeInTransversal at h
    have : B k k • ξ = 0 := by
      have e : (-2 * (-1/2 : ℝ) * B k ξ) • k = B k ξ • k := by norm_num
      rw [e] at h
      simpa using h
    exact (smul_eq_zero.mp this).resolve_left hk
  · rintro rfl
    simp [GaugeInTransversal]

/-- **`b = -1`: the relabelling along `ξ = k` lies inside the transversal**, so
`b = -1` does not fix the relabelling freedom. -/
theorem dewitt_minus_one (k : V) :
    GaugeInTransversal B (-1) k k := by
  unfold GaugeInTransversal
  rw [← add_smul]
  congr 1
  ring

end DeWitt

end QEG.Pole
