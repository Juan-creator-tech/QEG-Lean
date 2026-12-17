module

public import Mathlib

/-!
# Uniqueness of the positive-frequency complex structure (Kay), finite families of modes

Let `E` be a finite-dimensional real inner product space (the energy completion of a finite
family of modes) and `A` the generator of the flow, skew-adjoint and injective. A complex
structure `J` (`J² = -1`) commuting with `A` whose frequency `-JA` is positive is unique.
The proof rests on the uniqueness of positive square roots, proved here from the spectral
theorem.
-/

@[expose] public section

open InnerProductSpace

namespace QEG.Foundations.Kay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

omit [FiniteDimensional ℝ E] in
/-- A positive symmetric map with `⟪Px, x⟫ = 0` annihilates `x`. -/
theorem apply_eq_zero_of_inner_self (P : E →ₗ[ℝ] E) (hP : P.IsSymmetric)
    (hpos : ∀ x, 0 ≤ ⟪P x, x⟫) (x : E) (hx : ⟪P x, x⟫ = 0) : P x = 0 := by
  have key : ∀ y, ⟪P x, y⟫ = 0 := by
    intro y
    set b := ⟪P x, y⟫
    set c := ⟪P y, y⟫
    have hc : 0 ≤ c := hpos y
    have hexp : ∀ t : ℝ, ⟪P (x + t • y), x + t • y⟫ = 2 * t * b + t ^ 2 * c := by
      intro t
      have hsym : ⟪P y, x⟫ = b := by rw [hP y x, real_inner_comm]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, hx, hsym]
      simp [b, c]; ring
    have h := hpos (x + (-b / (c + 1)) • y)
    rw [hexp] at h
    have hc1 : 0 < c + 1 := by linarith
    have : b ^ 2 * (c + 2) ≤ 0 := by
      have h' := mul_le_mul_of_nonneg_left h (le_of_lt (pow_pos hc1 2))
      field_simp at h'
      nlinarith [sq_nonneg b]
    nlinarith [sq_nonneg b]
  have := key (P x)
  exact inner_self_eq_zero.mp this

/-- **Uniqueness of positive square roots.** -/
theorem sq_root_unique (P Q : E →ₗ[ℝ] E) (hP : P.IsSymmetric) (hQ : Q.IsSymmetric)
    (hPp : ∀ x, 0 ≤ ⟪P x, x⟫) (hQp : ∀ x, 0 ≤ ⟪Q x, x⟫) (h : P * P = Q * Q) : P = Q := by
  set D := P - Q
  have hD : D.IsSymmetric := hP.sub hQ
  have hanti : ∀ x, (P + Q) (D x) = -(D ((P + Q) x)) := by
    intro x
    have h' := congrArg (fun T : E →ₗ[ℝ] E => T x) h
    simp only [mul_apply_eq_comp] at h'
    simp only [D, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub]
    rw [h']; abel
  set n := Module.finrank ℝ E
  have hzero : ∀ i : Fin n, D (hD.eigenvectorBasis rfl i) = 0 := by
    intro i
    set v := hD.eigenvectorBasis rfl i
    set lam := hD.eigenvalues rfl i
    have hv : D v = lam • v := by
      simp [v, lam]
    have hvn : ‖v‖ = 1 := (hD.eigenvectorBasis rfl).orthonormal.1 i
    -- `D (S v) = -lam • S v`
    have hS : D ((P + Q) v) = -(lam • (P + Q) v) := by
      have := hanti v; rw [hv, map_smul] at this; rw [this]; simp
    have h2 : lam * ⟪P v + Q v, v⟫ = 0 := by
      have e1 : ⟪D ((P + Q) v), v⟫ = ⟪(P + Q) v, D v⟫ := hD _ _
      rw [hS, hv, inner_neg_left, inner_smul_left, inner_smul_right] at e1
      simp at e1; linarith
    rcases mul_eq_zero.mp h2 with hl | hS0
    · rw [hv, hl, zero_smul]
    · have hsum : ⟪P v, v⟫ + ⟪Q v, v⟫ = 0 := by
        rw [← inner_add_left]; exact hS0
      have hp0 : ⟪P v, v⟫ = 0 := by linarith [hPp v, hQp v]
      have hq0 : ⟪Q v, v⟫ = 0 := by linarith [hPp v, hQp v]
      simp [D, apply_eq_zero_of_inner_self P hP hPp v hp0,
        apply_eq_zero_of_inner_self Q hQ hQp v hq0]
  have : D = 0 := (hD.eigenvectorBasis rfl).toBasis.ext fun i => by
    simpa using hzero i
  exact sub_eq_zero.mp this

/-- A positive-frequency complex structure for the flow generator `A`. -/
structure PositiveFrequency (A J : E →ₗ[ℝ] E) : Prop where
  sq : J * J = -1
  comm : J * A = A * J
  symm : (-(J * A)).IsSymmetric
  pos : ∀ x, 0 ≤ ⟪(-(J * A)) x, x⟫

/-- **Kay's uniqueness theorem** on a finite family of modes: for an injective generator,
the positive-frequency complex structure is unique. -/
theorem kay_unique (A J₁ J₂ : E →ₗ[ℝ] E) (hA : Function.Injective A)
    (h₁ : PositiveFrequency A J₁) (h₂ : PositiveFrequency A J₂) : J₁ = J₂ := by
  have hsq : ∀ J, PositiveFrequency A J → (-(J * A)) * (-(J * A)) = -(A * A) := by
    intro J hJ
    calc (-(J * A)) * (-(J * A)) = J * (A * J) * A := by noncomm_ring
      _ = J * (J * A) * A := by rw [hJ.comm]
      _ = (J * J) * (A * A) := by noncomm_ring
      _ = -(A * A) := by rw [hJ.sq]; noncomm_ring
  have hP := sq_root_unique _ _ h₁.symm h₂.symm h₁.pos h₂.pos
    ((hsq J₁ h₁).trans (hsq J₂ h₂).symm)
  have hJA : J₁ * A = J₂ * A := neg_inj.mp hP
  have hsurj : Function.Surjective A := LinearMap.injective_iff_surjective.mp hA
  ext x
  obtain ⟨y, rfl⟩ := hsurj x
  exact congrArg (fun T : E →ₗ[ℝ] E => T y) hJA

omit [FiniteDimensional ℝ E] in
/-- On a mode, `A = ω J` with `ω > 0`: `J` itself is the positive-frequency structure, and by
`kay_unique` it is the only one. -/
theorem mode_positiveFrequency (J : E →ₗ[ℝ] E) (hJ : J * J = -1) (ω : ℝ) (hω : 0 < ω) :
    PositiveFrequency (ω • J) J := by
  have hneg : -(J * (ω • J)) = ω • (1 : E →ₗ[ℝ] E) := by
    rw [mul_smul_comm, hJ, smul_neg, neg_neg]
  refine ⟨hJ, by rw [mul_smul_comm, smul_mul_assoc], ?_, ?_⟩
  · rw [hneg]; intro x y; simp [inner_smul_left, inner_smul_right]
  · intro x
    rw [hneg, LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_left]
    exact mul_nonneg hω.le real_inner_self_nonneg

/-- The mode structure is the unique positive-frequency structure of `ω J`. -/
theorem mode_unique (J J' : E →ₗ[ℝ] E) (hJ : J * J = -1) (ω : ℝ) (hω : 0 < ω)
    (h' : PositiveFrequency (ω • J) J') : J' = J := by
  have hinj : Function.Injective (ω • J) := by
    intro x y hxy
    have h1 := congrArg (fun z => (ω⁻¹ • J) z) hxy
    have hJJ : ∀ z, J (J z) = -z := fun z => by
      have := congrArg (fun T : E →ₗ[ℝ] E => T z) hJ; simpa using this
    simp only [LinearMap.smul_apply, map_smul, hJJ, smul_smul] at h1
    rw [mul_inv_cancel₀ hω.ne'] at h1
    simpa using h1
  exact kay_unique _ _ _ hinj h' (mode_positiveFrequency J hJ ω hω)

end QEG.Foundations.Kay
