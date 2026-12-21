module

public import QEG.PaperI.Persistence

/-!
# Paper I, §4: the one-pole Hessian as mechanics, the relabelling quotient, quadrature

* Theorem «Carrier Newton–Hooke normal form and action-orientation quotient»:
  `newtonHooke_first_variation` (first variation of the pole action, hence `M ü + K u = J`),
  `symmetric_commutant_real` (part (i)), `action_sign_involution` (part (ii)),
  `compliance_positive` (part (iii)).
* Theorem «Relabelling quotient of the symmetric carrier at a characteristic covector»:
  `relabel_scalar_injective`, `relabel_scalar_invariant`, `relabel_scalar_complete`,
  `relabel_vector_invariant`, `relabel_vector_complete`.
* Theorem «General-dimensional provenance of the tensor pole», the dimension:
  `tt_pole_dimension`.
* Lemma «Translations rotate the orbital quadrature factor»: `translation_rotation`,
  `quadrature_sq`, `no_quadrature_descent`.
* Proposition «The primitive return acts on the retained TT datum»: `cauchy_rotation_not_internal`,
  `velocity_not_function_of_configuration`, `return_never_through_zero`,
  `returned_velocity`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

/-! ## Newton–Hooke -/

section NewtonHooke

variable {n : ℕ}

/-- The pole Lagrangian `½⟨v, M v⟩ − ½⟨u, K u⟩ + ⟨J, u⟩`. -/
noncomputable def poleLag (M K : Matrix (Fin n) (Fin n) ℝ) (J u v : Fin n → ℝ) : ℝ :=
  (1 / 2) * (v ⬝ᵥ (M *ᵥ v)) - (1 / 2) * (u ⬝ᵥ (K *ᵥ u)) + J ⬝ᵥ u

/-- **First variation of the pole action.** For symmetric `M, K`, the Lagrangian varies by
`ε (⟨ζ, M v⟩ + ⟨η, J − K u⟩) + ε² (…)`: the Euler–Lagrange equation is
`d/dt (M u̇) = J − K u`, i.e. `M ü + K u = J`. -/
theorem newtonHooke_first_variation (M K : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M) (hK : Kᵀ = K)
    (J u v η ζ : Fin n → ℝ) (ε : ℝ) :
    poleLag M K J (u + ε • η) (v + ε • ζ) - poleLag M K J u v =
      ε * (ζ ⬝ᵥ (M *ᵥ v) + η ⬝ᵥ (J - K *ᵥ u)) +
        ε ^ 2 * ((1 / 2) * (ζ ⬝ᵥ (M *ᵥ ζ)) - (1 / 2) * (η ⬝ᵥ (K *ᵥ η))) := by
  have sM : v ⬝ᵥ (M *ᵥ ζ) = ζ ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have sK : u ⬝ᵥ (K *ᵥ η) = η ⬝ᵥ (K *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hK, dotProduct_comm]
  simp only [poleLag, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_sub, sM, sK]
  rw [dotProduct_comm J η]
  ring

/-- **Part (i).** On an irreducible block, an element of the commutant is `m + M'` with `M'`
skew for the invariant inner product (the non-real part of `ℂ` or `ℍ`); a symmetric one is real. -/
theorem symmetric_commutant_real (Mm M' : Matrix (Fin n) (Fin n) ℝ) (m : ℝ)
    (hdec : Mm = m • 1 + M') (hskew : M'ᵀ = -M') (hsym : Mmᵀ = Mm) : Mm = m • 1 := by
  have : M' = 0 := by
    have h := hsym
    rw [hdec, transpose_add, transpose_smul, transpose_one, hskew] at h
    have h2 : (2 : ℝ) • M' = 0 := by
      have : m • (1 : Matrix (Fin n) (Fin n) ℝ) + -M' - (m • 1 + M') = 0 := by rw [h, sub_self]
      rw [two_smul]; rw [← neg_eq_zero, ← this]; abel
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hdec, this, add_zero]

/-- The inverse of `−A` is `−A⁻¹` (also for singular `A`, where both vanish). -/
theorem matrix_inv_neg (A : Matrix (Fin n) (Fin n) ℝ) : (-A)⁻¹ = -A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ h])
  · have h0 : A.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at h
    have h' : ¬ IsUnit (-A).det := by
      rw [Matrix.det_neg, h0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h', neg_zero]

/-- **Part (ii), the action-sign involution.** `(M, K, J) ↦ (−M, −K, −J)` sends the
Euler–Lagrange operator to its negative, leaves the static and frequency responses unchanged, and
`(A, ħ) ↦ (−A, −ħ)` leaves every phase `A/ħ` unchanged. -/
theorem action_sign_involution (M K : Matrix (Fin n) (Fin n) ℝ) (J a u : Fin n → ℝ) (ω A ħ : ℝ) :
    ((-M) *ᵥ a + (-K) *ᵥ u - (-J) = -(M *ᵥ a + K *ᵥ u - J)) ∧
      (-K)⁻¹ *ᵥ (-J) = K⁻¹ *ᵥ J ∧
      (-(ω ^ 2) • (-M) + (-K))⁻¹ *ᵥ (-J) = (-(ω ^ 2) • M + K)⁻¹ *ᵥ J ∧
      (-A) / (-ħ) = A / ħ := by
  refine ⟨by simp [neg_mulVec]; abel, ?_, ?_, neg_div_neg_eq A ħ⟩
  · rw [matrix_inv_neg, neg_mulVec, mulVec_neg, neg_neg]
  · have : -(ω ^ 2) • (-M) + (-K) = -(-(ω ^ 2) • M + K) := by rw [smul_neg]; abel
    rw [this, matrix_inv_neg, neg_mulVec, mulVec_neg, neg_neg]

/-- **Part (iii).** On the action-oriented static representative the compliance `C = K⁻¹` is
symmetric and positive. -/
theorem compliance_positive (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.PosDef) (J₁ J₂ : Fin n → ℝ) :
    J₁ ⬝ᵥ (K⁻¹ *ᵥ J₂) = J₂ ⬝ᵥ (K⁻¹ *ᵥ J₁) ∧ 0 ≤ J₁ ⬝ᵥ (K⁻¹ *ᵥ J₁) := by
  have hC := hK.inv
  constructor
  · have hs : (K⁻¹)ᵀ = K⁻¹ := by
      have := hC.isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_comm]
  · have := hC.posSemidef.dotProduct_mulVec_nonneg J₁
    simpa using this

end NewtonHooke

/-! ## The relabelling quotient at a characteristic covector -/

/-- The scalar block of `2 k_(μ ξ_ν)`: `(δφ, δb, δψ) = (2k_u ξ_u, k_n ξ_u + k_u ξ_n, 2k_n ξ_n)`. -/
def relabelScalar (ku kn ξu ξn : ℝ) : ℝ × ℝ × ℝ := (2 * ku * ξu, kn * ξu + ku * ξn, 2 * kn * ξn)

/-- The vector block: `(δB_A, δE_A) = (k_u ξ_A, k_n ξ_A)`. -/
def relabelVector (ku kn ξA : ℝ) : ℝ × ℝ := (ku * ξA, kn * ξA)

/-- `Ξ = k_n² φ − 2 k_u k_n b + k_u² ψ`. -/
def Xi (ku kn : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := kn ^ 2 * p.1 - 2 * ku * kn * p.2.1 + ku ^ 2 * p.2.2

/-- `A^cmp_A = ρ_k⁻¹ (k_n B_A − k_u E_A)` (up to the positive factor `ρ_k⁻¹`). -/
def Acmp (ku kn : ℝ) (p : ℝ × ℝ) : ℝ := kn * p.1 - ku * p.2

/-- **The relabelling map is injective on the scalar block** (rank two for `k ≠ 0`). -/
theorem relabel_scalar_injective {ku kn : ℝ} (hk : ku ≠ 0 ∨ kn ≠ 0) {ξu ξn : ℝ}
    (h : relabelScalar ku kn ξu ξn = 0) : ξu = 0 ∧ ξn = 0 := by
  simp only [relabelScalar, Prod.mk_eq_zero, Prod.fst_zero, Prod.snd_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases hk with hu | hn
  · have : ξu = 0 := by
      have := mul_eq_zero.mp h1; rcases this with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hu
      · exact h
    refine ⟨this, ?_⟩
    rw [this, mul_zero, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_left hu
  · have : ξn = 0 := by
      have := mul_eq_zero.mp h3; rcases this with h | h
      · exact absurd ((mul_eq_zero.mp h).resolve_left two_ne_zero) hn
      · exact h
    refine ⟨?_, this⟩
    rw [this, mul_zero, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left hn

/-- `Ξ` is a relabelling invariant. -/
theorem relabel_scalar_invariant (ku kn ξu ξn : ℝ) (p : ℝ × ℝ × ℝ) :
    Xi ku kn (p + relabelScalar ku kn ξu ξn) = Xi ku kn p := by
  simp only [Xi, relabelScalar, Prod.fst_add, Prod.snd_add]; ring

/-- **`Ξ` is complete on the scalar block**: `Ξ = 0` exactly on the relabelling orbit of `0`. -/
theorem relabel_scalar_complete {ku kn : ℝ} (hk : ku ≠ 0 ∨ kn ≠ 0) (p : ℝ × ℝ × ℝ)
    (hp : Xi ku kn p = 0) : ∃ ξu ξn, p = relabelScalar ku kn ξu ξn := by
  obtain ⟨φ, b, ψ⟩ := p
  simp only [Xi] at hp
  rcases hk with hu | hn
  · refine ⟨φ / (2 * ku), (b - kn * (φ / (2 * ku))) / ku, ?_⟩
    simp only [relabelScalar, Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp; ring, ?_⟩
    field_simp
    have : ku ^ 2 * ψ = -(kn ^ 2 * φ) + 2 * ku * kn * b := by linarith
    nlinarith [this, sq_nonneg ku, mul_self_pos.mpr hu]
  · refine ⟨(b - ku * (ψ / (2 * kn))) / kn, ψ / (2 * kn), ?_⟩
    simp only [relabelScalar, Prod.mk.injEq]
    refine ⟨?_, by field_simp; ring, by field_simp⟩
    field_simp
    nlinarith [hp, sq_nonneg kn, mul_self_pos.mpr hn]

/-- `A^cmp_A` is a relabelling invariant. -/
theorem relabel_vector_invariant (ku kn ξA : ℝ) (p : ℝ × ℝ) :
    Acmp ku kn (p + relabelVector ku kn ξA) = Acmp ku kn p := by
  simp only [Acmp, relabelVector, Prod.fst_add, Prod.snd_add]; ring

/-- **`A^cmp_A` is complete on each vector block.** -/
theorem relabel_vector_complete {ku kn : ℝ} (hk : ku ≠ 0 ∨ kn ≠ 0) (p : ℝ × ℝ)
    (hp : Acmp ku kn p = 0) : ∃ ξA, p = relabelVector ku kn ξA := by
  obtain ⟨B, E⟩ := p
  simp only [Acmp] at hp
  rcases hk with hu | hn
  · refine ⟨B / ku, ?_⟩
    simp only [relabelVector, Prod.mk.injEq]
    refine ⟨by field_simp, ?_⟩
    field_simp; linarith
  · refine ⟨E / kn, ?_⟩
    simp only [relabelVector, Prod.mk.injEq]
    refine ⟨?_, by field_simp⟩
    field_simp; linarith

/-- The vector block is injective too: `k_u ξ_A = k_n ξ_A = 0` forces `ξ_A = 0`. -/
theorem relabel_vector_injective {ku kn : ℝ} (hk : ku ≠ 0 ∨ kn ≠ 0) {ξA : ℝ}
    (h : relabelVector ku kn ξA = 0) : ξA = 0 := by
  simp only [relabelVector, Prod.mk_eq_zero] at h
  rcases hk with hu | hn
  · exact (mul_eq_zero.mp h.1).resolve_left hu
  · exact (mul_eq_zero.mp h.2).resolve_left hn

/-- **General-dimensional provenance, the count.** `dim Sym²₀(W_⊥) = ½(d+1)(d−2)` for
`dim W_⊥ = d − 1`: `(d−1)d − 2 = (d+1)(d−2)`. -/
theorem tt_pole_dimension (d : ℤ) : (d - 1) * d - 2 = (d + 1) * (d - 2) := by ring

/-! ## The orbital quadrature factor -/

/-- The rotation of the quadrature basis. -/
noncomputable def quadRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The quadrature generator. -/
def Jquad : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- **Translations rotate the quadrature basis** by the addition formulae. -/
theorem translation_rotation (θ y : ℝ) :
    Real.cos (y + θ) = Real.cos θ * Real.cos y - Real.sin θ * Real.sin y ∧
      Real.sin (y + θ) = Real.sin θ * Real.cos y + Real.cos θ * Real.sin y := by
  constructor
  · rw [Real.cos_add]; ring
  · rw [Real.sin_add]; ring

theorem quadRot_deriv (θ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun θ => quadRot θ i j) ((quadRot θ * Jquad) i j) θ := by
  fin_cases i <;> fin_cases j <;>
    simp [quadRot, Jquad, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | exact Real.hasDerivAt_cos θ
    | exact (Real.hasDerivAt_sin θ).neg
    | exact Real.hasDerivAt_sin θ

theorem quadrature_sq : Jquad * Jquad = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jquad, Matrix.mul_apply, Fin.sum_univ_two]

/-- **No quadrature descent.** For `q₀ ≠ 0` there is no `J_W` with
`J_quad q₀ ⊗ w = q₀ ⊗ J_W w` for all `w` (a nonzero `W`). -/
theorem no_quadrature_descent {m : ℕ} (q₀ : Fin 2 → ℝ) (hq : q₀ ≠ 0) (JW : Matrix (Fin m) (Fin m) ℝ)
    (w : Fin m → ℝ) (hw : w ≠ 0) (h : vecMulVec (Jquad *ᵥ q₀) w = vecMulVec q₀ (JW *ᵥ w)) : False := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext hc)
  set lam := (JW *ᵥ w) j / w j
  have hprop : Jquad *ᵥ q₀ = lam • q₀ := by
    funext i
    have := congrFun (congrFun h i) j
    simp only [vecMulVec_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, lam]
    field_simp; linarith
  have h2 : Jquad *ᵥ (Jquad *ᵥ q₀) = (lam ^ 2) • q₀ := by
    rw [hprop, mulVec_smul, hprop, smul_smul, sq]
  rw [mulVec_mulVec, quadrature_sq, neg_mulVec, one_mulVec] at h2
  obtain ⟨i, hi⟩ : ∃ i, q₀ i ≠ 0 := by
    by_contra hc; push Not at hc; exact hq (funext hc)
  have := congrFun h2 i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
  have : (lam ^ 2 + 1) * q₀ i = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_right hi
  nlinarith [sq_nonneg lam]

/-! ## The return acts on the retained TT datum -/

/-- **The Cauchy evolution is not internal.** The evolution `(q, v) ↦ (cos θ q + sin θ v,
−sin θ q + cos θ v)` of all Cauchy data is of the form `g ⊕ g` for an automorphism `g` of a
nonzero `W` only when `sin θ = 0`. -/
theorem cauchy_rotation_not_internal {W : Type*} [AddCommGroup W] [Module ℝ W] (θ : ℝ)
    (g : W →ₗ[ℝ] W) (hg : ∀ q v, Real.cos θ • q + Real.sin θ • v = g q)
    {v : W} (hv : v ≠ 0) : Real.sin θ = 0 := by
  have := hg 0 v
  rw [smul_zero, zero_add, map_zero] at this
  exact (smul_eq_zero.mp this).resolve_right hv

/-- **Two histories with equal configuration and different velocity differ at the quarter
period**: `u(π/2ω) = v/ω`. -/
theorem velocity_not_function_of_configuration {ω : ℝ} (hω : 0 < ω) (q v : ℝ) :
    q * Real.cos (ω * (Real.pi / (2 * ω))) + v / ω * Real.sin (ω * (Real.pi / (2 * ω))) = v / ω := by
  have : ω * (Real.pi / (2 * ω)) = Real.pi / 2 := by field_simp
  rw [this, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

/-- **An invertible return carries no nonzero datum to `0`**: a history through `0` is not the
return of one datum. -/
theorem return_never_through_zero {W : Type*} [AddCommGroup W] [Module ℝ W] (R : W ≃ₗ[ℝ] W)
    {w : W} (hw : w ≠ 0) : R w ≠ 0 := by
  intro h; exact hw (by simpa using congrArg R.symm h)

/-- **On a returned history the velocity is a function of the configuration**:
`q(s) = e^{sA} q(0)` has `q̇(s) = A q(s)` at every `s` (a group with generator `A`). -/
theorem returned_velocity {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : ℝ → W →L[ℝ] W) (A : W →L[ℝ] W) (hgrp : ∀ s t, R (s + t) = R s ∘L R t)
    (hcomm : ∀ s, R s ∘L A = A ∘L R s) (hR0 : ∀ w, HasDerivAt (fun s => R s w) (A w) 0)
    (q₀ : W) (s : ℝ) : HasDerivAt (fun t => R t q₀) (A (R s q₀)) s := by
  have h := (R s).hasFDerivAt.comp_hasDerivAt 0 (hR0 q₀)
  have h' := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact h)
  have e : (fun t => R t q₀) = (fun t => (R s) (R (t - s) q₀)) := by
    funext t; rw [← ContinuousLinearMap.comp_apply, ← hgrp]; congr 2; ring
  have hc : R s (A q₀) = A (R s q₀) := by
    have := congrArg (fun L => L q₀) (hcomm s)
    simpa only [ContinuousLinearMap.comp_apply] using this
  rw [e, ← hc]
  exact h'

end QEG.PaperI
