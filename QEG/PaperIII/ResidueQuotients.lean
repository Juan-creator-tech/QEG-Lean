module

public import Mathlib

/-!
# Paper III, Supplement §2: torsional inertia and channel quotients of the residues

* `kinetic_restriction`, `inductive_degree` (Lemma S2.1): restricting the one carrier kinetic form
  `T = ½⟨u̇, M u̇⟩` (Paper I Thm 5.15, `newton_hooke_scalars`) to a block with unit mode vector
  gives `T_A = ½ M_A Q̇_A²`; writing `M_A = κ Z_A` with `κ` one reference kinetic coefficient,
  `Z_A` has degree zero and the inductive and inertial coefficients both have the degree of `κ`.
* `residue_quotients` (Cor. S2.2): under the admissible generators of the long Paper II
  (`admissible_generators_iff`) the quotients `N_g = C_g/c_A`, `N_Δ = C_Δ/(q/κ)`,
  `E_self R/(q²/κ)` and `N_C = E_self R/(κ C_Δ²)` are invariant.
* `rho_phi_energy` (Cor. S2.2, method independence): the energy integral `½∫ρΦ dV` of the
  homogeneous ball gives the same shape moment `3/5` as the shell assembly.
* `haar_expectation`, `haar_contraction`, `orbit_mean`, `orbit_invariants`, `mean_nonneg`
  (Lemma S3.2): the normalized Haar average over the phase circle is invariant, fixes the
  invariant elements, is the unique invariant continuous projection onto them, contracts the norm
  for an isometric action and preserves positivity; on the orbit space the average of the
  translates of a density with one-orbit integral `E_*` is the constant `E_*/(2π)`, and the
  invariant functions are the constants; `orbit_matrix_element` is the weak matrix element
  `⟨g, 𝔼₀(H_*)f⟩ = (E_*/2π)⟨g, f⟩` by Fubini.
-/

@[expose] public section

namespace QEG.PaperIII

open Real Matrix

/-- **Lemma S2.1 (restriction)**: the kinetic form `½⟨u̇, M u̇⟩` restricted to the line `u̇ = Q̇ e`
is `½ M_A Q̇²` with `M_A = ⟨e, M e⟩`; for the scalar form `M = m·1` of Paper I Thm 5.15 and a unit
mode vector, `M_A = m`. -/
theorem kinetic_restriction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ) (Qd : ℝ) :
    (1 / 2 : ℝ) * ((Qd • e) ⬝ᵥ (M *ᵥ (Qd • e))) = (1 / 2) * (e ⬝ᵥ (M *ᵥ e)) * Qd ^ 2 ∧
      ∀ m : ℝ, M = m • 1 → e ⬝ᵥ e = 1 → e ⬝ᵥ (M *ᵥ e) = m := by
  refine ⟨?_, fun m hM he => ?_⟩
  · rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  · rw [hM, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, he, smul_eq_mul, mul_one]

/-- **Lemma S2.1 (degrees)**: with `κ` and the block coefficients `M_A`, `M_B` of the one kinetic
form of degree one, `Z_A := M_A κ⁻¹` has degree zero, and the inductive coefficient
`𝓛 = κ Z_tor` and the inertial one `m = κ Z_comp` have the common degree of `κ`, which is one. -/
theorem inductive_degree {G : Type*} [CommGroup G] (d : G →* Multiplicative ℤ)
    (κ Mtor Mcomp : G) (hκ : d κ = Multiplicative.ofAdd 1) (ht : d Mtor = Multiplicative.ofAdd 1)
    (hc : d Mcomp = Multiplicative.ofAdd 1) :
    d (Mtor * κ⁻¹) = 1 ∧ d (Mcomp * κ⁻¹) = 1 ∧
      d (κ * (Mtor * κ⁻¹)) = d κ ∧ d (κ * (Mcomp * κ⁻¹)) = d κ ∧ d κ = Multiplicative.ofAdd 1 := by
  refine ⟨?_, ?_, ?_, ?_, hκ⟩
  · rw [map_mul, map_inv, ht, hκ, mul_inv_cancel]
  · rw [map_mul, map_inv, hc, hκ, mul_inv_cancel]
  · rw [map_mul, map_mul, map_inv, ht, hκ, mul_inv_cancel, mul_one]
  · rw [map_mul, map_mul, map_inv, hc, hκ, mul_inv_cancel, mul_one]

/-- **Corollary S2.2 (channel quotients)**: under an admissible reparametrization
(`A' = aA`, `J' = σa⁻¹J`, `c_A' = σa⁻²c_A`, `x' = ℓx`, `Φ' = fΦ`, `q' = σf⁻¹q`,
`κ' = σf⁻²ℓ⁻¹κ`; long Paper II Def. 5.4, `admissible_generators_iff`), every coefficient of a
quadratic form in `A` in the action scales as `c_A`, the static energy `½∫κ|∇Φ|²` acquires
`(σf⁻²ℓ⁻¹)f²ℓ⁻²ℓ³ = σ`, and the four quotients are unchanged. -/
theorem residue_quotients {a f ℓ σ : ℝ} (ha : a ≠ 0) (hf : f ≠ 0) (hl : ℓ ≠ 0) (hσ : σ ≠ 0)
    (A cA cA' Cg Cg' Φ₀ r q q' κ κ' R e : ℝ) (hA : A ≠ 0) (hcA0 : cA ≠ 0) (hq0 : q ≠ 0)
    (hκ0 : κ ≠ 0) (hR0 : R ≠ 0) (hΦ0 : Φ₀ ≠ 0) (hr0 : r ≠ 0)
    (hcA : cA' * (a * A) ^ 2 = σ * (cA * A ^ 2)) (hCg : Cg' * (a * A) ^ 2 = σ * (Cg * A ^ 2))
    (hq : q' = σ * f⁻¹ * q) (hκ : κ' = σ * f⁻¹ ^ 2 * ℓ⁻¹ * κ) :
    let CΔ := Φ₀ * r
    let CΔ' := (f * Φ₀) * (ℓ * r)
    let E := κ * e
    let E' := κ' * (f / ℓ) ^ 2 * ℓ ^ 3 * e
    Cg' / cA' = Cg / cA ∧ CΔ' / (q' / κ') = CΔ / (q / κ) ∧ E' = σ * E ∧
      E' * (ℓ * R) / (q' ^ 2 / κ') = E * R / (q ^ 2 / κ) ∧
      E' * (ℓ * R) / (κ' * CΔ' ^ 2) = E * R / (κ * CΔ ^ 2) := by
  intro CΔ CΔ' E E'
  have hcA' : cA' = σ * a⁻¹ ^ 2 * cA := by
    have h : (a * A) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hA)
    field_simp; field_simp at hcA; linarith
  have hCg' : Cg' = σ * a⁻¹ ^ 2 * Cg := by
    have h : (a * A) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hA)
    field_simp; field_simp at hCg; linarith
  have hE : E' = σ * E := by simp only [E', E, hκ]; field_simp
  refine ⟨?_, ?_, hE, ?_, ?_⟩
  · rw [hcA', hCg']; field_simp
  · simp only [CΔ', CΔ, hq, hκ]; field_simp
  · rw [hE]; simp only [E, hq, hκ]; field_simp
  · rw [hE]; simp only [E, CΔ', CΔ, hκ]; field_simp

/-- **Corollary S2.2 (method independence)**: for `ρ = 3q/(4πR³)` on the ball and the interior
profile `Φ = q(3R² − r²)/(8πκR³)` (`ball_profile`), `½∫ρΦ dV = (3/5) q²/(4πκR)`, the shape moment of
the shell assembly (`shell_assembly`). -/
theorem rho_phi_energy (q R κ : ℝ) (hR : 0 < R) (hκ : 0 < κ) :
    (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..R,
        (3 * q / (4 * π * R ^ 3)) * (q * (3 * R ^ 2 - r ^ 2) / (8 * π * κ * R ^ 3)) * (4 * π * r ^ 2)
      = 3 / 5 * (q ^ 2 / (4 * π * κ * R)) := by
  have hπ : 0 < π := pi_pos
  have hpt : ∀ r : ℝ, (3 * q / (4 * π * R ^ 3)) * (q * (3 * R ^ 2 - r ^ 2) / (8 * π * κ * R ^ 3))
      * (4 * π * r ^ 2) = 3 * q ^ 2 / (8 * π * κ * R ^ 6) * (3 * R ^ 2 * r ^ 2 - r ^ 4) := by
    intro r; field_simp
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul]
  · simp only [integral_pow]; field_simp; ring
  · exact (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  · exact (continuous_pow 4).intervalIntegrable _ _

/-- **Lemma S2.1 (positivity)**: `Z_A = M_A/κ > 0` for the positive block coefficient of Paper I
Thm 5.15 and a positive reference coefficient. -/
theorem block_ratio_pos (MA κ : ℝ) (hM : 0 < MA) (hκ : 0 < κ) : 0 < MA / κ := div_pos hM hκ

/-- **Corollary S2.2 (coefficient law)**: if the action term `C A²` obeys `S'(aA) = σS(A)` for every
field value `A`, then `C' = σa⁻²C`; applied to `c_A` and to `C_g`. -/
theorem quadratic_coeff_law (a σ C C' : ℝ) (ha : a ≠ 0)
    (h : ∀ A : ℝ, C' * (a * A) ^ 2 = σ * (C * A ^ 2)) : C' = σ * a⁻¹ ^ 2 * C := by
  have h1 := h 1
  field_simp at h1 ⊢; linarith

section Haar
open MeasureTheory
variable {T : ℝ} [hT : Fact (0 < T)] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X]

/-- The normalized Haar average `𝔼₀(A) = T⁻¹∫ τ_θ(A) dθ` over the phase circle `ℝ/Tℤ`. -/
noncomputable def haarAvg (τ : AddCircle T → X →L[ℝ] X) (A : X) : X := T⁻¹ • ∫ θ, τ θ A

/-- **Lemma S3.2 (conditional expectation)**: for a strongly continuous action `τ` of the phase
circle, `𝔼₀` is invariant, fixes the invariant elements (so it is idempotent and unital), and any
continuous linear map `Φ` that is invariant under the action and fixes the invariant elements
equals `𝔼₀`. -/
theorem haar_expectation (τ : AddCircle T → X →L[ℝ] X) (hadd : ∀ a b, τ (a + b) = (τ a).comp (τ b))
    (hcont : ∀ A, Continuous fun θ => τ θ A) :
    (∀ φ A, τ φ (haarAvg τ A) = haarAvg τ A) ∧
    (∀ B, (∀ θ, τ θ B = B) → haarAvg τ B = B) ∧
    (∀ Φ : X →L[ℝ] X, (∀ θ A, Φ (τ θ A) = Φ A) → (∀ B, (∀ θ, τ θ B = B) → Φ B = B) →
      ∀ A, Φ A = haarAvg τ A) := by
  have hint : ∀ A, Integrable (fun θ => τ θ A) (volume : Measure (AddCircle T)) := fun A =>
    (hcont A).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvol : (volume : Measure (AddCircle T)).real Set.univ = T := by
    simp [Measure.real, AddCircle.measure_univ, hT.out.le]
  have hinv : ∀ φ A, τ φ (haarAvg τ A) = haarAvg τ A := by
    intro φ A
    unfold haarAvg
    rw [map_smul, ← (τ φ).integral_comp_comm (hint A)]
    congr 1
    simp_rw [← ContinuousLinearMap.comp_apply, ← hadd]
    exact integral_add_left_eq_self (fun θ => τ θ A) φ
  refine ⟨hinv, fun B hB => ?_, fun Φ hΦ hfix A => ?_⟩
  · unfold haarAvg
    simp_rw [hB]
    rw [integral_const, smul_smul, hvol, inv_mul_cancel₀ hT.out.ne', one_smul]
  · have h1 : Φ (haarAvg τ A) = Φ A := by
      unfold haarAvg
      rw [map_smul, ← Φ.integral_comp_comm (hint A)]
      simp_rw [hΦ]
      rw [integral_const, smul_smul, hvol, inv_mul_cancel₀ hT.out.ne', one_smul]
    rw [← h1, hfix _ (fun θ => hinv θ A)]

/-- **Lemma S3.2 (norm one)**: for an isometric (unitary-conjugation) action, `‖𝔼₀(A)‖ ≤ ‖A‖`. -/
theorem haar_contraction (τ : AddCircle T → X →L[ℝ] X) (hiso : ∀ θ A, ‖τ θ A‖ ≤ ‖A‖) (A : X) :
    ‖haarAvg τ A‖ ≤ ‖A‖ := by
  have hvol : (volume : Measure (AddCircle T)).real Set.univ = T := by
    simp [Measure.real, AddCircle.measure_univ, hT.out.le]
  unfold haarAvg
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.out.le]
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (AddCircle T)))
    (f := fun θ => τ θ A) (C := ‖A‖) (Filter.Eventually.of_forall (fun θ => hiso θ A))
  rw [hvol] at this
  calc T⁻¹ * ‖∫ θ, τ θ A‖ ≤ T⁻¹ * (‖A‖ * T) :=
        mul_le_mul_of_nonneg_left this (inv_nonneg.2 hT.out.le)
    _ = ‖A‖ := by field_simp [hT.out.ne']

/-- **Lemma S3.2 (orbit space)**: conjugating the multiplication operator by the density `e` with
translations multiplies by `e(ϑ − θ)`; its normalized Haar average at every `ϑ` is
`T⁻¹∫e = E_*/T`, a constant (with `T = 2π`: `𝔼₀(H_*) = (E_*/2π)·I`). -/
theorem orbit_mean (e : AddCircle T → ℝ) (Es : ℝ) (he : ∫ x, e x = Es) (v : AddCircle T) :
    T⁻¹ * ∫ θ, e (v - θ) = Es / T := by
  rw [integral_sub_left_eq_self (fun x => e x) (μ := volume) v, he]; ring

omit hT in
/-- **Lemma S3.2 (rank one)**: a function on the orbit space invariant under all translations is
constant, so the invariant sector is the line of the constants. -/
theorem orbit_invariants {Y : Type*} (f : AddCircle T → Y) (h : ∀ θ v, f (v - θ) = f v) :
    ∀ v, f v = f 0 := by
  intro v; have := h v v; rw [sub_self] at this; exact this.symm

/-- **Lemma S3.2 (positivity)**: the Haar mean of a nonnegative density is nonnegative. -/
theorem mean_nonneg (e : AddCircle T → ℝ) (h : ∀ x, 0 ≤ e x) : 0 ≤ T⁻¹ * ∫ θ, e θ :=
  mul_nonneg (inv_nonneg.2 hT.out.le) (integral_nonneg h)

/-- **Lemma S3.2 (weak matrix element)**: for a bounded measurable density `e` with one-orbit
integral `E_*` and `h = ḡf` integrable (`f, g ∈ L²`), the weak Haar integral of the matrix elements
of the translated multiplication operators is, by Fubini, `T⁻¹∫_θ∫_ϑ h(ϑ)e(ϑ − θ) = (E_*/T)∫h`,
i.e. `⟨g, 𝔼₀(H_*)f⟩ = (E_*/T)⟨g, f⟩`. -/
theorem orbit_matrix_element (e : AddCircle T → ℝ) (he : Measurable e) (C : ℝ) (hC : ∀ x, |e x| ≤ C)
    (Es : ℝ) (hE : ∫ x, e x = Es) (h : AddCircle T → ℂ) (hh : Integrable h) :
    T⁻¹ * ∫ θ, ∫ v, h v * (e (v - θ) : ℂ) = (Es / T : ℂ) * ∫ v, h v := by
  have hm : AEStronglyMeasurable (fun p : AddCircle T × AddCircle T => h p.2 * (e (p.2 - p.1) : ℂ))
      (volume.prod volume) := by
    refine (hh.aestronglyMeasurable.comp_snd).mul ?_
    exact (Complex.measurable_ofReal.comp (he.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
  have hint : Integrable (fun p : AddCircle T × AddCircle T => h p.2 * (e (p.2 - p.1) : ℂ))
      (volume.prod volume) := by
    have hb : Integrable (fun p : AddCircle T × AddCircle T => C * ‖h p.2‖) (volume.prod volume) :=
      (integrable_const C).mul_prod hh.norm
    refine hb.mono' hm (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  rw [integral_integral_swap hint]
  have hin : ∀ v, ∫ θ, h v * (e (v - θ) : ℂ) = h v * (Es : ℂ) := by
    intro v
    rw [integral_const_mul, integral_complex_ofReal,
      integral_sub_left_eq_self (fun x => e x) (μ := volume) v, hE]
  simp_rw [hin]
  rw [integral_mul_const]
  push_cast; field_simp

end Haar

end QEG.PaperIII
