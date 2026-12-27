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

end QEG.PaperIII
