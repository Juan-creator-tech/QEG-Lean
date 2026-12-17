module

public import QEG.PaperIII.ClosureAssembly

/-!
# Paper III, §8 and §10: dual charts, single elimination, the Fierz–Pauli exchange and the
metric contacts

* `torsional_dual_charts`, `transverse_potential` (Prop. 8.9): `½μ⁻¹|B|² = ½μ|H|²` for
  `B = μH`, the Legendre dual of `½μx²` is `y²/(2μ)`, one block carries one modulus, and a
  transverse `H` (`k·H = 0`) has the potential `A_T = (H × k)/|k|²` with `k × A_T = H`, transverse
  energy `|k × A|² = |k|²|A|²`, so the compliance of `A_T` is `1/(μk²)`.
* `single_elimination` (Thm. 8.19): pulling back the reduced Hessian by `J` equals eliminating the
  complement from the pulled-back Hessian: `JᵀK_{aa}J - (JᵀK_{aq})K_{qq}⁻¹(K_{qa}J) =
  Jᵀ(K_{aa} - K_{aq}K_{qq}⁻¹K_{qa})J`, with every raw cross term retained in the one Schur term.
* `gauge_terms_vanish`, `dust_numerator`, `dust_cross_term`, `newton_potential` (Thm. 10.4): for a
  conserved symmetric `T` the gauge terms `p_μξ_ν + p_νξ_μ` have zero overlap; the static dust
  numerator `T_{μν}T^{μν} - ½T²` is `½ρ²`; two bodies have cross numerator `ρ₁ρ₂`, and with the
  Green function `1/(4πr)` the exchange gives `V = -𝒢⋆M₁M₂/r`.
* `integral_fderiv_eq_zero`, `von_laue` (Lemma 10.5): a stationary compactly supported stress
  has `∫ T^{ij} = 0`, so only the `T^{00}` monopole enters the exchange.
* `canonical_chart` (Cor. 10.8): `κ_g² (ζ/2) = 1` for `κ_g² = 2/ζ`.
* `four_readings` (Thm. 10.15(ii)): the storage coordinate in its four typed readings.
* `quarter_turn_variation`, `record_gram` (Lemma 10.34): `δI_γ = (tr S)ε - 2Sε`, its Gram is
  `4‖S‖²` on the TT block and it vanishes on the transverse trace; `Q² = ½‖Q‖² P`.
* `comparison_contact` (Cor. 10.35).
* `squeeze_rigidity` (Prop. 10.38): the squeeze is symplectic, and preserves the Hessian only at
  `λ = 1`.
* `primitive_metric_coefficient` (Lemma 10.39): `ζ⁽⁰⁾ = (c⁽⁰⁾)⁴`.
* `cell_length_ratio` (Prop. 10.40): `L = λc²ℓ_ap` has endpoint stiffness `κ_tor/λ` and cell ratio
  `λ²c⁴`, both matching only at `λ = 1`.
-/

@[expose] public section

open Matrix Finset

namespace QEG.PaperIII

/-! ## Prop. 8.9: one quadratic form in two dual charts -/

theorem torsional_dual_charts (μ : ℝ) (hμ : 0 < μ) (H : Fin 3 → ℝ) :
    1 / 2 * μ⁻¹ * ((μ • H) ⬝ᵥ (μ • H)) = 1 / 2 * μ * (H ⬝ᵥ H) ∧
      (∀ x y : ℝ, x * y - μ / 2 * x ^ 2 ≤ y ^ 2 / (2 * μ)) ∧
      (∀ y : ℝ, y / μ * y - μ / 2 * (y / μ) ^ 2 = y ^ 2 / (2 * μ)) ∧
      (∀ κ : ℝ, (∀ H : Fin 3 → ℝ, 1 / 2 * κ * (H ⬝ᵥ H) = 1 / 2 * μ * (H ⬝ᵥ H)) → κ = μ) := by
  have hμ' : μ ≠ 0 := hμ.ne'
  refine ⟨?_, fun x y => ?_, fun y => ?_, fun κ h => ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]; field_simp
  · have : 0 ≤ μ * (x - y / μ) ^ 2 := by positivity
    have e : y ^ 2 / (2 * μ) - (x * y - μ / 2 * x ^ 2) = μ * (x - y / μ) ^ 2 / 2 := by
      field_simp; ring
    linarith
  · field_simp; ring
  · have := h ![1, 0, 0]
    simp [dotProduct, Fin.sum_univ_three] at this
    linarith

/-- Prop. 8.9, Fourier chart: a transverse `H` (`k·H = 0`, `k ≠ 0`) is the curl symbol of the
transverse potential `A_T = (H × k)/|k|²`; on transverse fields `|k × A|² = |k|²|A|²`, so the
energy `½μ|k × A_T|²` has stiffness `μk²` and compliance `1/(μk²)`. -/
theorem transverse_potential (k H : Fin 3 → ℝ) (hk : k ⬝ᵥ k ≠ 0) (hH : k ⬝ᵥ H = 0) :
    k ⨯₃ ((k ⬝ᵥ k)⁻¹ • (H ⨯₃ k)) = H ∧ k ⬝ᵥ ((k ⬝ᵥ k)⁻¹ • (H ⨯₃ k)) = 0 ∧
      ∀ A : Fin 3 → ℝ, k ⬝ᵥ A = 0 → (k ⨯₃ A) ⬝ᵥ (k ⨯₃ A) = (k ⬝ᵥ k) * (A ⬝ᵥ A) := by
  refine ⟨?_, ?_, fun A hA => ?_⟩
  · rw [LinearMap.map_smul, cross_cross_eq_smul_sub_smul', dotProduct_comm H k, hH, zero_smul,
      sub_zero, smul_smul, inv_mul_cancel₀ hk, one_smul]
  · rw [dotProduct_smul, dot_cross_self, smul_zero]
  · rw [cross_dot_cross, hA, dotProduct_comm A k, hA]; ring

/-! ## Thm. 8.19: the returned invariant is eliminated once -/

theorem single_elimination {a q x : Type*} [Fintype a] [Fintype q] [DecidableEq q]
    (Kaa : Matrix a a ℝ) (Kaq : Matrix a q ℝ) (Kqa : Matrix q a ℝ) (Kqq : Matrix q q ℝ)
    (J : Matrix a x ℝ) :
    Jᵀ * Kaa * J - (Jᵀ * Kaq) * Kqq⁻¹ * (Kqa * J) = Jᵀ * (Kaa - Kaq * Kqq⁻¹ * Kqa) * J := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-! ## Thm. 10.4: the conserved-source Fierz–Pauli exchange -/

/-- Minkowski metric with `p² = |p|² - (p⁰)²`. -/
def minkowski : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]

/-- The Fierz–Pauli numerator `T_{μν}T^{μν} - ½ T²` of a source with upper indices. -/
noncomputable def fpNumerator (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (∑ μ, ∑ ν, (minkowski * T * minkowski) μ ν * T μ ν) -
    1 / 2 * (∑ μ, ∑ ν, minkowski μ ν * T μ ν) ^ 2

/-- Gauge-dependent terms `p_μξ_ν + p_νξ_μ` vanish against a conserved symmetric source,
`p_μ T^{μν} = 0`. -/
theorem gauge_terms_vanish {n : Type*} [Fintype n] (T : Matrix n n ℝ) (hT : Tᵀ = T)
    (p ξ : n → ℝ) (hc : ∀ ν, ∑ μ, p μ * T μ ν = 0) :
    ∑ μ, ∑ ν, T μ ν * (p μ * ξ ν + p ν * ξ μ) = 0 := by
  have h1 : ∑ μ, ∑ ν, T μ ν * (p μ * ξ ν) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ν _ => ?_
    have := hc ν
    calc ∑ μ, T μ ν * (p μ * ξ ν) = (∑ μ, p μ * T μ ν) * ξ ν := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun μ _ => by ring
      _ = 0 := by rw [this, zero_mul]
  have h2 : ∑ μ, ∑ ν, T μ ν * (p ν * ξ μ) = 0 := by
    refine Finset.sum_eq_zero fun μ _ => ?_
    have := hc μ
    calc ∑ ν, T μ ν * (p ν * ξ μ) = (∑ ν, p ν * T ν μ) * ξ μ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ν _ => ?_
          have : T μ ν = T ν μ := by rw [← transpose_apply T ν μ, hT]
          rw [this]; ring
      _ = 0 := by rw [this, zero_mul]
  simp only [mul_add, Finset.sum_add_distrib, h1, h2, add_zero]

/-- Static dust `T^{μν} = ρ δ^μ_0 δ^ν_0`. -/
def dust (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = 0 ∧ ν = 0 then ρ else 0

theorem dust_numerator (ρ : ℝ) : fpNumerator (dust ρ) = 1 / 2 * ρ ^ 2 := by
  simp only [fpNumerator, minkowski, dust, Fin.sum_univ_four, diagonal_mul, mul_diagonal,
    of_apply, diagonal_apply]
  norm_num
  ring

/-- Two static bodies: the cross part of the numerator is `ρ₁ρ₂`, the cross terms of
`(T₁ + T₂)²` entering twice. -/
theorem dust_cross_term (ρ₁ ρ₂ : ℝ) :
    fpNumerator (dust ρ₁ + dust ρ₂) - fpNumerator (dust ρ₁) - fpNumerator (dust ρ₂) = ρ₁ * ρ₂ := by
  simp only [fpNumerator, minkowski, dust, Fin.sum_univ_four, diagonal_mul, mul_diagonal,
    Matrix.add_apply, of_apply, diagonal_apply, Matrix.mul_add]
  norm_num
  ring

/-- Thm. 10.4, static limit: the exchange `-(4π𝒢⋆/c⁴)·(cross numerator)·G₀(r)` with
`ρᵢ = Mᵢc²` and the Green function `G₀(r) = 1/(4πr)` of `-Δ` (`Green.fundamental_solution`) is
`V₁₂ = -𝒢⋆M₁M₂/r`. -/
theorem newton_potential (G c M₁ M₂ r : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    -(4 * Real.pi * G / c ^ 4) * ((M₁ * c ^ 2) * (M₂ * c ^ 2)) * (1 / (4 * Real.pi * r)) =
      -(G * M₁ * M₂ / r) := by
  have := Real.pi_pos.ne'
  field_simp

/-! ## Cor. 10.8: the canonical tensor chart -/

theorem canonical_chart (ζ : ℝ) (hζ : ζ ≠ 0) (q : ℝ) :
    2 / ζ * (ζ / 2) = 1 ∧ ζ * (1 / 4 * q) = 1 / 2 * (ζ / 2 * q) ∧ 2 / ζ * (ζ / 2 * q) = q := by
  refine ⟨by field_simp, by ring, by field_simp⟩

/-! ## Thm. 10.15(ii): four readings of one storage coordinate -/

theorem four_readings (KZ α αp Fμ FZ FL : ℝ) (hKZ : 0 < KZ) (hα : 0 < α)
    (hFμ : 0 < Fμ) (hFZ : 0 < FZ) (hFL : FL ≠ 0) (hsq : KZ ^ 2 = 12 * Real.pi / 5)
    (hprim : 16 * Real.pi * KZ * αp = 1) :
    let μ := Real.pi * α ^ 3 * Fμ
    let Z := KZ / α * FZ
    let c := Z / μ
    let ε := μ / Z ^ 2
    let Ke := Z ^ 2 / (4 * Real.pi * μ)
    let Y := Z⁻¹
    let Y0 := αp / KZ
    let Glong := Real.pi * α ^ 5 * Fμ * FL
    let G := 12 * Real.pi / 5 * ε
    G = 3 / 5 * Ke⁻¹ ∧ G = Real.pi * α ^ 5 * Fμ / FZ ^ 2 ∧
      G = 1 / 4 * (1 / (4 * Real.pi)) / c * (Y / Y0) ∧ G = μ * α ^ 2 / FZ ^ 2 ∧
      G = Glong / (FZ ^ 2 * FL) := by
  intro μ Z c ε Ke Y Y0 Glong G
  have hpi := Real.pi_pos
  have hαp' : αp = 1 / (16 * Real.pi * KZ) := by field_simp; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [G, ε, Ke, μ, Z]; field_simp; norm_num
  · simp only [G, ε, μ, Z]; field_simp; linear_combination -5 * hsq
  · simp only [G, ε, c, Y, Y0, μ, Z]; rw [hαp']; field_simp; linear_combination -80 * hsq
  · simp only [G, ε, μ, Z]; field_simp; linear_combination -5 * hsq
  · simp only [G, ε, μ, Z, Glong]; field_simp; linear_combination -5 * hsq

/-! ## Lemma 10.34: the record of the returned datum -/

/-- The oriented quarter turn `I_γ = √(det g) g⁻¹ ε` on the transverse plane, for
`g = I + 2tS`, `S = [[a, b], [b, d]]`, has entries `adj(g)ε/√(det g)`; its first variation is
`δI_γ = (tr S)ε - 2Sε`. -/
theorem quarter_turn_variation (a b d : ℝ) :
    HasDerivAt (fun t => 2 * t * b /
        Real.sqrt ((1 + 2 * t * a) * (1 + 2 * t * d) - (2 * t * b) ^ 2))
      (2 * b) 0 ∧
    HasDerivAt (fun t => (1 + 2 * t * d) /
        Real.sqrt ((1 + 2 * t * a) * (1 + 2 * t * d) - (2 * t * b) ^ 2)) (d - a) 0 ∧
    HasDerivAt (fun t => -(1 + 2 * t * a) /
        Real.sqrt ((1 + 2 * t * a) * (1 + 2 * t * d) - (2 * t * b) ^ 2)) (d - a) 0 ∧
    ((a + d) • !![(0 : ℝ), 1; -1, 0] - 2 • (!![a, b; b, d] * !![(0 : ℝ), 1; -1, 0]) =
      !![2 * b, d - a; d - a, -(2 * b)]) := by
  have hD : HasDerivAt (fun t : ℝ => (1 + 2 * t * a) * (1 + 2 * t * d) - (2 * t * b) ^ 2)
      (2 * (a + d)) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).const_add 1).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * d)).const_add 1)).sub
      (((hasDerivAt_id (0 : ℝ)).const_mul (2 * b)).pow 2)
    convert h using 1
    · funext t; simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, id]; ring
    · simp only [id]; ring
  have hS : HasDerivAt (fun t : ℝ =>
      Real.sqrt ((1 + 2 * t * a) * (1 + 2 * t * d) - (2 * t * b) ^ 2)) (a + d) 0 := by
    have := hD.sqrt (by norm_num)
    convert this using 1
    norm_num
  have hS0 : Real.sqrt ((1 + 2 * 0 * a) * (1 + 2 * 0 * d) - (2 * 0 * b) ^ 2) = 1 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const b).div hS (by rw [hS0]; norm_num)
    convert h using 1
    · funext t; simp only [Pi.div_apply, id]
    · rw [hS0]; simp only [id]; ring
  · have h := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * d)).const_add 1).div hS
      (by rw [hS0]; norm_num)
    convert h using 1
    · funext t; simp only [Pi.div_apply, id]; ring
    · rw [hS0]; simp only [id]; ring
  · have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * a)).const_add 1).neg).div hS
      (by rw [hS0]; norm_num)
    convert h using 1
    · funext t; simp only [Pi.div_apply, Pi.neg_apply, id]; ring
    · rw [hS0]; simp only [Pi.neg_apply, id]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Lemma 10.34: on the TT block (`d = -a`) the record `δI_γ` has Gram `4‖S‖²_HS`, equal to that
of `L_P S = 2S`; it vanishes on the transverse trace (`b = 0`, `d = a`); the datum adds
`α²‖L_P S‖² = 4α²‖S‖²`; and a traceless symmetric `Q` satisfies `Q² = ½‖Q‖² P`. -/
theorem record_gram (a b α x y : ℝ) :
    (2 * b) ^ 2 + (-a - a) ^ 2 + (-a - a) ^ 2 + (-(2 * b)) ^ 2 =
        4 * (a ^ 2 + b ^ 2 + b ^ 2 + (-a) ^ 2) ∧
      (2 * a) ^ 2 + (2 * b) ^ 2 + (2 * b) ^ 2 + (2 * -a) ^ 2 =
        4 * (a ^ 2 + b ^ 2 + b ^ 2 + (-a) ^ 2) ∧
      (2 * (0 : ℝ) = 0 ∧ a - a = 0) ∧
      α ^ 2 * (4 * (a ^ 2 + b ^ 2 + b ^ 2 + (-a) ^ 2)) =
        4 * α ^ 2 * (a ^ 2 + b ^ 2 + b ^ 2 + (-a) ^ 2) ∧
      !![x, y; y, -x] * !![x, y; y, -x] =
        (1 / 2 * (x ^ 2 + y ^ 2 + y ^ 2 + (-x) ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨by ring, by ring, ⟨by ring, by ring⟩, by ring, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-! ## Cor. 10.35: comparison contacts are Hessian contacts -/

theorem comparison_contact {n : Type*} [Fintype n] (h₁ h₂ g₁ g₂ : Matrix n n ℝ) (e : n → ℝ)
    (h1 : h₁ = g₁) (h2 : h₂ = g₂) :
    h₂ - h₁ = g₂ - g₁ ∧
      e ⬝ᵥ (h₂ - h₁) *ᵥ e / (e ⬝ᵥ h₁ *ᵥ e) = e ⬝ᵥ (g₂ - g₁) *ᵥ e / (e ⬝ᵥ g₁ *ᵥ e) := by
  subst h1 h2; exact ⟨rfl, rfl⟩

/-! ## Prop. 10.38: rigidity of the TT comparison under squeezes -/

theorem squeeze_rigidity {n : ℕ} (ω l : ℝ) (hω : 0 < ω) (hl : 0 < l) :
    (∀ Q₁ P₁ Q₂ P₂ : Fin n → ℝ,
      (l ^ (-(1 : ℝ) / 2) • P₁) ⬝ᵥ (l ^ ((1 : ℝ) / 2) • Q₂) -
          (l ^ ((1 : ℝ) / 2) • Q₁) ⬝ᵥ (l ^ (-(1 : ℝ) / 2) • P₂) = P₁ ⬝ᵥ Q₂ - Q₁ ⬝ᵥ P₂) ∧
      ((∀ Q P : Fin (n + 1) → ℝ,
        ω / 2 * ((l ^ ((1 : ℝ) / 2) • Q) ⬝ᵥ (l ^ ((1 : ℝ) / 2) • Q) +
          (l ^ (-(1 : ℝ) / 2) • P) ⬝ᵥ (l ^ (-(1 : ℝ) / 2) • P)) =
        ω / 2 * (Q ⬝ᵥ Q + P ⬝ᵥ P)) → l = 1) := by
  have hm : l ^ (-(1 : ℝ) / 2) * l ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hl]; norm_num
  have hsq : l ^ ((1 : ℝ) / 2) * l ^ ((1 : ℝ) / 2) = l := by
    rw [← Real.rpow_add hl]; norm_num
  refine ⟨fun Q₁ P₁ Q₂ P₂ => ?_, fun h => ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, mul_comm (l ^ ((1 : ℝ) / 2)), hm, ← mul_assoc, hm]; ring
  · have := h (Pi.single 0 1) 0
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_zero, dotProduct_zero,
      add_zero, ← mul_assoc, hsq] at this
    have h1 : (Pi.single 0 1 : Fin (n + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    rw [h1] at this
    have hω2 : ω / 2 ≠ 0 := by positivity
    rw [mul_one, mul_one] at this
    exact mul_left_cancel₀ hω2 (this.trans (mul_one _).symm)

/-! ## Lemma 10.39 and Prop. 10.40: the primitive metric coefficient and the cell length -/

theorem primitive_metric_coefficient (c : ℝ) (hc : 0 < c) :
    c ^ 3 / (16 * Real.pi * (1 / (16 * Real.pi * c))) = c ^ 4 ∧ c ^ 4 / 2 = (c ^ 4) / 2 := by
  have := Real.pi_pos
  refine ⟨by field_simp, rfl⟩

/-- Prop. 10.40: a homogeneous transverse segment of length `L = λc²ℓ_ap` has endpoint
stiffness `c²/L = κ_tor/λ` with `κ_tor = 1/ℓ_ap`, and cell ratio `L²/ħ = λ²c⁴` with `ħ = ℓ_ap²`;
the stiffness is a static response of the block (`= κ_tor`) and the ratio matches
`ζ⁽⁰⁾ = c⁴` exactly at `λ = 1`. -/
theorem cell_length_ratio (c ℓ l : ℝ) (hc : 0 < c) (hℓ : 0 < ℓ) (hl : 0 < l) :
    c ^ 2 / (l * c ^ 2 * ℓ) = (1 / ℓ) / l ∧ (c ^ 2 / (l * c ^ 2 * ℓ) = 1 / ℓ ↔ l = 1) ∧
      ((l * c ^ 2 * ℓ) ^ 2 / ℓ ^ 2 = c ^ 4 ↔ l = 1) := by
  have e1 : c ^ 2 / (l * c ^ 2 * ℓ) = (1 / ℓ) / l := by field_simp
  have e2 : (l * c ^ 2 * ℓ) ^ 2 / ℓ ^ 2 = l ^ 2 * c ^ 4 := by field_simp
  refine ⟨e1, ?_, ?_⟩
  · rw [e1]; constructor
    · intro h; field_simp at h; linarith
    · intro h; rw [h, div_one]
  · rw [e2]; constructor
    · intro h
      have hc4 : 0 < c ^ 4 := by positivity
      have : l ^ 2 = 1 := by
        have := mul_right_cancel₀ hc4.ne' (h.trans (one_mul _).symm); exact this
      nlinarith
    · intro h; rw [h]; ring

/-! ## Lemma 10.5: static interaction of isolated bodies -/

section VonLaue

open MeasureTheory QEG.Green

/-- The integral of a directional derivative of a compactly supported `C¹` function vanishes. -/
theorem integral_fderiv_eq_zero {g : E3 → ℝ} (hg : ContDiff ℝ 1 g) (hcs : HasCompactSupport g)
    (v : E3) : ∫ x, fderiv ℝ g x v = 0 := by
  have hcf : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (hcs.fderiv (𝕜 := ℝ)).mono fun x hx => by
      intro h0; apply hx; simp [h0]
  have hcont : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : E3 => (1 : ℝ)) (g := g) (v := v) (by simp)
    (by simpa using hcont.integrable_of_hasCompactSupport hcf)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hcs)
    (fun x _ => differentiableAt_const _) (fun x _ => (hg.differentiable one_ne_zero) x)
  simpa using h

/-- Lemma 10.5 (von Laue): for a stationary stress `∂_ℓ T^{ℓj} = 0` of a body with compact
support, `∫ T^{ij} d³x = 0`, since `T^{ij} = ∂_ℓ(x^i T^{ℓj})` is a total derivative. With the rest
frame `∫ T^{0i} = 0` and `∫ T^{00} = Mc²`, only the `T^{00}T^{00}` contraction survives, with the
dust numerator `½(T^{00})²` of `dust_numerator`. -/
theorem von_laue (T : Fin 3 → Fin 3 → E3 → ℝ) (hT : ∀ ℓ j, ContDiff ℝ 1 (T ℓ j))
    (hcs : ∀ ℓ j, HasCompactSupport (T ℓ j))
    (hstat : ∀ j x, ∑ ℓ, fderiv ℝ (T ℓ j) x (EuclideanSpace.single ℓ 1) = 0) (i j : Fin 3) :
    ∫ x, T i j x = 0 := by
  set g : Fin 3 → E3 → ℝ := fun ℓ x => EuclideanSpace.proj i x * T ℓ j x with hg
  have hgC : ∀ ℓ, ContDiff ℝ 1 (g ℓ) := fun ℓ =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff.mul (hT ℓ j)
  have hgcs : ∀ ℓ, HasCompactSupport (g ℓ) := fun ℓ =>
    (hcs ℓ j).mul_left
  have hder : ∀ x, ∑ ℓ, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) = T i j x := by
    intro x
    have : ∀ ℓ, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) =
        (if i = ℓ then T ℓ j x else 0) + EuclideanSpace.proj i x *
          fderiv ℝ (T ℓ j) x (EuclideanSpace.single ℓ 1) := by
      intro ℓ
      have hd1 : DifferentiableAt ℝ (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).differentiableAt
      have hd2 : DifferentiableAt ℝ (T ℓ j) x := ((hT ℓ j).differentiable one_ne_zero) x
      simp only [hg]
      rw [fderiv_fun_mul hd1 hd2, ContinuousLinearMap.fderiv]
      by_cases h : i = ℓ
      · subst h; simp; ring
      · simp [h]
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hstat j x, mul_zero, add_zero]
    simp
  have hint : ∀ ℓ, Integrable (fun x => fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1)) := by
    intro ℓ
    have hcf : HasCompactSupport (fun x => fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1)) :=
      ((hgcs ℓ).fderiv (𝕜 := ℝ)).mono fun x hx => by
        intro h0; apply hx; simp [h0]
    exact (((hgC ℓ).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport hcf
  calc ∫ x, T i j x = ∫ x, ∑ ℓ, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) := by
        simp only [hder]
    _ = ∑ ℓ, ∫ x, fderiv ℝ (g ℓ) x (EuclideanSpace.single ℓ 1) :=
        integral_finsetSum _ fun ℓ _ => hint ℓ
    _ = 0 := Finset.sum_eq_zero fun ℓ _ => integral_fderiv_eq_zero (hgC ℓ) (hgcs ℓ) _

end VonLaue

end QEG.PaperIII
