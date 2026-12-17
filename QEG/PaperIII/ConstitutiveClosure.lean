module

public import QEG.PaperIII.CubeCochain

/-!
# Paper III, §11: the linear constitutive closure

* `em_second_order_table` (Thm. 11.2, electromagnetic rows): from the completed master pair
  `μ̂ = 1 + 4α + (49/16)α²` and `Ẑ = 1 + α/5 - (71/50 + π(15+√6)/15)α²` (Thm. 8.28), the rows
  `c = Z/μ`, `ε = μ/Z²`, `Y = 1/Z`, `K_e ∝ Z²/μ` have the tabulated coefficients `C₁, C₂`, each
  with an explicit polynomial remainder of order `α³`.
* `boltzmann_prefactor` (Cor. 11.1): `μ/c²` at primitive order is `(5π²/12) α¹¹`.
* `storage_cubic_bookkeeping` (Prop. 11.3): the reciprocal of
  `1 + C₁α + C₂α² + κ₃α³` with `C₁ = -18/5`, `C₂ = 683/80 - 2d_Z` has cubic coefficient
  `-κ₃ - 7407/500 + (72/5) d_Z`.
* `contractive_evolution`, `coherent_unitary` (Prop. 11.4): a generator with dissipative
  symmetric part gives `‖e^{tK}x‖ ≤ ‖x‖` for `t ≥ 0`; a skew generator gives a unitary flow.
* `scalar_compliance` (Lemma 11.5): an unmarked compliance `yI + bΠ` invariant under an
  automorphism that moves `Π` has `b = 0`.
* `symmetric_fibre_dimension`, `ten_channel_determinant` (Thm. 11.6, Cor. 11.7):
  `dim Sym²(ℝ^{1,3}) = 10`, `det(Y₀ I₁₀) = Y₀¹⁰` and `det = Y₀¹⁰ ∏(1+δₐ)`.
* `em_thermal_ladder` (Prop. 11.9): `{μ, 4πK_e, k_B} = μ{1, c², c⁻²F_T}`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem em_second_order_table :
    (∃ R : ℝ → ℝ, Continuous R ∧ ∀ x, muHat x *
      (1 - 19 / 5 * x + (4287 / 400 - Real.pi - Real.pi * Real.sqrt 6 / 15) * x ^ 2) -
        ZHat x = x ^ 3 * R x) ∧
    (∃ R : ℝ → ℝ, Continuous R ∧ ∀ x,
      (1 + 18 / 5 * x + (1769 / 400 + 2 * Real.pi + 2 * Real.pi * Real.sqrt 6 / 15) * x ^ 2) *
        ZHat x ^ 2 - muHat x = x ^ 3 * R x) ∧
    (∃ R : ℝ → ℝ, Continuous R ∧ ∀ x,
      (1 - 1 / 5 * x + (73 / 50 + Real.pi + Real.pi * Real.sqrt 6 / 15) * x ^ 2) * ZHat x - 1 =
        x ^ 3 * R x) ∧
    (∃ R : ℝ → ℝ, Continuous R ∧ ∀ x,
      (1 - 18 / 5 * x + (683 / 80 - 2 * Real.pi - 2 * Real.pi * Real.sqrt 6 / 15) * x ^ 2) *
        muHat x - ZHat x ^ 2 = x ^ 3 * R x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun x =>
      -49*Real.pi*(Real.sqrt 6)*x/240 - 4*Real.pi*(Real.sqrt 6)/15 - 49*Real.pi*x/16 -
      4*Real.pi + 210063*x/6400 + 12493/400, by fun_prop, fun x => ?_⟩
    simp only [muHat, ZHat, dZ]; ring
  · refine ⟨fun x =>
      2*Real.pi^3*(Real.sqrt 6)^3*x^3/3375 + 2*Real.pi^3*(Real.sqrt 6)^2*x^3/75 +
      2*Real.pi^3*(Real.sqrt 6)*x^3/5 + 2*Real.pi^3*x^3 +
      449*Real.pi^2*(Real.sqrt 6)^2*x^3/10000 + 14*Real.pi^2*(Real.sqrt 6)^2*x^2/1125 -
      Real.pi^2*(Real.sqrt 6)^2*x/75 + 1347*Real.pi^2*(Real.sqrt 6)*x^3/1000 +
      28*Real.pi^2*(Real.sqrt 6)*x^2/75 - 2*Real.pi^2*(Real.sqrt 6)*x/5 +
      4041*Real.pi^2*x^3/400 + 14*Real.pi^2*x^2/5 - 3*Real.pi^2*x +
      55309*Real.pi*(Real.sqrt 6)*x^3/50000 + 7319*Real.pi*(Real.sqrt 6)*x^2/15000 -
      2609*Real.pi*(Real.sqrt 6)*x/3000 - 34*Real.pi*(Real.sqrt 6)/75 +
      165927*Real.pi*x^3/10000 + 7319*Real.pi*x^2/1000 - 2609*Real.pi*x/200 - 34*Real.pi/5 +
      8917529*x^3/1000000 + 237353*x^2/50000 - 62057*x/5000 - 8879/1000, by fun_prop, fun x => ?_⟩
    simp only [muHat, ZHat, dZ]; ring
  · refine ⟨fun x =>
      -Real.pi^2*(Real.sqrt 6)^2*x/225 - 2*Real.pi^2*(Real.sqrt 6)*x/15 - Real.pi^2*x -
      24*Real.pi*(Real.sqrt 6)*x/125 + 2*Real.pi*(Real.sqrt 6)/75 - 72*Real.pi*x/25 +
      2*Real.pi/5 - 5183*x/2500 + 72/125, by fun_prop, fun x => ?_⟩
    simp only [ZHat, dZ]; ring
  · refine ⟨fun x =>
      -Real.pi^2*(Real.sqrt 6)^2*x/225 - 2*Real.pi^2*(Real.sqrt 6)*x/15 - Real.pi^2*x -
      1793*Real.pi*(Real.sqrt 6)*x/3000 - 38*Real.pi*(Real.sqrt 6)/75 - 1793*Real.pi*x/200 -
      38*Real.pi/5 + 3860751*x/160000 + 23693/1000, by fun_prop, fun x => ?_⟩
    simp only [muHat, ZHat, dZ]; ring

/-- Primitive Boltzmann prefactor: with `μ = π α³` and `c = (K_Z/K_μ) α⁻⁴`, `K_Z² = 12π/5`,
`μ/c² = (5π²/12) α¹¹`. -/
theorem boltzmann_prefactor (α : ℝ) (hα : 0 < α) :
    Real.pi * α ^ 3 / (Real.sqrt (12 * Real.pi / 5) / Real.pi * α⁻¹ ^ 4) ^ 2 =
      5 * Real.pi ^ 2 / 12 * α ^ 11 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : Real.sqrt (12 * Real.pi / 5) ^ 2 = 12 * Real.pi / 5 := Real.sq_sqrt (by positivity)
  rw [mul_pow, div_pow, hs]
  field_simp

/-- Series inversion through cubic order: the storage reciprocal of `K_e`. -/
theorem storage_cubic_bookkeeping (κ₃ x : ℝ) :
    let C₁ : ℝ := -18 / 5
    let C₂ : ℝ := 683 / 80 - 2 * dZ
    let G₃ : ℝ := -κ₃ - 7407 / 500 + 72 / 5 * dZ
    (1 + C₁ * x + C₂ * x ^ 2 + κ₃ * x ^ 3) *
        (1 - C₁ * x + (C₁ ^ 2 - C₂) * x ^ 2 + G₃ * x ^ 3) =
      1 + x ^ 4 * ((C₁ * G₃ + C₂ * (C₁ ^ 2 - C₂) - κ₃ * C₁) + (C₂ * G₃ + κ₃ * (C₁ ^ 2 - C₂)) * x +
        κ₃ * G₃ * x ^ 2) := by
  intro C₁ C₂ G₃
  simp only [C₁, C₂, G₃]
  ring

/-! ## Contractive and coherent evolution -/

section Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem evolution_hasDerivAt (K : E →L[ℝ] E) (x : E) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ‖NormedSpace.exp (u • K) x‖ ^ 2)
      (2 * inner ℝ (NormedSpace.exp (t • K) x) (K (NormedSpace.exp (t • K) x))) t := by
  have hg : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • K) x)
      (K (NormedSpace.exp (t • K) x)) t := by
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t
    have h2 := h1.clm_apply (hasDerivAt_const t x)
    simpa using h2
  have := hg.inner ℝ hg
  simp only [real_inner_self_eq_norm_sq] at this
  convert this using 1
  rw [real_inner_comm]; ring

/-- A generator whose symmetric part is dissipative gives a contraction semigroup. -/
theorem contractive_evolution (K : E →L[ℝ] E) (hK : ∀ v, inner ℝ v (K v) ≤ 0) (x : E) (t : ℝ)
    (ht : 0 ≤ t) : ‖NormedSpace.exp (t • K) x‖ ≤ ‖x‖ := by
  have hanti : Antitone (fun u : ℝ => ‖NormedSpace.exp (u • K) x‖ ^ 2) := by
    apply antitone_of_deriv_nonpos (fun u => (evolution_hasDerivAt K x u).differentiableAt)
    intro u
    rw [(evolution_hasDerivAt K x u).deriv]
    nlinarith [hK (NormedSpace.exp (u • K) x)]
  have h := hanti ht
  simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A skew generator gives an isometric (coherent) flow. -/
theorem coherent_isometric (K : E →L[ℝ] E) (hK : ∀ v, inner ℝ v (K v) = 0) (x : E) (t : ℝ) :
    ‖NormedSpace.exp (t • K) x‖ = ‖x‖ := by
  have hconst := is_const_of_deriv_eq_zero
    (f := fun u : ℝ => ‖NormedSpace.exp (u • K) x‖ ^ 2)
    (fun u => (evolution_hasDerivAt K x u).differentiableAt)
    (fun u => by rw [(evolution_hasDerivAt K x u).deriv, hK, mul_zero]) t 0
  simp only [zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hconst
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hconst

end Evolution

/-! ## The unmarked ten-channel compliance -/

/-- An unmarked compliance `yI + bP`, invariant under an automorphism `U` that moves `P`,
has `b = 0`. -/
theorem scalar_compliance {n : Type*} [Fintype n] [DecidableEq n] (y b : ℝ)
    (P U : Matrix n n ℝ) (hU : U * U⁻¹ = 1)
    (hinv : U * (y • 1 + b • P) * U⁻¹ = y • 1 + b • P) (hmove : U * P * U⁻¹ ≠ P) : b = 0 := by
  by_contra hb
  apply hmove
  have h : U * (y • (1 : Matrix n n ℝ) + b • P) * U⁻¹ =
      y • 1 + b • (U * P * U⁻¹) := by
    rw [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hU,
      mul_smul_comm, smul_mul_assoc]
  rw [h] at hinv
  have := add_left_cancel hinv
  exact smul_right_injective _ hb this

/-- `Sym²(ℝ⁴)` has ten independent components. -/
theorem symmetric_fibre_dimension :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 ≤ p.2).card = 10 := by decide

theorem ten_channel_determinant (Y₀ : ℝ) (δ : Fin 10 → ℝ) :
    (Y₀ • (1 : Matrix (Fin 10) (Fin 10) ℝ)).det = Y₀ ^ 10 ∧
    (diagonal fun a => Y₀ * (1 + δ a)).det = Y₀ ^ 10 * ∏ a, (1 + δ a) := by
  constructor
  · rw [det_smul, det_one, mul_one, Fintype.card_fin]
  · rw [det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- The electromagnetic–thermal ladder `{μ, 4πK_e, k_B} = μ{1, c², c⁻² F_T}` with `Z = μc` and
`K_e = Z²/(4πμ)`. -/
theorem em_thermal_ladder (μ c FT : ℝ) (hμ : μ ≠ 0) :
    4 * Real.pi * ((μ * c) ^ 2 / (4 * Real.pi * μ)) = μ * c ^ 2 ∧
      μ / c ^ 2 * FT = μ * (c⁻¹ ^ 2 * FT) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · field_simp
  · rw [inv_pow]; ring

/-! ## The thermal and metric rows -/

/-- The prepared trace contact `δK = √3 α k₀ P_Θ` on a unit trace line gives the exact Schur
kernel `k_T(α) = k₀(1 + √3 α)`, so `F_T = (1 + √3 α)⁻¹` (Thm. 9.2, Thm. 9.3). -/
theorem trace_factor {n : Type*} [Fintype n] [DecidableEq n] (b : n → ℝ) (hb : b ⬝ᵥ b = 1)
    (k₀ α : ℝ) :
    let K : Matrix n n ℝ := k₀ • 1 + (Real.sqrt 3 * α * k₀) • vecMulVec b b
    K *ᵥ b = (k₀ * (1 + Real.sqrt 3 * α)) • b ∧ b ⬝ᵥ (K *ᵥ b) = k₀ * (1 + Real.sqrt 3 * α) := by
  intro K
  have hKb : K *ᵥ b = (k₀ * (1 + Real.sqrt 3 * α)) • b := by
    simp only [K, add_mulVec, smul_mulVec, one_mulVec]
    rw [vecMulVec_mulVec, hb, MulOpposite.op_one, one_smul]
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨hKb, ?_⟩
  rw [hKb, dotProduct_smul, hb, smul_eq_mul, mul_one]

/-- The remaining rows of the table (Thm. 11.2): `G⋆ = D_G N_C ε` with `D_G = 1 - (21/5)α²`,
`G_long = μ F_L^hom` with `F_L^hom = (1 + α/3)⁻¹`, and `k_B = (μ/c²) F_T` with
`μ/c² ∝ μ̂³/Ẑ²` and `F_T = (1 + √3 α)⁻¹`. -/
theorem metric_thermal_rows :
    (∃ R : ℝ → ℝ, Continuous R ∧ ∀ x,
      (1 + 18 / 5 * x + (89 / 400 + 2 * dZ) * x ^ 2) -
        (1 + 18 / 5 * x + (1769 / 400 + 2 * Real.pi + 2 * Real.pi * Real.sqrt 6 / 15) * x ^ 2) *
          (1 - 21 / 5 * x ^ 2) = x ^ 3 * R x) ∧
    (∀ x, (1 + 11 / 3 * x + 265 / 144 * x ^ 2) * (1 + x / 3) - muHat x = x ^ 3 * (265 / 432)) ∧
    (∃ R : ℝ → ℝ, Continuous R ∧ ∀ x,
      (1 + (58 / 5 - Real.sqrt 3) * x +
        (23339 / 400 + 2 * dZ - 58 / 5 * Real.sqrt 3) * x ^ 2) * ZHat x ^ 2 *
          (1 + Real.sqrt 3 * x) - muHat x ^ 3 = x ^ 3 * R x) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun x =>
      14*Real.pi*(Real.sqrt 6)*x/25 + 42*Real.pi*x/5 + 37149*x/2000 + 378/25,
      by fun_prop, fun x => ?_⟩
    simp only [dZ]; ring
  · intro x; simp only [muHat]; ring
  · refine ⟨fun x =>
      2*Real.pi^3*(Real.sqrt 3)*(Real.sqrt 6)^3*x^4/3375 +
      2*Real.pi^3*(Real.sqrt 3)*(Real.sqrt 6)^2*x^4/75 +
      2*Real.pi^3*(Real.sqrt 3)*(Real.sqrt 6)*x^4/5 + 2*Real.pi^3*(Real.sqrt 3)*x^4 +
      2*Real.pi^3*(Real.sqrt 6)^3*x^3/3375 + 2*Real.pi^3*(Real.sqrt 6)^2*x^3/75 +
      2*Real.pi^3*(Real.sqrt 6)*x^3/5 + 2*Real.pi^3*x^3 +
      8537*Real.pi^2*(Real.sqrt 3)*(Real.sqrt 6)^2*x^4/30000 -
      4*Real.pi^2*(Real.sqrt 3)*(Real.sqrt 6)^2*x^3/1125 -
      4*Real.pi^2*(Real.sqrt 3)*(Real.sqrt 6)^2*x^2/225 +
      8537*Real.pi^2*(Real.sqrt 3)*(Real.sqrt 6)*x^4/1000 -
      8*Real.pi^2*(Real.sqrt 3)*(Real.sqrt 6)*x^3/75 -
      8*Real.pi^2*(Real.sqrt 3)*(Real.sqrt 6)*x^2/15 + 25611*Real.pi^2*(Real.sqrt 3)*x^4/400 -
      4*Real.pi^2*(Real.sqrt 3)*x^3/5 - 4*Real.pi^2*(Real.sqrt 3)*x^2 -
      58*Real.pi^2*(Real.sqrt 6)^2*x^4/375 + 8137*Real.pi^2*(Real.sqrt 6)^2*x^3/30000 +
      6*Real.pi^2*(Real.sqrt 6)^2*x^2/125 - Real.pi^2*(Real.sqrt 6)^2*x/75 -
      116*Real.pi^2*(Real.sqrt 6)*x^4/25 + 8137*Real.pi^2*(Real.sqrt 6)*x^3/1000 +
      36*Real.pi^2*(Real.sqrt 6)*x^2/25 - 2*Real.pi^2*(Real.sqrt 6)*x/5 - 174*Real.pi^2*x^4/5 +
      24411*Real.pi^2*x^3/400 + 54*Real.pi^2*x^2/5 - 3*Real.pi^2*x +
      565799*Real.pi*(Real.sqrt 3)*(Real.sqrt 6)*x^4/50000 -
      979*Real.pi*(Real.sqrt 3)*(Real.sqrt 6)*x^3/600 -
      8153*Real.pi*(Real.sqrt 3)*(Real.sqrt 6)*x^2/1000 +
      4*Real.pi*(Real.sqrt 3)*(Real.sqrt 6)*x/75 + 2*Real.pi*(Real.sqrt 3)*(Real.sqrt 6)/15 +
      1697397*Real.pi*(Real.sqrt 3)*x^4/10000 - 979*Real.pi*(Real.sqrt 3)*x^3/40 -
      24459*Real.pi*(Real.sqrt 3)*x^2/200 + 4*Real.pi*(Real.sqrt 3)*x/5 +
      2*Real.pi*(Real.sqrt 3) - 4118*Real.pi*(Real.sqrt 6)*x^4/625 +
      583799*Real.pi*(Real.sqrt 6)*x^3/50000 + 26423*Real.pi*(Real.sqrt 6)*x^2/5000 -
      7873*Real.pi*(Real.sqrt 6)*x/1000 - 38*Real.pi*(Real.sqrt 6)/25 - 12354*Real.pi*x^4/125 +
      1751397*Real.pi*x^3/10000 + 79269*Real.pi*x^2/1000 - 23619*Real.pi*x/200 - 114*Real.pi/5 +
      117651899*(Real.sqrt 3)*x^4/1000000 - 1657069*(Real.sqrt 3)*x^3/50000 -
      163373*(Real.sqrt 3)*x^2/1000 + 23339*(Real.sqrt 3)*x/1000 + 23339*(Real.sqrt 3)/400 -
      438567*x^4/6250 + 6569356711*x^3/64000000 - 4630803*x^2/200000 - 55776339*x/160000 -
      183209/1000, by fun_prop, fun x => ?_⟩
    simp only [muHat, ZHat, dZ]
    linear_combination (
      -58*Real.pi^2*(Real.sqrt 6)^2*x^7/1125 - Real.pi^2*(Real.sqrt 6)^2*x^6/225 -
        116*Real.pi^2*(Real.sqrt 6)*x^7/75 - 2*Real.pi^2*(Real.sqrt 6)*x^6/15 -
        58*Real.pi^2*x^7/5 - Real.pi^2*x^6 - 4118*Real.pi*(Real.sqrt 6)*x^7/1875 +
        3*Real.pi*(Real.sqrt 6)*x^6/25 + 118*Real.pi*(Real.sqrt 6)*x^5/75 +
        2*Real.pi*(Real.sqrt 6)*x^4/15 - 4118*Real.pi*x^7/125 + 9*Real.pi*x^6/5 +
        118*Real.pi*x^5/5 + 2*Real.pi*x^4 - 146189*x^7/6250 + 11431*x^6/2500 + 4131*x^5/125 -
        46*x^4/25 - 12*x^3 - x^2) * h3

/-- The relative contact quotient `D_G = ρ_sc/ρ_TT = (1 - α²/3)/(1 + (58/15)α²)`, with
`58/15 = 4 - λ₅` and `1/3 = λ₁`, is `1 - (21/5)α² + O(α³)` (Thm. 10.37). -/
theorem contact_quotient (x : ℝ) :
    (1 - x ^ 2 / 3) - (1 - 21 / 5 * x ^ 2) * (1 + 58 / 15 * x ^ 2) = x ^ 3 * (406 / 25 * x) ∧
    (4 : ℝ) - 2 / 15 = 58 / 15 ∧ (1 : ℝ) / 3 + 58 / 15 = 21 / 5 := by
  refine ⟨by ring, by norm_num, by norm_num⟩

end QEG.PaperIII
