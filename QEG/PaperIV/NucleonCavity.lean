module

public import Mathlib
public import QEG.PaperIV.Generations

/-!
# Paper IV, Supplement: the nucleonic cavity

* `orbit_character` (Supp. Prop. `prop:qegnucleoncavity`(N1)): the orbit character is `e^{αθ}`,
  `D(2π) = e^{2πα}`, and a winding `|w| ≥ 2` is excluded;
* `mixed_terms` ((N3)): with zero-mean fluctuation, second moment = covariance + mean²;
* `cubic_characters`, `shell_pullback`, `q3_expansion`, `gamma_reduction`, `gamma_canonical`,
  `cavity_dressing` (Supp. Thm. `thm:qegcavitygammaN`): `D ≅ Ran P₃` irreducible and orthogonal to
  `Ran P₂` (characters of `O`), `tr(J†R_rel J) = 2ζ²q₃`, `⟨s, R_rel s⟩ = ξ²q₃`, `[α²]q₃ = -7`,
  `γ_N = A_N - 14ζ² - 7ξ² = -21`, and `e^{2πα}(1 - 21α²) = 1 + 2πα + (2π² - 21)α² + O(α³)`;
* `cavity_scale`, `haar_mean`, `scale_alternatives` (Supp. Prop. `prop:qegcavityscale`):
  `m_{N,0}c² = 2·(2π)⁻²·ħω_* = ħc/(2π²ℓ_ap)`, with the excluded readings;
* `nucleon_electron_ratio` (Supp. Cor. `cor:qeggammaNneutroncheck`): the ratio `m_N/m_e` with the
  degree-zero datum `ℓ_ap²/ħ`;
* `stabilizer_multiplicities`, `q3_single_mode`, `axial_half`, `cubic_invariant`, `cubic_mean_zero`,
  `cubic_axis_value` (Supp. Prop. `prop:r26chargedcoreexchange`): one invariant line for an edge
  axis, none for a body diagonal; `q₃ = 1 + α - 7α² + 37α³ + O(α⁴)`; the ratio `1/2`; the cubic
  invariant `(3x²y - y³)/√6`, of zero mean and value `1/√6` on the axis;
* `depth_cancels` (Supp. Prop. `prop:r26returneddepth`): the returned depth cancels in every ratio
  of an action to an energy.
-/

@[expose] public section
namespace QEG.PaperIV.NucleonCavity
open Real Filter Asymptotics Matrix Topology

/-- `q₃ = 1 + α - 7α² + α³(37 + 84α)/(1 + 7α + 12α²)`: the coefficient of `α²` is `-7`. -/
theorem q3_expansion {a : ℝ} (ha : 0 ≤ a) :
    (1 + 6 * a) * (1 + 2 * a) / ((1 + 3 * a) * (1 + 4 * a)) =
      1 + a - 7 * a ^ 2 + a ^ 3 * (37 + 84 * a) / (1 + 7 * a + 12 * a ^ 2) := by
  have h1 : (1 + 3 * a) * (1 + 4 * a) ≠ 0 := by positivity
  have h2 : 1 + 7 * a + 12 * a ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- **The cavity exchange in the upper shell** (Supp. Thm. `thm:qegcavitygammaN`(ii)): an
equivariant bridge `J` with range in `Ran P₃` and `J†J = ζ²1₂`, and a source `s ∈ Ran P₃` with
`‖s‖² = ξ²`, see the returned shell `R_rel = P₂ + q₃P₃` as `q₃`: `tr(J†R_rel J) = 2ζ²q₃` and
`⟨s, R_rel s⟩ = ξ²q₃`. -/
theorem shell_pullback {n : Type*} [Fintype n] [DecidableEq n] (P₂ P₃ : Matrix n n ℝ)
    (J : Matrix n (Fin 2) ℝ) (s : n → ℝ) (q₃ ζ ξ : ℝ) (hJ2 : P₂ * J = 0) (hJ3 : P₃ * J = J)
    (hJJ : Jᵀ * J = ζ ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (hs2 : P₂ *ᵥ s = 0)
    (hs3 : P₃ *ᵥ s = s) (hsn : s ⬝ᵥ s = ξ ^ 2) :
    (Jᵀ * (P₂ + q₃ • P₃) * J).trace = 2 * ζ ^ 2 * q₃ ∧
      s ⬝ᵥ ((P₂ + q₃ • P₃) *ᵥ s) = ξ ^ 2 * q₃ := by
  constructor
  · rw [Matrix.mul_assoc, Matrix.add_mul, hJ2, zero_add, Matrix.smul_mul, hJ3, Matrix.mul_smul, hJJ,
      smul_smul, trace_smul, trace_one, Fintype.card_fin]
    simp; ring
  · rw [Matrix.add_mulVec, hs2, zero_add, Matrix.smul_mulVec, hs3, dotProduct_smul, hsn,
      smul_eq_mul]; ring

/-- **Mixed terms vanish** (Supp. Prop. `prop:qegnucleoncavity`(N3)): for a symmetric form `R` and
a shape `S = m + δ` whose fluctuation has zero mean in the ground level, the second moment is the
covariance plus the square of the mean. -/
theorem mixed_terms {n ι : Type*} [Fintype n] [Fintype ι] (R : Matrix n n ℝ) (hR : Rᵀ = R)
    (p : ι → ℝ) (hp : ∑ k, p k = 1) (m : n → ℝ) (δ : ι → n → ℝ) (h0 : ∑ k, p k • δ k = 0) :
    ∑ k, p k * ((m + δ k) ⬝ᵥ (R *ᵥ (m + δ k))) =
      ∑ k, p k * (δ k ⬝ᵥ (R *ᵥ δ k)) + m ⬝ᵥ (R *ᵥ m) := by
  have hsym : ∀ x y : n → ℝ, x ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ (R *ᵥ x) := by
    intro x y; rw [dotProduct_mulVec, ← mulVec_transpose, hR, dotProduct_comm]
  have expand : ∀ k, (m + δ k) ⬝ᵥ (R *ᵥ (m + δ k)) =
      m ⬝ᵥ (R *ᵥ m) + 2 * (δ k ⬝ᵥ (R *ᵥ m)) + δ k ⬝ᵥ (R *ᵥ δ k) := by
    intro k; rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsym m (δ k)]; ring
  have hcross : ∑ k, p k * (δ k ⬝ᵥ (R *ᵥ m)) = 0 := by
    have : ∑ k, p k * (δ k ⬝ᵥ (R *ᵥ m)) = (∑ k, p k • δ k) ⬝ᵥ (R *ᵥ m) := by
      rw [sum_dotProduct]; simp [smul_dotProduct]
    rw [this, h0, zero_dotProduct]
  simp only [expand, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  have : ∑ k, p k * (2 * (δ k ⬝ᵥ (R *ᵥ m))) = 2 * ∑ k, p k * (δ k ⬝ᵥ (R *ᵥ m)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, hcross]; ring

/-- **Reduction of the cavity coefficient** (Supp. Thm. `thm:qegcavitygammaN`(ii)–(iii)): the
`α²` coefficient of `2ζ²q₃ + ξ²q₃` is `-14ζ² - 7ξ²`, so `γ_N = A_N - 14ζ_N² - 7ξ_N²`; with the
canonical branch `A_N = 0`, `ζ_N² = ξ_N² = 1`, `γ_N = -21`. -/
theorem gamma_reduction (AN ζ2 ξ2 : ℝ) : AN + (2 * ζ2 + ξ2) * (-7) = AN - 14 * ζ2 - 7 * ξ2 := by ring

theorem gamma_canonical : (0 : ℝ) - 14 * 1 - 7 * 1 = -21 := by norm_num

/-- **Cavity dressing at second order** (Supp. Thm. `thm:qegcavitygammaN`(iii)):
`e^{2πα}(1 - 21α²) = 1 + 2πα + (2π² - 21)α² + O(α³)`. -/
theorem cavity_dressing :
    (fun a : ℝ => exp (2 * π * a) * (1 - 21 * a ^ 2) - (1 + 2 * π * a + (2 * π ^ 2 - 21) * a ^ 2))
      =O[𝓝 0] fun a => a ^ 3 := by
  have he := (Real.exp_sub_sum_range_isBigO_pow 3).comp_tendsto
    (show Tendsto (fun a : ℝ => 2 * π * a) (𝓝 0) (𝓝 0) by
      exact Continuous.tendsto' (by fun_prop) 0 0 (by simp))
  have he' : (fun a : ℝ => exp (2 * π * a) - (1 + 2 * π * a + 2 * π ^ 2 * a ^ 2)) =O[𝓝 0]
      fun a => a ^ 3 := by
    refine (he.congr_left fun a => ?_).trans ?_
    · simp [Finset.sum_range_succ, Nat.factorial]; ring
    · refine IsBigO.of_bound ((2 * π) ^ 3) (Eventually.of_forall fun a => ?_)
      simp [Function.comp, mul_pow]
  have hexp_bdd : (fun a : ℝ => exp (2 * π * a)) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((continuous_const.mul continuous_id).rexp.continuousAt (x := 0)).isBigO_one ℝ
  -- exp(2πa)(1 - 21a²) - P = (exp - T) - 21a²(exp - 1 - 2πa) + O(a³) pieces
  have h1 : (fun a : ℝ => (exp (2 * π * a) - (1 + 2 * π * a + 2 * π ^ 2 * a ^ 2)) * (1 - 21 * a ^ 2))
      =O[𝓝 0] fun a => a ^ 3 := by
    have hb : (fun a : ℝ => 1 - 21 * a ^ 2) =O[𝓝 0] fun _ => (1 : ℝ) :=
      ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).continuousAt (x := 0)).isBigO_one ℝ
    simpa using he'.mul hb
  have h2 : (fun a : ℝ => -21 * a ^ 3 * (2 * π + 2 * π ^ 2 * a)) =O[𝓝 0] fun a => a ^ 3 := by
    have hb : (fun a : ℝ => -21 * (2 * π + 2 * π ^ 2 * a)) =O[𝓝 0] fun _ => (1 : ℝ) :=
      ((continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
        (x := 0)).isBigO_one ℝ
    have := hb.mul (isBigO_refl (fun a : ℝ => a ^ 3) (𝓝 0))
    exact (this.congr_left fun a => by ring).congr_right fun a => by ring
  refine (h1.add h2).congr_left fun a => ?_
  ring

/-- **Order-zero cavity scale** (Supp. Prop. `prop:qegcavityscale`, Cor. `cor:qeggammaNneutroncheck`):
two channels, the Haar mean `1/(2π)` over each of the two unresolved phase directions, and the
one-orbit energy `ħω_* = ħc/ℓ`, give `m_{N,0}c² = ħc/(2π²ℓ)`. The Haar mean of a constant over one
turn is itself. -/
theorem cavity_scale {ħ c ℓ : ℝ} (hℓ : ℓ ≠ 0) :
    2 * (1 / (2 * π)) ^ 2 * (ħ * (c / ℓ)) = ħ * c / (2 * π ^ 2 * ℓ) := by
  have := pi_pos.ne'; field_simp

theorem haar_mean (x : ℝ) : 1 / (2 * π) * ∫ _θ in (0:ℝ)..(2 * π), x = x := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; have := pi_pos.ne'; field_simp

/-- **Excluded readings of the scale**: averaging the traversed direction as well divides by a
further `2π`; one or three channels give half or three halves of the scale. -/
theorem scale_alternatives {E : ℝ} (hE : E ≠ 0) :
    2 * (1 / (2 * π)) ^ 3 * E ≠ 2 * (1 / (2 * π)) ^ 2 * E ∧
      1 * (1 / (2 * π)) ^ 2 * E ≠ 2 * (1 / (2 * π)) ^ 2 * E ∧
      3 * (1 / (2 * π)) ^ 2 * E ≠ 2 * (1 / (2 * π)) ^ 2 * E := by
  have hπ := pi_pos
  have hk : (1 / (2 * π)) ^ 2 * E ≠ 0 := by positivity
  refine ⟨fun h => ?_, fun h => hk (by linarith), fun h => hk (by linarith)⟩
  have : (1 / (2 * π)) ^ 2 * E * (2 * (1 / (2 * π)) - 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact hk h'
  · have : 1 / (2 * π) = 1 := by linarith
    have : (2 * π) = 1 := by field_simp at this; linarith
    nlinarith [pi_gt_three]

/-- **The nucleon–electron ratio** (Supp. Cor. `cor:qeggammaNneutroncheck`): with
`m_N c² = ħc/(2π²ℓ)·e^{2πα}(1 - 21α²)` and `m_e c² = (18/5) D_e (4πα μ³c³ħ)^{1/2}`,
`m_N/m_e = 5c e^{2πα}(1 - 21α²) / (36π² D_e (4πα μ³c³ ℓ²/ħ)^{1/2})`. -/
theorem nucleon_electron_ratio {ħ c ℓ μ α De X : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hℓ : 0 < ℓ)
    (hμ : 0 < μ) (hα : 0 < α) (hDe : De ≠ 0) :
    (ħ * c / (2 * π ^ 2 * ℓ) * X) / (18 / 5 * De * Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3 * ħ)) =
      5 * c * X / (36 * π ^ 2 * De * Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3 * ℓ ^ 2 / ħ)) := by
  have hpos : 0 < 4 * π * α * μ ^ 3 * c ^ 3 := by have := pi_pos; positivity
  have e1 : Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3 * ħ) =
      Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3) * Real.sqrt ħ := Real.sqrt_mul hpos.le ħ
  have e2 : Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3 * ℓ ^ 2 / ħ) =
      Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3) * ℓ / Real.sqrt ħ := by
    rw [Real.sqrt_div' _ hħ.le, Real.sqrt_mul hpos.le, Real.sqrt_sq hℓ.le]
  have hs : 0 < Real.sqrt ħ := Real.sqrt_pos.mpr hħ
  have hs2 : Real.sqrt ħ ^ 2 = ħ := Real.sq_sqrt hħ.le
  have hq : 0 < Real.sqrt (4 * π * α * μ ^ 3 * c ^ 3) := Real.sqrt_pos.mpr hpos
  rw [e1, e2]
  have := pi_pos.ne'
  field_simp
  rw [hs2]; ring

/-- **(N1) Orbit character** (Supp. Prop. `prop:qegnucleoncavity`(N1), Thm. `thm:qegcavitygammaN`(ii)):
a continuous positive multiplicative character of the unwrapped orbit angle with generator `α`
(the homogeneous return weight) is `e^{αθ}`, and one turn of the primitive orbit of unit winding
gives `D(2π) = e^{2πα}`; a winding `w` with `|w| ≥ 2` gives a different character. -/
theorem orbit_character {D : ℝ → ℝ} (hc : Continuous D) (hpos : ∀ θ, 0 < D θ)
    (hmul : ∀ θ φ, D (θ + φ) = D θ * D φ) {α : ℝ}
    (hα : HasDerivAt (fun θ => Real.log (D θ)) α 0) :
    D (2 * π) = exp (2 * π * α) ∧
      ∀ w : ℤ, 2 ≤ |w| → α ≠ 0 → D (2 * π * w) ≠ D (2 * π) := by
  obtain ⟨h, -⟩ := QEG.PaperIV.positive_character hc hpos hmul hα
  refine ⟨by rw [h]; ring_nf, fun w hw hα0 he => ?_⟩
  rw [h, h] at he
  have := Real.exp_injective he
  have hπ := pi_pos
  have : (w : ℝ) = 1 := by
    have h2 : α * (2 * π) * ((w : ℝ) - 1) = 0 := by linear_combination this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso; rcases mul_eq_zero.mp h3 with h4 | h4
      · exact hα0 h4
      · linarith
    · linarith
  have : w = 1 := by exact_mod_cast this
  rw [this] at hw; norm_num at hw

/-- **Characters of the cubic group on the shape plane and the coexact projectors** (Supp. Thm.
`thm:qegcavitygammaN`(i)): on the classes `(E, 8C₃, 3C₂, 6C₄, 6C₂')`, `χ_D = χ_{Ran P₃} = (2,-1,2,0,0)`
and `χ_{Ran P₂} = (3,0,-1,1,-1)` give `⟨χ_D, χ_D⟩ = 1` and `⟨χ_D, χ_{Ran P₂}⟩ = 0`: `D ≅ Ran P₃` is
irreducible and has no equivariant map into `Ran P₂` (Schur's lemma, standard). -/
theorem cubic_characters :
    let sz : Fin 5 → ℝ := ![1, 8, 3, 6, 6]
    let χD : Fin 5 → ℝ := ![2, -1, 2, 0, 0]
    let χ2 : Fin 5 → ℝ := ![3, 0, -1, 1, -1]
    (∑ i, sz i * χD i * χD i) / 24 = 1 ∧ (∑ i, sz i * χD i * χ2 i) / 24 = 0 ∧ ∑ i, sz i = 24 := by
  simp [Fin.sum_univ_five]; norm_num

/-! ### Single-mode upper-shell exchange of an axial core (Supp. Prop. `prop:r26chargedcoreexchange`)
and the returned depth (Supp. Prop. `prop:r26returneddepth`) -/

/-- **(i) Stabilizers**: on the classes of `D₄ = Stab(e₃)` the character of `E` takes the values
`2, 2, 0, 2·2, 0`, so the trivial character has multiplicity one (the line `ℝQ̂(n₀)`); on `D₃`
(a body diagonal) it takes `2, -2, 0` and the multiplicity is zero. -/
theorem stabilizer_multiplicities :
    ((2 : ℝ) + 2 + 0 + 2 * 2 + 0) / 8 = 1 ∧ ((2 : ℝ) - 2 + 0) / 6 = 0 := by norm_num

/-- **(ii) Single-mode response**: `q₃ = 1 + α/(1 + 7α + 12α²) = 1 + α - 7α² + 37α³ + O(α⁴)`. -/
theorem q3_single_mode {a : ℝ} (ha : 0 ≤ a) :
    (1 + 6 * a) * (1 + 2 * a) / ((1 + 3 * a) * (1 + 4 * a)) = 1 + a / (1 + 7 * a + 12 * a ^ 2) ∧
      (1 + 6 * a) * (1 + 2 * a) / ((1 + 3 * a) * (1 + 4 * a)) =
        1 + a - 7 * a ^ 2 + 37 * a ^ 3 - a ^ 4 * (175 + 444 * a) / (1 + 7 * a + 12 * a ^ 2) := by
  have h1 : (1 + 3 * a) * (1 + 4 * a) ≠ 0 := by positivity
  have h2 : 1 + 7 * a + 12 * a ^ 2 ≠ 0 := by positivity
  constructor <;> field_simp <;> ring

/-- **(iii)** The axial core reaches one mode and the cavity trace two: the ratio of the
second-order exchanges is `[α²]q₃ / (2[α²]q₃) = dim A₁/dim E = 1/2`. -/
theorem axial_half : (-7 : ℝ) / (2 * -7) = 1 / 2 := by norm_num

/-- **(iv) The cubic invariant of the shape plane**: for `S = x·diag(1,-1,0)/√2 + y·diag(1,1,-2)/√6`,
`tr S³ = (3x²y - y³)/√6`. -/
theorem cubic_invariant (x y : ℝ) :
    (x / Real.sqrt 2 + y / Real.sqrt 6) ^ 3 + (-x / Real.sqrt 2 + y / Real.sqrt 6) ^ 3 +
        (-2 * y / Real.sqrt 6) ^ 3 = (3 * x ^ 2 * y - y ^ 3) / Real.sqrt 6 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6' : Real.sqrt 6 ≠ 0 := by positivity
  have key : ∀ a b : ℝ, (a + b) ^ 3 + (-a + b) ^ 3 + (-2 * b) ^ 3 = 6 * b * (a ^ 2 - b ^ 2) := by
    intro a b; ring
  have e1 : -x / Real.sqrt 2 = -(x / Real.sqrt 2) := by ring
  have e3 : -2 * y / Real.sqrt 6 = -2 * (y / Real.sqrt 6) := by ring
  rw [e1, e3, key, div_pow, div_pow, h2, h6]
  field_simp; ring

/-- The cubic invariant has zero mean on the unit circle of `D` (antiderivative
`cos θ - (4/3)cos³θ`) and value `1/√6` at `Q̂(e₃) = -diag(1,1,-2)/√6` (`x = 0`, `y = -1`). -/
theorem cubic_mean_zero :
    ∫ θ in (0:ℝ)..(2 * π), (3 * cos θ ^ 2 * sin θ - sin θ ^ 3) = 0 := by
  have hd : ∀ θ ∈ Set.uIcc (0:ℝ) (2 * π), HasDerivAt (fun t => cos t - 4 / 3 * cos t ^ 3)
      (3 * cos θ ^ 2 * sin θ - sin θ ^ 3) θ := by
    intro θ _
    have := ((hasDerivAt_cos θ).sub (((hasDerivAt_cos θ).pow 3).const_mul (4 / 3)))
    convert this using 1
    have := sin_sq_add_cos_sq θ
    simp; linear_combination (-(sin θ)) * this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp

theorem cubic_axis_value : (3 * 0 ^ 2 * (-1) - (-1) ^ 3) / Real.sqrt 6 = 1 / Real.sqrt 6 := by
  norm_num

/-- **Returned depth and its cancellation** (Supp. Prop. `prop:r26returneddepth`, Ident.
`hyp:r26chargedcoordinate`): the depth `S_ret = (1 - 7α²)S₀` divides the action and every localized
energy once, so it cancels in every ratio of an action to an energy (e.g. `h/m_n`). -/
theorem depth_cancels {A E S : ℝ} (hS : S ≠ 0) : (A / S) / (E / S) = A / E := by
  rcases eq_or_ne E 0 with h | h
  · simp [h]
  · field_simp

end QEG.PaperIV.NucleonCavity
