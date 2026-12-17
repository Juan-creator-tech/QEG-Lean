module

public import Mathlib

/-!
# Paper V, Supplemental Material: first block

Mathematical cores of the supplemental statements.

* Exact Walsh diagonalization and quadratic character gap: `walsh_edge` (the cube edge
  form is `Σ_σ |σ|/4 · X̂_σ²`), `walsh_parseval`, `walsh_gap` (off the zero character the
  edge form dominates `2|X|²`, i.e. every fast frequency is at least `E_*`).
* Exact Gaussian block kernel: `blockKernel_zero` (`K'_μ(0,X) = 4μ − X`: scaling eigenvalue
  `4` of a quadratic mass and exact masslessness of the TT zero).
* Exact two-step Gaussian composition: `two_step_composition`
  (`R₂(R₂ K) = 16 [B₄ K⁻¹ B₄ᵀ]⁻¹` with `B₄ = B₂⁽¹⁾ B₂⁽⁰⁾`).
* Exact shear-dominated core profile: `csch_deriv`, `csch_deriv2`, `shear_profile`
  (the csch profile solves `−Z s'' + K s + Λ s³ = 0` and its first integral),
  `source_core_law` (`q = 2√(ZK) s₀ √(1 + Λ s₀²/(2K))`).
* Two-observable identifiability: `shear_identifiability` (injectivity, inverse and Jacobian
  `27/4 λ ρ² κ_V`).
* Trace-sector coercivity: `trace_coercivity`.
* Action-chart covariance of the Maxwell charge: `charge_chart_covariance`.
* Mechanical charts of `Λ`: `lambda_charts`; common Gauss denominator: `gauss_denominator`.
* Exact shear–cosmological ratio: `shear_cosmological_ratio`
  (`ν = 1/(2πc⁶)`, `λ_Λ = 4G/c⁵`, `μ_{S,0}/(2λ_Λ) = b/b_Λ`, `b_Λ = 16πGc`).
-/

@[expose] public section

open Real Filter Topology

namespace QEG.PaperV

def cubeEdge (X : Bool → Bool → Bool → ℝ) : ℝ :=
  (∑ b, ∑ c, (X false b c - X true b c) ^ 2) + (∑ a, ∑ c, (X a false c - X a true c) ^ 2)
    + ∑ a, ∑ b, (X a b false - X a b true) ^ 2

def walshChi (s x : Bool) : ℝ := if s && x then -1 else 1
def walshC (s₁ s₂ s₃ : Bool) (X : Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ c, walshChi s₁ a * walshChi s₂ b * walshChi s₃ c * X a b c
def walshWt (s : Bool) : ℝ := if s then 1 else 0

/-- **Exact Walsh diagonalization**: the cube edge form is `Σ_σ |σ|/4 · X̂_σ²`. -/
theorem walsh_edge (X : Bool → Bool → Bool → ℝ) :
    cubeEdge X = ∑ s₁, ∑ s₂, ∑ s₃, (walshWt s₁ + walshWt s₂ + walshWt s₃) / 4 * walshC s₁ s₂ s₃ X ^ 2 := by
  simp [cubeEdge, walshC, walshChi, walshWt]; ring

/-- Parseval identity for the Walsh transform on the cube. -/
theorem walsh_parseval (X : Bool → Bool → Bool → ℝ) :
    ∑ a, ∑ b, ∑ c, X a b c ^ 2 = (1 / 8) * ∑ s₁, ∑ s₂, ∑ s₃, walshC s₁ s₂ s₃ X ^ 2 := by
  simp [walshC, walshChi]; ring

/-- **Quadratic character gap**: off the zero character, `edge form ≥ 2|X|²`. -/
theorem walsh_gap (X : Bool → Bool → Bool → ℝ) (h0 : walshC false false false X = 0) :
    2 * ∑ a, ∑ b, ∑ c, X a b c ^ 2 ≤ cubeEdge X := by
  rw [walsh_edge, walsh_parseval]
  simp only [Fintype.sum_bool, walshWt, h0] at *
  simp
  nlinarith [sq_nonneg (walshC true true true X), sq_nonneg (walshC true true false X),
    sq_nonneg (walshC true false true X), sq_nonneg (walshC false true true X)]

noncomputable def blockKernel (μ p X : ℝ) : ℝ :=
  4 * (cos (p / 4) ^ 2 / (μ + 1 - cos (p / 2) - X / 4)
    + sin (p / 4) ^ 2 / (μ + 1 + cos (p / 2) - X / 4))⁻¹

/-- **Exact Gaussian block kernel** at `p = 0`: `K'_μ(0, X) = 4μ - X`. -/
theorem blockKernel_zero (μ X : ℝ) : blockKernel μ 0 X = 4 * μ - X := by
  simp [blockKernel]; ring

section TwoStep
open Matrix

/-- **Exact two-step Gaussian composition** `R₂(R₂ K) = 16 [B₄ K⁻¹ B₄ᵀ]⁻¹`. -/
theorem two_step_composition {m n p : ℕ} (B₁ : Matrix (Fin m) (Fin n) ℝ)
    (B₀ : Matrix (Fin n) (Fin p) ℝ) (K : Matrix (Fin p) (Fin p) ℝ)
    (hM : IsUnit (B₀ * K⁻¹ * B₀ᵀ).det) :
    (4 : ℝ) • (B₁ * ((4 : ℝ) • (B₀ * K⁻¹ * B₀ᵀ)⁻¹)⁻¹ * B₁ᵀ)⁻¹
      = (16 : ℝ) • ((B₁ * B₀) * K⁻¹ * (B₁ * B₀)ᵀ)⁻¹ := by
  set M := B₀ * K⁻¹ * B₀ᵀ
  have h1 : ((4 : ℝ) • M⁻¹)⁻¹ = (4 : ℝ)⁻¹ • M := by
    have : Invertible (4:ℝ) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ _ (Matrix.isUnit_nonsing_inv_det M hM), invOf_eq_inv,
      Matrix.nonsing_inv_nonsing_inv M hM]
  rw [h1, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : B₁ * M * B₁ᵀ = (B₁ * B₀) * K⁻¹ * (B₁ * B₀)ᵀ := by
    simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [h2]
  set N := (B₁ * B₀) * K⁻¹ * (B₁ * B₀)ᵀ
  by_cases hN : IsUnit N.det
  · have : Invertible ((4:ℝ)⁻¹) := invertibleOfNonzero (by norm_num)
    rw [Matrix.inv_smul _ _ hN, invOf_eq_inv, smul_smul]; norm_num
  · have h3 : ¬ IsUnit ((4:ℝ)⁻¹ • N).det := by
      rw [Matrix.det_smul]; simp [isUnit_iff_ne_zero] at hN ⊢; exact hN
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h3, Matrix.nonsing_inv_apply_not_isUnit _ hN]
    simp


end TwoStep

/-- The csch profile `A csch((x + x₀)/ξ)`. -/
noncomputable def cschProfile (A ξ x₀ x : ℝ) : ℝ := A / sinh ((x + x₀) / ξ)
noncomputable def cschProfile' (A ξ x₀ x : ℝ) : ℝ :=
  -(A * cosh ((x + x₀) / ξ)) / (ξ * sinh ((x + x₀) / ξ) ^ 2)
noncomputable def cschProfile'' (A ξ x₀ x : ℝ) : ℝ :=
  A * (sinh ((x + x₀) / ξ) ^ 2 + 2) / (ξ ^ 2 * sinh ((x + x₀) / ξ) ^ 3)

lemma hasDerivAt_u (ξ x₀ x : ℝ) : HasDerivAt (fun x => (x + x₀) / ξ) (1 / ξ) x := by
  simpa using ((hasDerivAt_id x).add_const x₀).div_const ξ

/-- First derivative of the csch profile. -/
theorem csch_deriv {A ξ x₀ x : ℝ} (hs : sinh ((x + x₀) / ξ) ≠ 0) :
    HasDerivAt (cschProfile A ξ x₀) (cschProfile' A ξ x₀ x) x := by
  have h := ((hasDerivAt_u ξ x₀ x).sinh).inv hs
  have := h.const_mul A
  unfold cschProfile cschProfile'
  convert this using 1
  · funext y; simp [div_eq_mul_inv]
  · ring

/-- Second derivative of the csch profile. -/
theorem csch_deriv2 {A ξ x₀ x : ℝ} (hξ : ξ ≠ 0) (hs : sinh ((x + x₀) / ξ) ≠ 0) :
    HasDerivAt (cschProfile' A ξ x₀) (cschProfile'' A ξ x₀ x) x := by
  have hu := hasDerivAt_u ξ x₀ x
  have hc := hu.cosh
  have hsh := hu.sinh
  have hden : HasDerivAt (fun y => ξ * sinh ((y + x₀) / ξ) ^ 2)
      (ξ * (2 * sinh ((x + x₀) / ξ) * (cosh ((x + x₀) / ξ) * (1 / ξ)))) x := by
    have := (hsh.pow 2).const_mul ξ
    convert this using 1; simp
  have hnum : HasDerivAt (fun y => -(A * cosh ((y + x₀) / ξ)))
      (-(A * (sinh ((x + x₀) / ξ) * (1 / ξ)))) x := (hc.const_mul A).neg
  have hq := hnum.div hden (by positivity)
  unfold cschProfile' cschProfile''
  convert hq using 1
  have hcc : cosh ((x + x₀) / ξ) ^ 2 = 1 + sinh ((x + x₀) / ξ) ^ 2 := by
    rw [cosh_sq]; ring
  field_simp
  rw [hcc]; ring

/-- **Exact shear-dominated core profile** (S, Theorem): the csch profile solves
`-Z s'' + K s + Λ s³ = 0` and the first integral. -/
theorem shear_profile {A ξ x₀ Z K Λ x : ℝ} (hξ : 0 < ξ) (hK : 0 < K) (hΛ : 0 < Λ)
    (hA : A ^ 2 = 2 * K / Λ) (hξZ : ξ ^ 2 = Z / K) (hs : sinh ((x + x₀) / ξ) ≠ 0) :
    -Z * cschProfile'' A ξ x₀ x + K * cschProfile A ξ x₀ x + Λ * cschProfile A ξ x₀ x ^ 3 = 0 ∧
    Z / 2 * cschProfile' A ξ x₀ x ^ 2
      = K / 2 * cschProfile A ξ x₀ x ^ 2 + Λ / 4 * cschProfile A ξ x₀ x ^ 4 := by
  have hZ : Z = K * ξ ^ 2 := by rw [hξZ]; field_simp
  have hΛ' : Λ = 2 * K / A ^ 2 := by
    have hA0 : A ^ 2 ≠ 0 := by rw [hA]; positivity
    field_simp; rw [hA]; field_simp
  have hcc : cosh ((x + x₀) / ξ) ^ 2 = 1 + sinh ((x + x₀) / ξ) ^ 2 := by rw [cosh_sq]; ring
  have hA2 : 0 < A ^ 2 := by rw [hA]; positivity
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA2
  unfold cschProfile cschProfile' cschProfile''
  rw [hZ, hΛ']
  constructor
  · field_simp; ring
  · field_simp; rw [hcc]; ring

/-- Source–core law. -/
theorem source_core_law {A ξ Z K Λ s₀ : ℝ} (hξ : 0 < ξ) (hK : 0 < K) (hΛ : 0 < Λ) (hZ : 0 < Z)
    (hApos : 0 < A) (hs₀ : 0 < s₀)
    (hA : A ^ 2 = 2 * K / Λ) (hξZ : ξ ^ 2 = Z / K) :
    let x₀ := ξ * arsinh (A / s₀)
    cschProfile A ξ x₀ 0 = s₀ ∧
    2 * Z * |cschProfile' A ξ x₀ 0| = 2 * √(Z * K) * s₀ * √(1 + Λ / (2 * K) * s₀ ^ 2) := by
  intro x₀
  have hu : (0 + x₀) / ξ = arsinh (A / s₀) := by simp only [x₀, zero_add]; field_simp
  have hsh : sinh ((0 + x₀) / ξ) = A / s₀ := by rw [hu, sinh_arsinh]
  have hch : cosh ((0 + x₀) / ξ) = √(1 + (A / s₀) ^ 2) := by rw [hu, cosh_arsinh]
  refine ⟨?_, ?_⟩
  · unfold cschProfile; rw [hsh]; field_simp
  · unfold cschProfile'
    rw [hsh, hch]
    have hZK : Z / ξ = √(Z * K) := by
      rw [eq_comm, sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have : Z = K * ξ ^ 2 := by rw [hξZ]; field_simp
      rw [this]; try field_simp
    have hl : Λ / (2 * K) = 1 / A ^ 2 := by rw [hA]; field_simp
    rw [hl]
    have e1 : 1 + (A / s₀) ^ 2 = (s₀ ^ 2 + A ^ 2) / s₀ ^ 2 := by field_simp
    have e2 : 1 + 1 / A ^ 2 * s₀ ^ 2 = (s₀ ^ 2 + A ^ 2) / A ^ 2 := by field_simp; ring
    rw [e1, e2, sqrt_div' _ (by positivity), sqrt_div' _ (by positivity),
      sqrt_sq hs₀.le, sqrt_sq hApos.le, ← hZK]
    have hpos : 0 < √(s₀ ^ 2 + A ^ 2) := by positivity
    rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp


/-- **Two-observable identifiability** of `b` and `κ_V`. -/
theorem shear_identifiability {ρ lam : ℝ} (hρ : 0 < ρ) (hl : 0 < lam) :
    (∀ b κ b' κ' : ℝ, 0 < κ → 0 < κ' →
      3 / 2 * b * ρ = 3 / 2 * b' * ρ → 9 / 4 * lam * κ ^ 2 * ρ = 9 / 4 * lam * κ' ^ 2 * ρ →
        b = b' ∧ κ = κ') ∧
    (∀ b κ : ℝ, 0 < κ →
      b = 2 * (3 / 2 * b * ρ) / (3 * ρ) ∧
      κ = 2 / 3 * √((9 / 4 * lam * κ ^ 2 * ρ) / (lam * ρ))) ∧
    (∀ b κ : ℝ, HasDerivAt (fun b => 3 / 2 * b * ρ) (3 / 2 * ρ) b ∧
      HasDerivAt (fun κ => 9 / 4 * lam * κ ^ 2 * ρ) (9 / 2 * lam * κ * ρ) κ ∧
      (3 / 2 * ρ) * (9 / 2 * lam * κ * ρ) - 0 * 0 = 27 / 4 * lam * ρ ^ 2 * κ) := by
  refine ⟨fun b κ b' κ' hκ hκ' h1 h2 => ⟨?_, ?_⟩, fun b κ hκ => ⟨?_, ?_⟩, fun b κ => ⟨?_, ?_, ?_⟩⟩
  · have : (3:ℝ) / 2 * ρ ≠ 0 := by positivity
    nlinarith [h1]
  · have hsq : κ ^ 2 = κ' ^ 2 := by
      have : 9 / 4 * lam * ρ ≠ 0 := by positivity
      have := h2; field_simp at this; nlinarith [this]
    exact (sq_eq_sq₀ hκ.le hκ'.le).mp hsq
  · field_simp
  · rw [show 9 / 4 * lam * κ ^ 2 * ρ / (lam * ρ) = (3 / 2 * κ) ^ 2 by field_simp; ring,
      sqrt_sq (by positivity)]; ring
  · simpa using ((hasDerivAt_id b).const_mul (3 / 2 : ℝ)).mul_const ρ
  · have := ((hasDerivAt_pow 2 κ).const_mul (9 / 4 * lam)).mul_const ρ
    simp only [show (2:ℕ) - 1 = 1 from rfl, show (4:ℕ) - 1 = 3 from rfl, pow_one,
      Nat.cast_ofNat] at this
    convert this using 1; ring
  · ring

/-- **Trace-sector coercivity.** -/
theorem trace_coercivity {a lam ρ : ℝ} (ha : 0 < a) (hl : 0 < lam) (hρ : 0 < ρ) :
    let V := fun χ : ℝ => ρ * (a / 2 * χ ^ 2 + lam / 4 * χ ^ 4)
    (∀ χ, 0 ≤ V χ) ∧ HasDerivAt (fun χ => ρ * (a * χ + lam * χ ^ 3)) (a * ρ) 0 ∧
      (∀ χ, HasDerivAt V (ρ * (a * χ + lam * χ ^ 3)) χ) ∧ Tendsto V (cocompact ℝ) atTop := by
  intro V
  refine ⟨fun χ => by positivity, ?_, fun χ => ?_, ?_⟩
  · have := (((hasDerivAt_id (0:ℝ)).const_mul a).add
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul lam)).const_mul ρ
    simp only [show (3:ℕ) - 1 = 2 from rfl, Nat.cast_ofNat] at this
    convert this using 1
    · funext y; simp only [Pi.add_apply, id]
    · simp; ring
  · have := (((hasDerivAt_pow 2 χ).const_mul (a / 2)).add
      ((hasDerivAt_pow 4 χ).const_mul (lam / 4))).const_mul ρ
    simp only [show (2:ℕ) - 1 = 1 from rfl, show (4:ℕ) - 1 = 3 from rfl, pow_one,
      Nat.cast_ofNat] at this
    convert this using 1; ring
  · have hn : Tendsto (fun χ : ℝ => ‖χ‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have h2 : Tendsto (fun χ : ℝ => ρ * (a / 2) * ‖χ‖ ^ 2) (cocompact ℝ) atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp hn).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun χ => ?_) h2
    simp only [V, Real.norm_eq_abs, sq_abs]
    nlinarith [pow_nonneg (sq_nonneg χ) 2, mul_pos hρ hl]

/-- **Action-chart covariance of the Maxwell charge.** -/
theorem charge_chart_covariance {l q A ħ c : ℝ} (hl : 0 < l) (hħ : ħ ≠ 0) (hc : c ≠ 0) :
    (l * q) * A / (l * ħ) = q * A / ħ ∧
    (l * q) ^ 2 / (4 * π * (l * ħ) * (l * c)) = q ^ 2 / (4 * π * ħ * c) ∧
    (√l * q) * (√l * A) / (l * ħ) = q * A / ħ ∧
    (√l * q) ^ 2 / (4 * π * (l * ħ) * c) = q ^ 2 / (4 * π * ħ * c) := by
  have hl0 := hl.ne'
  have hs : √l ^ 2 = l := sq_sqrt hl.le
  have hπ := pi_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · rw [show √l * q * (√l * A) = √l ^ 2 * (q * A) by ring, hs]; field_simp
  · rw [mul_pow, hs]; field_simp

/-- **Equivalent mechanical charts of the cosmological constant.** -/
theorem lambda_charts {ρ R V τ G c : ℝ} (hR : R ≠ 0) :
    -(2 * (ρ * R / 2) / R) = -ρ ∧ ρ * V * τ = (2 * π * ρ * V) * τ / (2 * π) ∧
    8 * π * G / c ^ 4 * ρ = 8 * π * G * ρ / c ^ 4 := by
  have hπ := pi_pos.ne'
  refine ⟨?_, ?_, by ring⟩
  · field_simp
  · field_simp

/-- **Common Gauss denominator of Coulomb and Newton forces.** -/
theorem gauss_denominator {q₁ q₂ ε G m₁ m₂ r : ℝ} (hr : r ≠ 0) :
    (q₁ * q₂ / ε) / (4 * π * r ^ 2) = q₁ * q₂ / (4 * π * ε * r ^ 2) ∧
    (-4 * π * G * m₁ * m₂) / (4 * π * r ^ 2) = -(G * m₁ * m₂ / r ^ 2) ∧
    4 * π * r ^ 2 * (1 / (4 * π * r ^ 2)) = 1 := by
  have hπ := pi_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [div_div]; ring
  · field_simp
  · field_simp

/-- **Exact shear-cosmological ratio** `μ_{S,0}/(2λ_Λ) = b/b_Λ`, `b_Λ = 16πGc`. -/
theorem shear_cosmological_ratio {c L G b : ℝ} (hc : 0 < c) (hL : 0 < L) (hG : G ≠ 0) :
    let ℓ := L / c ^ 2
    let E := c * ℓ
    let ρ := 1 / (2 * π * c * L ^ 2)
    let ν := ρ * ℓ ^ 3 / E
    let Λ := 8 * π * G * ρ / c ^ 4
    let lΛ := Λ * L ^ 2
    ν = 1 / (2 * π * c ^ 6) ∧ lΛ = 4 * G / c ^ 5 ∧
      ν * b / (2 * lΛ) = b / (16 * π * G * c) ∧ (ν * b / (2 * lΛ) = 1 ↔ b = 16 * π * G * c) := by
  intro ℓ E ρ ν Λ lΛ
  have hπ := pi_pos.ne'
  have hc0 := hc.ne'
  have hL0 := hL.ne'
  have h1 : ν = 1 / (2 * π * c ^ 6) := by simp only [ν, ρ, ℓ, E]; field_simp
  have h2 : lΛ = 4 * G / c ^ 5 := by simp only [lΛ, Λ, ρ]; field_simp; ring
  have h3 : ν * b / (2 * lΛ) = b / (16 * π * G * c) := by rw [h1, h2]; field_simp; ring
  refine ⟨h1, h2, h3, ?_⟩
  rw [h3, div_eq_one_iff_eq (by positivity)]

end QEG.PaperV
