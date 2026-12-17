module

public import Mathlib

/-!
# Paper III, §§3–4: residues, the torsional response and the primitive action period

* `residue_invariant`, `residue_chain_invariant`, `adjoint_convention_trivial` (Prop. 3.5): a
  source/determination pair rescaled contragrediently, `B ↦ aB`, `D ↦ a⁻¹D`, leaves `DRB`
  invariant, also along a serial chain; under the Hilbert-adjoint convention `B*RB ↦ a² B*RB` an
  invariant matrix element vanishes.
* `symmetric_commutant_scalar`, `const_of_transitive` (Prop. 4.6): a symmetric map of the oriented
  plane commuting with the quarter-turn is a scalar, and a coefficient invariant under a transitive
  action is constant.
* `circulation`, `circulation_fixes_source` (Lemma 4.7): the circulation of `α ê + β I₊ê` around the
  frame circle is `2πβ`, so the circulation `2π` fixes the angular part to `1`.
* `response_radius` (Prop. 4.8): the inverse response `κ⁻¹ I₊e` of the unit source has norm `κ⁻¹`.
* `canonical_action`, `action_ge_area`, `action_eq_area_iff`, `hbar_eq_area` (Thm. 4.10): the action
  of `q = a cos θ + b sin θ` is `(‖a‖² + ‖b‖²)/2`, at least the oriented area `⟪I₊a, b⟫`, with
  equality exactly on the circular orbit `b = I₊a`, where it is `ℓ_ap²`.
* `action_ratio_covariant` (Cor. 4.11): `ħ/ℓ_ap²` and `𝒮/ħ` are unchanged by the chart rescaling.
-/

@[expose] public section

open Real

namespace QEG.PaperIII

/-! ## Coordinate invariance of normalized residues -/

theorem residue_invariant {S H T : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup H]
    [Module ℝ H] [AddCommGroup T] [Module ℝ T] (B : S →ₗ[ℝ] H) (R : H →ₗ[ℝ] H) (D : H →ₗ[ℝ] T)
    (a : ℝ) (ha : a ≠ 0) : (a⁻¹ • D) ∘ₗ R ∘ₗ (a • B) = D ∘ₗ R ∘ₗ B := by
  ext x
  simp [smul_smul, inv_mul_cancel₀ ha]

theorem residue_chain_invariant (n : ℕ) (a m : Fin n → ℝ) (ha : ∀ k, a k ≠ 0) :
    ∏ k, ((a k)⁻¹ * m k * a k) = ∏ k, m k := by
  refine Finset.prod_congr rfl fun k _ => ?_
  field_simp [ha k]

theorem adjoint_convention_trivial (m : ℝ) (h : ∀ a : ℝ, a ≠ 0 → a ^ 2 * m = m) : m = 0 := by
  have := h 2 (by norm_num); linarith

/-! ## The universal torsional response -/

theorem symmetric_commutant_scalar (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hc : M * !![0, -1; 1, 0] = !![0, -1; 1, 0] * M) (hs : M.transpose = M) :
    ∃ c : ℝ, M = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  have s01 := congrFun (congrFun hs 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 s01
  refine ⟨M 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem const_of_transitive {G X : Type*} [Group G] [MulAction G X] (κ : X → ℝ)
    (hinv : ∀ (g : G) x, κ (g • x) = κ x) (htr : ∀ x y : X, ∃ g : G, g • x = y) (x y : X) :
    κ x = κ y := by
  obtain ⟨g, rfl⟩ := htr x y
  exact (hinv g x).symm

/-! ## The primitive integral-character source -/

/-- The circulation of the equivariant source `α ê + β I₊ê` around the frame circle. -/
theorem circulation (α β : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), (α * (cos θ * (-sin θ) + sin θ * cos θ) +
      β * ((-sin θ) * (-sin θ) + cos θ * cos θ)) = 2 * π * β := by
  have h : ∀ θ : ℝ, α * (cos θ * (-sin θ) + sin θ * cos θ) +
      β * ((-sin θ) * (-sin θ) + cos θ * cos θ) = β := by
    intro θ; linear_combination β * sin_sq_add_cos_sq θ
  simp only [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

theorem circulation_fixes_source (α β : ℝ)
    (h : ∫ θ in (0 : ℝ)..(2 * π), (α * (cos θ * (-sin θ) + sin θ * cos θ) +
      β * ((-sin θ) * (-sin θ) + cos θ * cos θ)) = 2 * π) : β = 1 := by
  rw [circulation] at h
  have hπ : (0 : ℝ) < 2 * π := by positivity
  nlinarith

/-! ## The response circle and the action period -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ E _ x y

theorem response_radius (I : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫) (κ : ℝ)
    (hκ : 0 < κ) (e : E) (he : ‖e‖ = 1) : ‖κ⁻¹ • I e‖ = κ⁻¹ := by
  have hn : ‖I e‖ = ‖e‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hiso]
  rw [norm_smul, hn, he, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ)]

theorem norm_I (I : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫) (x : E) : ‖I x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hiso]

/-- The oriented area is at most the action, `⟪I₊a, b⟫ ≤ (‖a‖² + ‖b‖²)/2`. -/
theorem action_ge_area (I : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫) (a b : E) :
    ⟪I a, b⟫ ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h := norm_sub_sq_real b (I a)
  have h0 : 0 ≤ ‖b - I a‖ ^ 2 := sq_nonneg _
  rw [norm_I I hiso, real_inner_comm] at h
  linarith

/-- Equality holds exactly on the circular orbit `b = I₊a`. -/
theorem action_eq_area_iff (I : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫) (a b : E) :
    ⟪I a, b⟫ = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 ↔ b = I a := by
  have h := norm_sub_sq_real b (I a)
  rw [norm_I I hiso, real_inner_comm] at h
  constructor
  · intro heq
    have : ‖b - I a‖ ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  · rintro rfl
    rw [real_inner_self_eq_norm_sq, norm_I I hiso]; ring

/-- On the primitive orbit `b = I₊a` with `‖a‖ = ℓ_ap` the action is `ℓ_ap²`: `ħ = ℓ_ap²`. -/
theorem hbar_eq_area (I : E →ₗ[ℝ] E) (hiso : ∀ x y, ⟪I x, I y⟫ = ⟪x, y⟫) (a : E) (ℓ : ℝ)
    (ha : ‖a‖ = ℓ) : (‖a‖ ^ 2 + ‖I a‖ ^ 2) / 2 = ℓ ^ 2 ∧ ⟪I a, I a⟫ = ℓ ^ 2 := by
  rw [norm_I I hiso, ha, real_inner_self_eq_norm_sq, norm_I I hiso, ha]
  constructor <;> ring

/-- The canonical action of `q(θ) = a cos θ + b sin θ`: `(1/2π) ∮ ‖q'‖² dθ = (‖a‖² + ‖b‖²)/2`. -/
theorem canonical_action (a b : E) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ‖(-sin θ) • a + cos θ • b‖ ^ 2 =
      (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have hpt : ∀ θ : ℝ, ‖(-sin θ) • a + cos θ • b‖ ^ 2 =
      sin θ ^ 2 * ‖a‖ ^ 2 + cos θ ^ 2 * ‖b‖ ^ 2 - 2 * ⟪a, b⟫ * (sin θ * cos θ) := by
    intro θ
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    simp; ring
  simp only [hpt]
  have i1 : IntervalIntegrable (fun θ : ℝ => sin θ ^ 2 * ‖a‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ : ℝ => sin θ ^ 2 * ‖a‖ ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => cos θ ^ 2 * ‖b‖ ^ 2) MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ : ℝ => cos θ ^ 2 * ‖b‖ ^ 2).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ : ℝ => 2 * ⟪a, b⟫ * (sin θ * cos θ))
      MeasureTheory.volume 0 (2 * π) :=
    (by fun_prop : Continuous fun θ : ℝ => 2 * ⟪a, b⟫ * (sin θ * cos θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_sin_sq, integral_cos_sq, integral_sin_mul_cos₁]
  simp [sin_two_pi, cos_two_pi]
  field_simp

/-! ## Metrological covariance -/

theorem action_ratio_covariant (lam h ℓ S : ℝ) (hl : lam ≠ 0) :
    (lam ^ 2 * h) / (lam ^ 2 * ℓ ^ 2) = h / ℓ ^ 2 ∧ (lam ^ 2 * S) / (lam ^ 2 * h) = S / h := by
  have h2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hl
  exact ⟨mul_div_mul_left _ _ h2, mul_div_mul_left _ _ h2⟩

end QEG.PaperIII
