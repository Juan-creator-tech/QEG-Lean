module

public import Mathlib

/-!
# Paper III, §6: the primitive residue chain and the primitive return

* `ordered_index_coefficient` (Lemma 6.1): for an antisymmetric `f`, `½ Σ_{μν} η_μ η_ν f_{μν}²` is
  the sum over the independent components `μ < ν`, so the factor `1/4` of the action is the
  ordered-index coefficient.
* `stationary_iff` (Lemma 6.1, Cor. 6.2): the quadratic action `-(c/2)‖F a‖² + ⟪j, a⟫` has
  directional derivative `⟪j, v⟫ - c ⟪F a, F v⟫`; it is stationary iff `c F*F a = j`, i.e.
  `F*F a = c⁻¹ j` with unit coefficient on the normalized operator.
* `cross_term_vanishes` (Thm. 6.3): a cross term invariant under the relative phase of the two
  unglued legs vanishes.
* `complex_line_projector`, `gluing_complex_line` (Cor. 6.5): the complex line of a unit `w`, as a
  real plane, is spanned by the orthonormal pair `w`, `i w`; a linear gluing that gives `I/4` on
  both real lines gives `I/2` on the complex line.
* `conservative_capacity`, `amplitude_square`, `residue_identities` (Thm. 6.17, Prop. 6.32):
  `Y₀ = N_g N_Δ N_C⁻¹ = 5/(192π²)`, `α_prim² = N_g² N_Δ² N_C⁻¹`, `α_prim = K_Z Y₀`,
  `16π K_Z α_prim = 1` with `K_Z = √N_C`.
* `faithful_character_iff` (Thm. 6.18): the character `z ↦ zⁿ` of the circle is faithful exactly
  for `n = ±1`.
* `return_clock` (Cor. 6.21): `τ_u = ℓ_ap/c` has `c τ_u = ℓ_ap` and frequency `c/ℓ_ap`.
* `gram_normalized_isometry` (Lemma 6.24): the Gram-normalized reconstruction of a retained line is
  an isometry.
* `schur_excursion` (Lemma 6.25): the Schur self-energy on a unit retained datum is the Gram
  `⟪ι, G ι⟫` of the injection `ι = Q H b`.
* `cayley_return_properties` (Thm. 6.27): `f(z) = (1 - z)/(1 + z)` has `f(0) = 1`,
  `f(-z) = f(z)⁻¹`, `0 < f(z) ≤ 1` on `[0, 1)` and derivative `-2/(1+z)²`, so `f'(0) = -2`.
* `no_scale_free_weight` (Prop. 6.10): no power `r^{2-p}` is integrable on `(0, ∞)`, so a
  scale-free localized source needs a boundary.
-/

@[expose] public section

open Real MeasureTheory Set

namespace QEG.PaperIII

/-! ## Maxwell coefficient and Euler–Lagrange operator -/

theorem ordered_index_coefficient (η : Fin 4 → ℝ) (f : Fin 4 → Fin 4 → ℝ)
    (hf : ∀ μ ν, f ν μ = -f μ ν) :
    (1 / 2 : ℝ) * ∑ μ, ∑ ν, η μ * η ν * f μ ν ^ 2 =
      ∑ μ, ∑ ν, if μ < ν then η μ * η ν * f μ ν ^ 2 else 0 := by
  have hd : ∀ μ, f μ μ = 0 := fun μ => by have := hf μ μ; linarith
  simp only [Fin.sum_univ_four]
  have h01 := hf 0 1; have h02 := hf 0 2; have h03 := hf 0 3
  have h12 := hf 1 2; have h13 := hf 1 3; have h23 := hf 2 3
  rw [h01, h02, h03, h12, h13, h23, hd 0, hd 1, hd 2, hd 3]
  simp
  ring

section EL

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Directional derivative of the quadratic action. -/
theorem action_variation (F : V →ₗ[ℝ] W) (c : ℝ) (j a v : V) :
    HasDerivAt (fun t : ℝ => -(c / 2) * ‖F (a + t • v)‖ ^ 2 + @inner ℝ V _ j (a + t • v))
      (@inner ℝ V _ j v - c * @inner ℝ W _ (F a) (F v)) 0 := by
  have hpt : (fun t : ℝ => -(c / 2) * ‖F (a + t • v)‖ ^ 2 + @inner ℝ V _ j (a + t • v)) =
      fun t => -(c / 2) * (‖F a‖ ^ 2 + 2 * t * @inner ℝ W _ (F a) (F v) + t ^ 2 * ‖F v‖ ^ 2) +
        (@inner ℝ V _ j a + t * @inner ℝ V _ j v) := by
    funext t
    rw [map_add, map_smul, norm_add_sq_real, inner_smul_right, norm_smul, inner_add_right,
      inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hpt]
  have h1 : HasDerivAt (fun t : ℝ => ‖F a‖ ^ 2 + 2 * t * @inner ℝ W _ (F a) (F v) +
      t ^ 2 * ‖F v‖ ^ 2) (2 * @inner ℝ W _ (F a) (F v) + 2 * 0 * ‖F v‖ ^ 2) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul (2 * @inner ℝ W _ (F a) (F v))).const_add
      (‖F a‖ ^ 2) |>.add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖F v‖ ^ 2))
    convert this using 1
    · funext t; simp; ring
    · simp
  have h2 : HasDerivAt (fun t : ℝ => @inner ℝ V _ j a + t * @inner ℝ V _ j v)
      (@inner ℝ V _ j v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (@inner ℝ V _ j v)).const_add
      (@inner ℝ V _ j a)
  convert (h1.const_mul (-(c / 2))).add h2 using 1
  ring

/-- Stationarity: `c F*F a = j`, equivalently `F*F a = c⁻¹ j`. -/
theorem stationary_iff (F : V →ₗ[ℝ] W) (c : ℝ) (hc : c ≠ 0) (j a : V) :
    (∀ v, @inner ℝ V _ j v - c * @inner ℝ W _ (F a) (F v) = 0) ↔
      c • (LinearMap.adjoint F ∘ₗ F) a = j ∧
      (LinearMap.adjoint F ∘ₗ F) a = c⁻¹ • j := by
  have key : (∀ v, @inner ℝ V _ j v - c * @inner ℝ W _ (F a) (F v) = 0) ↔
      c • (LinearMap.adjoint F ∘ₗ F) a = j := by
    constructor
    · intro h
      apply ext_inner_right ℝ
      intro v
      rw [inner_smul_left, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      simp only [conj_trivial]
      linarith [h v]
    · intro h v
      rw [← h, inner_smul_left, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      simp
  rw [key]
  constructor
  · intro h; refine ⟨h, ?_⟩; rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · exact fun h => h.1

end EL

/-! ## Closed-cell boundary pair -/

theorem cross_term_vanishes (c : ℂ) (h : ∀ θ : ℝ, c * Complex.exp (θ * Complex.I) = c) :
    c = 0 := by
  have := h π
  rw [Complex.exp_pi_mul_I] at this
  have : 2 * c = 0 := by linear_combination -this
  simpa using this

section ComplexLine

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- `w` and `i w` are a real orthonormal pair spanning the complex line of a unit `w`. -/
theorem complex_line_projector (w : W) (hw : ‖w‖ = 1) :
    ‖Complex.I • w‖ = 1 ∧ (@inner ℂ W _ w (Complex.I • w)).re = 0 ∧
      ∀ z : ℂ, z • w = z.re • w + z.im • (Complex.I • w) := by
  refine ⟨by rw [norm_smul]; simp [hw], ?_, ?_⟩
  · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hw]; simp
  · intro z
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp

end ComplexLine

/-- A linear gluing with value `I/4` on both real lines gives `I/2` on the complex line. -/
theorem gluing_complex_line {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] (Γ : A →ₗ[ℝ] B) (Pw Piw : A) (Id : B)
    (h1 : Γ Pw = (1 / 4 : ℝ) • Id) (h2 : Γ Piw = (1 / 4 : ℝ) • Id) :
    Γ (Pw + Piw) = (1 / 2 : ℝ) • Id := by
  rw [map_add, h1, h2, ← add_smul]; norm_num

/-! ## Residue composites -/

theorem conservative_capacity :
    (1 / 4 : ℝ) * (1 / (4 * π)) * ((3 / 5) * (4 * π))⁻¹ = 5 / (192 * π ^ 2) := by
  have : π ≠ 0 := pi_ne_zero
  field_simp; ring

theorem amplitude_square (Ng ND NC : ℝ) (hC : 0 < NC) :
    (Ng * ND * (Real.sqrt NC)⁻¹) ^ 2 = Ng ^ 2 * ND ^ 2 * NC⁻¹ := by
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hC.le]

/-- `α_prim = K_Z Y₀` and `16π K_Z α_prim = 1`, with `K_Z = √N_C`. -/
theorem residue_identities :
    let NC : ℝ := (3 / 5) * (4 * π)
    let KZ := Real.sqrt NC
    let Y0 := (1 / 4) * (1 / (4 * π)) * NC⁻¹
    let α := (1 / 4) * (1 / (4 * π)) * KZ⁻¹
    α = KZ * Y0 ∧ 16 * π * KZ * α = 1 := by
  intro NC KZ Y0 α
  have hNC : 0 < NC := by positivity
  have hK : KZ ≠ 0 := (Real.sqrt_pos.mpr hNC).ne'
  have hKK : KZ * KZ = NC := Real.mul_self_sqrt hNC.le
  have hπ : π ≠ 0 := pi_ne_zero
  constructor
  · simp only [α, Y0]
    rw [← hKK]; field_simp
  · simp only [α]; field_simp; norm_num

/-! ## The primitive charge lattice -/

/-- The character `z ↦ zⁿ` of the circle is faithful exactly for `n = ±1`. -/
theorem faithful_character_iff (n : ℤ) :
    Function.Injective (fun z : Circle => z ^ n) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro hinj
    by_contra hn
    simp only [not_or] at hn
    by_cases h0 : n = 0
    · subst h0
      have : Circle.exp π = 1 := hinj (by simp)
      rw [Circle.exp_eq_one] at this
      obtain ⟨m, hm⟩ := this
      have : (1 : ℝ) = 2 * m := by
        have := pi_pos; field_simp at hm; nlinarith
      have h2 : (2 : ℤ) * m = 1 := by exact_mod_cast this.symm
      omega
    · have hz : (Circle.exp (2 * π / n)) ^ n = (1 : Circle) ^ n := by
        rw [← Circle.exp_zsmul, zsmul_eq_mul, one_zpow]
        have : (n : ℝ) * (2 * π / n) = 2 * π := by field_simp
        rw [this, Circle.exp_two_pi]
      have := hinj hz
      rw [Circle.exp_eq_one] at this
      obtain ⟨m, hm⟩ := this
      have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast h0
      have : (1 : ℝ) = m * n := by
        have := pi_pos; field_simp at hm; nlinarith
      have h2 : m * n = 1 := by exact_mod_cast this.symm
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' h2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact hn.1 h
      · exact hn.2 h
  · rintro (rfl | rfl)
    · intro a b h; simpa using h
    · intro a b h; simpa using h

/-! ## The return clock -/

theorem return_clock (ℓ c : ℝ) (hc : c ≠ 0) (hℓ : ℓ ≠ 0) :
    c * (ℓ / c) = ℓ ∧ (ℓ / c)⁻¹ = c / ℓ := by
  constructor
  · field_simp
  · rw [inv_div]

/-! ## Gram-normalized residue and Schur excursion -/

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "⟪" x ", " y "⟫" => @inner ℝ H _ x y

/-- The Gram-normalized reconstruction `t ↦ t r/‖r‖` of a retained line is an isometry. -/
theorem gram_normalized_isometry (r : H) (hr : r ≠ 0) (t : ℝ) : ‖(t / ‖r‖) • r‖ = |t| := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_norm, div_mul_cancel₀ _ hn]

/-- The Schur self-energy on a unit retained datum is the Gram of the injection `ι = QHb`. -/
theorem schur_excursion (Hs Q G : H →ₗ[ℝ] H) (hH : ∀ x y, ⟪Hs x, y⟫ = ⟪x, Hs y⟫)
    (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (b : H) :
    ⟪b, Hs (Q (G (Q (Hs b))))⟫ = ⟪Q (Hs b), G (Q (Hs b))⟫ := by
  rw [← hH, ← hQ]

/-- With `G` positive the excursion is nonnegative. -/
theorem schur_excursion_nonneg (Hs Q G : H →ₗ[ℝ] H) (hH : ∀ x y, ⟪Hs x, y⟫ = ⟪x, Hs y⟫)
    (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hG : ∀ x, 0 ≤ ⟪x, G x⟫) (b : H) :
    0 ≤ ⟪b, Hs (Q (G (Q (Hs b))))⟫ := by
  rw [schur_excursion Hs Q G hH hQ]; exact hG _

end Hilbert

/-! ## The primitive passive reciprocal return -/

theorem cayley_return_properties :
    (fun z : ℝ => (1 - z) / (1 + z)) 0 = 1 ∧
    (∀ z : ℝ, z ≠ 1 → z ≠ -1 → (1 - (-z)) / (1 + (-z)) = ((1 - z) / (1 + z))⁻¹) ∧
    (∀ z : ℝ, 0 ≤ z → z < 1 → 0 < (1 - z) / (1 + z) ∧ (1 - z) / (1 + z) ≤ 1) ∧
    (∀ z : ℝ, z ≠ -1 → HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2 / (1 + z) ^ 2) z) ∧
    HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2) 0 := by
  have hd : ∀ z : ℝ, z ≠ -1 → HasDerivAt (fun x : ℝ => (1 - x) / (1 + x)) (-2 / (1 + z) ^ 2) z := by
    intro z hz
    have h1 : (1 + z) ≠ 0 := fun h => hz (by linarith)
    have := ((hasDerivAt_id' z).const_sub (1 : ℝ)).div ((hasDerivAt_id' z).const_add (1 : ℝ)) h1
    convert this using 1
    ring
  refine ⟨by norm_num, ?_, ?_, hd, ?_⟩
  · intro z h1 h2
    have a : (1 + z) ≠ 0 := fun h => h2 (by linarith)
    have b : (1 - z) ≠ 0 := fun h => h1 (by linarith)
    rw [inv_div]; ring_nf
  · intro z h0 h1
    refine ⟨div_pos (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · simpa using hd 0 (by norm_num)

/-! ## One boundary for a localized scale-free source -/

/-- No scale-free radial power has finite total weight on `(0, ∞)`. -/
theorem no_scale_free_weight (p : ℝ) :
    ¬ IntegrableOn (fun r : ℝ => r ^ (2 - p)) (Ioi 0) := by
  intro h
  have h1 : IntegrableOn (fun r : ℝ => r ^ (2 - p)) (Ioi 1) :=
    h.mono_set (Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn (fun r : ℝ => r ^ (2 - p)) (Ioo 0 1) := h.mono_set Ioo_subset_Ioi_self
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at h1
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at h2
  linarith

end QEG.PaperIII
