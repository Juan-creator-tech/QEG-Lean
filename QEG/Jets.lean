module

public import QEG.Readings

@[expose] public section

/-!
# QEG, Paper I: the jet transformation laws from the chain rule

`Naturality.transformJet` and `Readings.transformVJet` were written as formulas. Here they are
*derived*: take an actual metric field `g` (resp. increment field `v`), differentiable at `x₀`,
and the second-order change of chart `φ(y) = x₀ + A y + ½ B(y,y)`. The Jacobian of `φ` is
computed as a directional derivative, the field is pulled back with it, and its 1-jet at
`y = 0` is computed by the chain and product rules. The result is exactly the formula.

* `jac_chart_line`: the Jacobian of the chart along the `c`-line is `A + t B(·,·,c)`.
* `pullback_jet`: the jet of `φ^* g` at `0` is `transformJet A B J`.
-/

namespace QEG.Jets

open QEG.Naturality Filter Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate vector. -/
noncomputable def e (k : ι) : ι → ℝ := Pi.single k 1

/-- The second-order chart `φ(y) = x₀ + A y + ½ B(y,y)`. -/
noncomputable def chart (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  fun σ => x0 σ + ∑ μ, A σ μ * y μ + (1 / 2) * ∑ μ, ∑ ν, B σ μ ν * y μ * y ν

/-- The Jacobian, column by column, as directional derivatives. -/
noncomputable def jac (φ : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) : Matrix ι ι ℝ :=
  fun σ k => deriv (fun s : ℝ => φ (y + s • e k) σ) 0

theorem sum_e (v : ι → ℝ) : v = ∑ p, v p • e p := by
  ext i; simp [e, Pi.single_apply]

theorem chart_plane (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (c k : ι) (t s : ℝ) (σ : ι) :
    chart x0 A B (t • e c + s • e k) σ = x0 σ + t * A σ c + s * A σ k +
      (1 / 2) * (t ^ 2 * B σ c c + 2 * t * s * B σ k c + s ^ 2 * B σ k k) := by
  simp only [chart, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, mul_add, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hB σ c k]; ring

theorem chart_line (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (c : ι) (t : ℝ) (σ : ι) :
    chart x0 A B (t • e c) σ = x0 σ + t * A σ c + (1 / 2) * (t ^ 2 * B σ c c) := by
  have := chart_plane x0 A B hB c c t 0 σ
  simp only [zero_smul, add_zero, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at this
  rw [this]

/-- A quadratic in `s` has derivative `b` at `0`. -/
theorem hasDerivAt_quad (a b c : ℝ) :
    HasDerivAt (fun s : ℝ => a + s * b + s ^ 2 * c) b 0 := by
  have h1 : HasDerivAt (fun s : ℝ => s * b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * c) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  convert ((hasDerivAt_const (0 : ℝ) a).add h1).add h2 using 1; ring

/-- **The Jacobian of the chart along the `c`-line.** -/
theorem jac_chart_line (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (c : ι) (t : ℝ) (σ k : ι) :
    jac (chart x0 A B) (t • e c) σ k = A σ k + t * B σ k c := by
  unfold jac
  have hf : (fun s : ℝ => chart x0 A B (t • e c + s • e k) σ) = fun s =>
      (x0 σ + t * A σ c + 1 / 2 * (t ^ 2 * B σ c c)) + s * (A σ k + t * B σ k c) +
        s ^ 2 * (1 / 2 * B σ k k) := by
    funext s; rw [chart_plane x0 A B hB]; ring
  rw [hf]; exact (hasDerivAt_quad _ _ _).deriv

theorem jac_chart_zero (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) : jac (chart x0 A B) 0 = A := by
  ext σ k; have := jac_chart_line x0 A B hB k 0 σ k
  simpa using this

theorem chart_zero (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ) : chart x0 A B 0 = x0 := by
  ext σ; simp [chart]

/-- The chart's curve along the `c`-line has velocity `A e_c` at `0`. -/
theorem curve_deriv (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (c : ι) :
    HasDerivAt (fun t : ℝ => chart x0 A B (t • e c)) (fun σ => A σ c) 0 := by
  rw [hasDerivAt_pi]; intro σ
  have hf : (fun t : ℝ => chart x0 A B (t • e c) σ) = fun t =>
      x0 σ + t * A σ c + t ^ 2 * (1 / 2 * B σ c c) := by
    funext t; rw [chart_line x0 A B hB]; ring
  rw [hf]; exact hasDerivAt_quad _ _ _

/-- The pull-back of a metric field by a chart, with the Jacobian computed above. -/
noncomputable def pullback (φ : (ι → ℝ) → ι → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ) (y : ι → ℝ) :
    Matrix ι ι ℝ :=
  (jac φ y).transpose * g (φ y) * jac φ y

/-- **The jet law of the metric, derived.** For a metric field `g` with first derivatives
`L a b` at `x₀`, the 1-jet of `φ^* g` at `0` is `transformJet A B J`, where
`J = (g x₀, ∂_p g_{ab})`. -/
theorem pullback_jet (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (g : (ι → ℝ) → Matrix ι ι ℝ)
    (L : ι → ι → (ι → ℝ) →L[ℝ] ℝ) (hg : ∀ a b, HasFDerivAt (fun x => g x a b) (L a b) x0) :
    let J : Jet ι := ⟨g x0, fun p a b => L a b (e p)⟩
    pullback (chart x0 A B) g 0 = (transformJet A B J).g ∧
    ∀ c k a, HasDerivAt (fun t : ℝ => pullback (chart x0 A B) g (t • e c) k a)
      ((transformJet A B J).dg c k a) 0 := by
  intro J
  refine ⟨?_, fun c k a => ?_⟩
  · simp only [pullback, transformJet, jac_chart_zero x0 A B hB, chart_zero, J]
  · -- the metric along the curve
    have hG : ∀ d f, HasDerivAt (fun t : ℝ => g (chart x0 A B (t • e c)) d f)
        (∑ p, A p c * L d f (e p)) 0 := by
      intro d f
      have h0 : HasFDerivAt (fun x => g x d f) (L d f) (chart x0 A B ((0 : ℝ) • e c)) := by
        rw [zero_smul, chart_zero]; exact hg d f
      have := h0.comp_hasDerivAt (0 : ℝ) (curve_deriv x0 A B hB c)
      have hv : (L d f) (fun σ => A σ c) = ∑ p, A p c * L d f (e p) := by
        conv_lhs => rw [sum_e (fun σ => A σ c)]
        simp [map_sum, map_smul]
      rw [hv] at this; exact this
    -- Jacobian entries along the curve
    have hJ : ∀ d m, HasDerivAt (fun t : ℝ => A d m + t * B d m c) (B d m c) 0 := by
      intro d m; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B d m c)).const_add (A d m)
    have hfun : (fun t : ℝ => pullback (chart x0 A B) g (t • e c) k a) = fun t =>
        ∑ f, ∑ d, (A d k + t * B d k c) * g (chart x0 A B (t • e c)) d f *
          (A f a + t * B f a c) := by
      funext t
      simp only [pullback, Matrix.mul_apply, Matrix.transpose_apply, jac_chart_line x0 A B hB,
        Finset.sum_mul]
    rw [hfun]
    have hsum : HasDerivAt (fun t : ℝ => ∑ f, ∑ d, (A d k + t * B d k c) *
        g (chart x0 A B (t • e c)) d f * (A f a + t * B f a c)) _ 0 :=
      HasDerivAt.fun_sum (fun f _ => HasDerivAt.fun_sum (fun d _ => ((hJ d k).fun_mul (hG d f)).fun_mul (hJ f a)))
    refine hsum.congr_deriv ?_
    simp only [zero_mul, add_zero, zero_smul, chart_zero, transformJet, J]
    have T1 : (∑ p, ∑ d, ∑ f, A p c * A d k * A f a * L d f (e p)) =
        ∑ d, ∑ f, A d k * (∑ p, A p c * L d f (e p)) * A f a := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun p _ => by ring
    rw [T1, Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring

/-! ## The increment field -/

theorem differentiable_det1 {M : ℝ → Matrix ι ι ℝ} (hM : ∀ a b, Differentiable ℝ (fun t => M t a b)) :
    Differentiable ℝ (fun t => (M t).det) := by
  simp only [Matrix.det_apply]
  apply Differentiable.fun_sum; intro σ _
  apply Differentiable.const_smul
  intro y
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (fun i _ => (hM _ _ y).hasFDerivAt)).differentiableAt

theorem differentiableAt_inv_entry1 {M : ℝ → Matrix ι ι ℝ}
    (hM : ∀ a b, Differentiable ℝ (fun t => M t a b)) (h0 : (M 0).det ≠ 0) (ρ σ : ι) :
    DifferentiableAt ℝ (fun t => (M t)⁻¹ ρ σ) 0 := by
  have e1 : (fun t => (M t)⁻¹ ρ σ) = fun t => ((M t).det)⁻¹ * (M t).adjugate ρ σ := by
    funext t
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  have hadj : Differentiable ℝ (fun t => (M t).adjugate ρ σ) := by
    have ha : (fun t => (M t).adjugate ρ σ) = fun t => ((M t).updateRow σ (Pi.single ρ 1)).det :=
      funext fun t => Matrix.adjugate_apply _ _ _
    rw [ha]
    apply differentiable_det1 (M := fun t => (M t).updateRow σ (Pi.single ρ 1))
    intro a b
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiable_const _
    · exact hM a b
  rw [e1]
  exact (((differentiable_det1 hM) 0).inv h0).mul (hadj 0)

/-- The pull-back of an increment field: `v'(y) = (Dφ(y))⁻¹ v(φ(y))`. -/
noncomputable def vpull (φ : (ι → ℝ) → ι → ℝ) (v : (ι → ℝ) → ι → ℝ) (y : ι → ℝ) : ι → ℝ :=
  (jac φ y)⁻¹ *ᵥ v (φ y)

/-- **The jet law of an increment field, derived.** -/
theorem vpull_jet (x0 : ι → ℝ) (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) (B : ι → ι → ι → ℝ)
    (hB : ∀ σ μ ν, B σ μ ν = B σ ν μ) (v : (ι → ℝ) → ι → ℝ)
    (Lv : ι → (ι → ℝ) →L[ℝ] ℝ) (hv : ∀ σ, HasFDerivAt (fun x => v x σ) (Lv σ) x0) :
    let w : QEG.Readings.VJet ι := ⟨v x0, fun α σ => Lv σ (e α)⟩
    vpull (chart x0 A B) v 0 = (QEG.Readings.transformVJet A B w).v ∧
    ∀ c ρ, HasDerivAt (fun t : ℝ => vpull (chart x0 A B) v (t • e c) ρ)
      ((QEG.Readings.transformVJet A B w).dv c ρ) 0 := by
  intro w
  refine ⟨by simp only [vpull, jac_chart_zero x0 A B hB, chart_zero, QEG.Readings.transformVJet, w],
    fun c ρ => ?_⟩
  set Mc : Matrix ι ι ℝ := fun σ k => B σ k c with hMc
  set M : ℝ → Matrix ι ι ℝ := fun t => A + t • Mc with hMdef
  have hjac : ∀ t : ℝ, jac (chart x0 A B) (t • e c) = M t := by
    intro t; ext σ k; rw [jac_chart_line x0 A B hB]; rfl
  set u : ℝ → ι → ℝ := fun t => v (chart x0 A B (t • e c)) with hu
  set W : ℝ → ι → ℝ := fun t => (M t)⁻¹ *ᵥ u t with hW
  have hfun : (fun t : ℝ => vpull (chart x0 A B) v (t • e c) ρ) = fun t => W t ρ := by
    funext t; simp only [vpull, hjac, hW, hu]
  rw [hfun]
  -- derivatives of the data
  have hMd : ∀ a b, Differentiable ℝ (fun t => M t a b) := by
    intro a b; simp only [hMdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hM0 : M 0 = A := by simp [hMdef]
  have hu' : ∀ σ, HasDerivAt (fun t => u t σ) (∑ p, A p c * Lv σ (e p)) 0 := by
    intro σ
    have h0 : HasFDerivAt (fun x => v x σ) (Lv σ) (chart x0 A B ((0 : ℝ) • e c)) := by
      rw [zero_smul, chart_zero]; exact hv σ
    have := h0.comp_hasDerivAt (0 : ℝ) (curve_deriv x0 A B hB c)
    have hval : (Lv σ) (fun σ' => A σ' c) = ∑ p, A p c * Lv σ (e p) := by
      conv_lhs => rw [sum_e (fun σ' => A σ' c)]
      simp [map_sum, map_smul]
    rw [hval] at this; exact this
  have hWd : ∀ k, DifferentiableAt ℝ (fun t => W t k) 0 := by
    intro k
    simp only [hW, Matrix.mulVec, dotProduct]
    apply DifferentiableAt.fun_sum; intro σ _
    exact (differentiableAt_inv_entry1 hMd (by rw [hM0]; exact hA) k σ).mul
      (hu' σ).differentiableAt
  set d : ι → ℝ := fun k => deriv (fun t => W t k) 0 with hd
  have hWD : ∀ k, HasDerivAt (fun t => W t k) (d k) 0 := fun k => (hWd k).hasDerivAt
  -- M t W t = u t near 0
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (M t).det ≠ 0 :=
    ((differentiable_det1 hMd) 0).continuousAt.eventually_ne (by rw [hM0]; exact hA)
  have hid : ∀ σ, HasDerivAt (fun t => ∑ k, M t σ k * W t k)
      (∑ k, (Mc σ k * W 0 k + M 0 σ k * d k)) 0 := by
    intro σ
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hm : HasDerivAt (fun t => M t σ k) (Mc σ k) 0 := by
      simp only [hMdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Mc σ k)).const_add (A σ k)
    exact hm.fun_mul (hWD k)
  have heq : ∀ σ, ∑ k, (Mc σ k * W 0 k + M 0 σ k * d k) = ∑ p, A p c * Lv σ (e p) := by
    intro σ
    refine (hid σ).unique ((hu' σ).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with t ht
    have hunit : IsUnit (M t).det := isUnit_iff_ne_zero.mpr ht
    have : M t *ᵥ W t = u t := by
      simp only [hW, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have := congrFun this σ
    simpa [Matrix.mulVec, dotProduct] using this
  -- solve for d
  have hAd : A *ᵥ d = fun σ => ∑ p, A p c * Lv σ (e p) - ∑ k, Mc σ k * W 0 k := by
    ext σ
    have := heq σ
    rw [Finset.sum_add_distrib, hM0] at this
    simp only [Matrix.mulVec, dotProduct]
    linarith
  have hdsol : d = A⁻¹ *ᵥ (fun σ => ∑ p, A p c * Lv σ (e p) - ∑ k, Mc σ k * W 0 k) := by
    rw [← hAd, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA), Matrix.one_mulVec]
  have hW0 : W 0 = A⁻¹ *ᵥ v x0 := by
    simp only [hW, hu, hM0, zero_smul, chart_zero]
  refine (hWD ρ).congr_deriv ?_
  rw [hdsol, hW0]
  simp only [QEG.Readings.transformVJet, w, Matrix.mulVec, dotProduct, hMc, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => by ring
  · refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun l _ => by ring

end QEG.Jets
