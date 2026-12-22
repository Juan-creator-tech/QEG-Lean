module

public import QEG.PaperI.Degrees
public import QEG.PaperI.Normalization

/-!
# Paper I, Lemma «Propagation of the primitive mechanical degree»: the modal degrees, computed

For a modal coordinate `q(t)` the carrier dilation acts by `(σ_λ q)(t) = λ q(t/λ)` (degree one for
`q` and `t`). The three terms of the modal action `∫ (½ m q̇² − ½ K q² + J q) dt` scale by `λ`,
`λ³` and `λ²` (`kinetic_scaling`, `potential_scaling`, `source_scaling`, by change of variables).
If the action is homogeneous of degree `p_S` with coefficients of degrees `p_m, p_K, p_J`, the three
terms separate (reversal `q ↦ −q` and time rescaling `q ↦ q(2·)` of a nonzero bump), and
`p_m + 1 = p_K + 3 = p_J + 2 = p_S`; with `p_S = D − 2` this is the degree table.
-/

@[expose] public section

namespace QEG.PaperI

open MeasureTheory

/-- The dilated modal coordinate. -/
noncomputable def dil (lam : ℝ) (q : ℝ → ℝ) : ℝ → ℝ := fun t => lam * q (lam⁻¹ * t)

theorem deriv_dil {q : ℝ → ℝ} (hq : Differentiable ℝ q) {lam : ℝ} (hl : 0 < lam) (t : ℝ) :
    deriv (dil lam q) t = deriv q (lam⁻¹ * t) := by
  have h1 : HasDerivAt (fun t => lam⁻¹ * t) lam⁻¹ t := by
    simpa using (hasDerivAt_id t).const_mul lam⁻¹
  have h : HasDerivAt (dil lam q) (lam * (deriv q (lam⁻¹ * t) * lam⁻¹)) t :=
    ((hq (lam⁻¹ * t)).hasDerivAt.comp t h1).const_mul lam
  rw [h.deriv]; field_simp

theorem integral_comp_inv_mul (f : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    ∫ t, f (lam⁻¹ * t) = lam * ∫ t, f t := by
  have := Measure.integral_comp_smul (μ := volume) f lam⁻¹
  simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, abs_of_pos hl] at this
  exact this

theorem kinetic_scaling {q : ℝ → ℝ} (hq : Differentiable ℝ q) {lam : ℝ} (hl : 0 < lam) :
    ∫ t, deriv (dil lam q) t ^ 2 = lam * ∫ t, deriv q t ^ 2 := by
  simp_rw [deriv_dil hq hl]
  exact integral_comp_inv_mul (fun t => deriv q t ^ 2) hl

theorem potential_scaling (q : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    ∫ t, dil lam q t ^ 2 = lam ^ 3 * ∫ t, q t ^ 2 := by
  simp only [dil, mul_pow]
  rw [integral_const_mul, integral_comp_inv_mul (fun t => q t ^ 2) hl]; ring

theorem source_scaling (q : ℝ → ℝ) {lam : ℝ} (hl : 0 < lam) :
    ∫ t, dil lam q t = lam ^ 2 * ∫ t, q t := by
  simp only [dil]
  rw [integral_const_mul, integral_comp_inv_mul q hl]; ring

/-- The modal action `∫ (½ m q̇² − ½ K q² + J q) dt`, by its three terms. -/
noncomputable def modalAction (m K J : ℝ) (q : ℝ → ℝ) : ℝ :=
  m / 2 * (∫ t, deriv q t ^ 2) - K / 2 * (∫ t, q t ^ 2) + J * ∫ t, q t

/-- **The modal degrees, computed.** If for every smooth compactly supported `q` and every `λ > 0`
the action with coefficients of degrees `p_m, p_K, p_J` on `σ_λ q` is `λ^{p_S}` times the action
on `q` (and `m, K, J ≠ 0`), then `p_m + 1 = p_K + 3 = p_J + 2 = p_S`. -/
theorem modal_degree_equations (m K J : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) (hJ : J ≠ 0)
    (pm pK pJ pS : ℤ)
    (hhom : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        modalAction (lam ^ pm * m) (lam ^ pK * K) (lam ^ pJ * J) (dil lam q) =
          lam ^ pS * modalAction m K J q) :
    pm + 1 = pS ∧ pK + 3 = pS ∧ pJ + 2 = pS := by
  -- reduce to `a I₁ + b I₂ + c I₃ = 0`
  set I1 : (ℝ → ℝ) → ℝ := fun q => ∫ t, deriv q t ^ 2
  set I2 : (ℝ → ℝ) → ℝ := fun q => ∫ t, q t ^ 2
  set I3 : (ℝ → ℝ) → ℝ := fun q => ∫ t, q t
  have hlin : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        ((lam ^ pm * lam - lam ^ pS) * (m / 2)) * I1 q
          - ((lam ^ pK * lam ^ 3 - lam ^ pS) * (K / 2)) * I2 q
          + ((lam ^ pJ * lam ^ 2 - lam ^ pS) * J) * I3 q = 0 := by
    intro q hq hcs lam hl
    have h := hhom q hq hcs lam hl
    simp only [modalAction] at h
    rw [kinetic_scaling (hq.differentiable (by simp)) hl, potential_scaling q hl,
      source_scaling q hl] at h
    simp only [I1, I2, I3]
    linear_combination h
  -- a nonnegative bump with nonzero integrals
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set φ : ℝ → ℝ := ⇑f
  have hφs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := f.contDiff
  have hφc : HasCompactSupport φ := f.hasCompactSupport
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hφ0 : φ 0 = 1 := f.one_of_mem_closedBall (by simp [f.rIn_pos.le])
  have hφcont : Continuous φ := f.continuous
  have hI3 : I3 φ ≠ 0 := (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (f := φ) (x := 0) hφcont hφc (fun x => f.nonneg) (by rw [hφ0]; norm_num)).ne'
  have hI2 : I2 φ ≠ 0 := (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (f := fun x => φ x ^ 2) (x := 0) (hφcont.pow 2)
    (hφc.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
    (fun x => sq_nonneg _) (by show φ 0 ^ 2 ≠ 0; rw [hφ0]; norm_num)).ne'
  have hI1 : I1 φ ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, deriv φ x ≠ 0 := by
      by_contra h; push Not at h
      have h03 := is_const_of_deriv_eq_zero hφd h 0 3
      have h3 : φ 3 = 0 := f.zero_of_le_dist (by simp; norm_num)
      rw [hφ0, h3] at h03; norm_num at h03
    have hdc : Continuous (deriv φ) := hφs.continuous_deriv (by simp)
    exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (f := fun x => deriv φ x ^ 2) (x := x) (hdc.pow 2)
      (hφc.deriv.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
      (fun x => sq_nonneg _) (pow_ne_zero 2 hx)).ne'
  -- the negated bump and the time-rescaled bump
  have hneg1 : I1 (-φ) = I1 φ := by simp [I1, deriv.neg']
  have hneg2 : I2 (-φ) = I2 φ := by simp [I2]
  have hneg3 : I3 (-φ) = -I3 φ := by simp [I3, integral_neg]
  set ψ : ℝ → ℝ := fun t => φ (2 * t)
  have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hφs.comp (contDiff_const.mul contDiff_id)
  have hψc : HasCompactSupport ψ := by
    have := hφc.comp_homeomorph (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero)
    exact this
  have hψ1 : I1 ψ = 2 * I1 φ := by
    have hd : ∀ t, deriv ψ t = 2 * deriv φ (2 * t) := fun t => by
      have := ((hφd (2 * t)).hasDerivAt.comp t ((hasDerivAt_id t).const_mul 2))
      simpa [ψ, Function.comp_def, mul_comm] using this.deriv
    simp only [I1, hd, mul_pow]
    rw [integral_const_mul]
    have := integral_comp_inv_mul (fun t => deriv φ t ^ 2) (show (0 : ℝ) < 2⁻¹ by norm_num)
    simp only [inv_inv] at this
    rw [this]; ring
  have hψ2 : I2 ψ = 2⁻¹ * I2 φ := by
    have := integral_comp_inv_mul (fun t => φ t ^ 2) (show (0 : ℝ) < 2⁻¹ by norm_num)
    simp only [inv_inv] at this
    simp only [I2, ψ]; rw [this]
  -- separate the terms at `λ`
  have key : ∀ lam : ℝ, 0 < lam →
      lam ^ pm * lam = lam ^ pS ∧ lam ^ pK * lam ^ 3 = lam ^ pS ∧ lam ^ pJ * lam ^ 2 = lam ^ pS := by
    intro lam hl
    have e1 := hlin φ hφs hφc lam hl
    have e2 := hlin (-φ) hφs.neg hφc.neg lam hl
    rw [hneg1, hneg2, hneg3] at e2
    have e3 := hlin ψ hψs hψc lam hl
    rw [hψ1, hψ2] at e3
    set a := (lam ^ pm * lam - lam ^ pS) * (m / 2)
    set b := (lam ^ pK * lam ^ 3 - lam ^ pS) * (K / 2)
    set c := (lam ^ pJ * lam ^ 2 - lam ^ pS) * J
    have hc : c * I3 φ = 0 := by linear_combination (e1 - e2) / 2
    have hc0 : c = 0 := (mul_eq_zero.mp hc).resolve_right hI3
    rw [hc0, zero_mul, add_zero] at e3
    rw [hc0, zero_mul, add_zero] at e1
    have ha : a * I1 φ = 0 := by linear_combination (2 * e3 - e1) / 3
    have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_right hI1
    have hb : b * I2 φ = 0 := by rw [ha0, zero_mul] at e1; linarith
    have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_right hI2
    refine ⟨?_, ?_, ?_⟩
    · have := (mul_eq_zero.mp ha0).resolve_right (div_ne_zero hm two_ne_zero); linarith
    · have := (mul_eq_zero.mp hb0).resolve_right (div_ne_zero hK two_ne_zero); linarith
    · have := (mul_eq_zero.mp hc0).resolve_right hJ; linarith
  obtain ⟨k1, k2, k3⟩ := key 2 two_pos
  have inj : ∀ a b : ℤ, (2 : ℝ) ^ a = 2 ^ b → a = b := fun a b h =>
    zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h
  refine ⟨inj _ _ ?_, inj _ _ ?_, inj _ _ ?_⟩
  · rw [zpow_add_one₀ two_ne_zero]; exact k1
  · rw [zpow_add₀ two_ne_zero, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]; exact k2
  · rw [zpow_add₀ two_ne_zero, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]; exact k3

/-- **The degree table** (Lemma «Propagation of the primitive mechanical degree»): with the action
of degree `D − 2` (Corollary «scale-free primitive Hessian», `scale_free_hessian`), the modal
coefficients have degrees `D − 3`, `D − 5`, `D − 4`; at `D = 4`: `deg m = 1`, `deg K = −1`,
`deg J = 0`, `deg S = 2`, `deg L = deg E = 1`. -/
theorem modal_degree_table (m K J : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) (hJ : J ≠ 0)
    (D pm pK pJ : ℤ)
    (hhom : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        modalAction (lam ^ pm * m) (lam ^ pK * K) (lam ^ pJ * J) (dil lam q) =
          lam ^ (D - 2) * modalAction m K J q) :
    pm = D - 3 ∧ pK = D - 5 ∧ pJ = D - 4 ∧
      (D = 4 → pm = 1 ∧ pK = -1 ∧ pJ = 0 ∧ D - 2 = 2 ∧ (D - 2) - 1 = 1 ∧ -pK = 1) := by
  obtain ⟨h1, h2, h3⟩ := modal_degree_equations m K J hm hK hJ pm pK pJ (D - 2) hhom
  exact modal_degrees D pm pK pJ h1 h2 h3

/-- **The degree table is realized**: with `p_m = 1`, `p_K = −1`, `p_J = 0` the modal action of the
dilated mode is `λ²` times the action (degree two of the action, `D = 4`). -/
theorem modal_action_dilation (m K J : ℝ) {q : ℝ → ℝ} (hq : Differentiable ℝ q) {lam : ℝ}
    (hl : 0 < lam) :
    modalAction (lam ^ (1 : ℤ) * m) (lam ^ (-1 : ℤ) * K) (lam ^ (0 : ℤ) * J) (dil lam q) =
      lam ^ ((4 : ℤ) - 2) * modalAction m K J q := by
  simp only [modalAction, kinetic_scaling hq hl, potential_scaling q hl, source_scaling q hl]
  simp only [zpow_one, zpow_neg, zpow_zero, show ((4 : ℤ) - 2) = 2 by norm_num, zpow_ofNat]
  field_simp

/-- The boost of rapidity `η` on the `(t, x)` plane. -/
noncomputable def boost2 (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η]

/-- **Naturality under the unmarked boosts forces equal temporal and spatial factors.** -/
theorem boost_naturality (lt ls : ℝ)
    (hnat : ∀ η, Matrix.diagonal ![lt, ls] * boost2 η = boost2 η * Matrix.diagonal ![lt, ls]) :
    lt = ls := by
  have h := congrFun (congrFun (hnat 1) 0) 1
  simp only [boost2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply] at h
  simp at h
  have hs : Real.sinh 1 ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; norm_num
  have : (lt - ls) * Real.sinh 1 = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs)

/-- **An independent amplitude scaling is not a dilation of the complete comparison.** If the active
map scales the background by `a` and the perturbation by `b`, and is a dilation of the complete
comparison `Ḡ + h` (one factor `μ` for all `h`), then `a = b = μ`. -/
theorem amplitude_factor {W : Type*} [AddCommGroup W] [Module ℝ W] (Gbar : W) (hG : Gbar ≠ 0)
    (a b μ : ℝ) (hdil : ∀ h : W, a • Gbar + b • h = μ • (Gbar + h)) : a = μ ∧ b = μ := by
  have h0 := hdil 0
  simp only [smul_zero, add_zero] at h0
  have ha : a = μ := by
    by_contra hne
    apply hG
    have : (a - μ) • Gbar = 0 := by rw [sub_smul, h0, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
  have h1 := hdil Gbar
  rw [h0, smul_add] at h1
  have hb : (b - μ) • Gbar = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h1)
  exact ⟨ha, by
    by_contra hne
    exact hG ((smul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hne))⟩

/-- **Theorem «Rank-one active scaling of the primitive carrier law».** An active dilation of states
has a temporal and a spatial factor and possibly an amplitude factor. Naturality under the unmarked
boosts forces the temporal and spatial factors to coincide (`boost_naturality`); an amplitude factor
that, together with the background factor, is a dilation of the complete comparison `Ḡ + h` is not
independent (`amplitude_factor`). The group of active dilations is `{σ_λ}`. The degree table at
`D = 4` is realized (`modal_action_dilation`) and unique (`modal_degree_table`): `p_m = 1`, and the
laboratory projection is `π(L) = π(T) = π(M) = 1`, with kernel spanned by `LT⁻¹` and `LM⁻¹`
(`piQEG_kernel_span`). -/
theorem rank_one_active_scaling (lt ls : ℝ)
    (hnat : ∀ η, Matrix.diagonal ![lt, ls] * boost2 η = boost2 η * Matrix.diagonal ![lt, ls])
    {W : Type*} [AddCommGroup W] [Module ℝ W] (Gbar : W) (hG : Gbar ≠ 0) (a b μ : ℝ)
    (hdil : ∀ h : W, a • Gbar + b • h = μ • (Gbar + h))
    (m K J : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) (hJ : J ≠ 0) (pm pK pJ : ℤ)
    (hhom : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        modalAction (lam ^ pm * m) (lam ^ pK * K) (lam ^ pJ * J) (dil lam q) =
          lam ^ ((4 : ℤ) - 2) * modalAction m K J q) :
    lt = ls ∧ a = b ∧ pm = 1 ∧ pK = -1 ∧ pJ = 0 := by
  have h1 := boost_naturality lt ls hnat
  obtain ⟨ha, hb⟩ := amplitude_factor Gbar hG a b μ hdil
  obtain ⟨hpm, hpK, hpJ, -⟩ := modal_degree_table m K J hm hK hJ 4 pm pK pJ hhom
  exact ⟨h1, by rw [ha, hb], by omega, by omega, by omega⟩

/-- **The kernel of `π_QEG`** (Theorem «Rank-one active scaling»): the laboratory dimensions
`L^a T^b M^c` of degree zero, `a + b + c = 0`, are exactly the integer combinations of a velocity
`LT⁻¹ = (1, −1, 0)` and a length per unit mass `LM⁻¹ = (1, 0, −1)`; the two are independent, so the
kernel has rank two. -/
theorem piQEG_kernel_span (a b c : ℤ) :
    a + b + c = 0 ↔ ∃ x y : ℤ, (a, b, c) = (x + y, -x, -y) := by
  constructor
  · intro h; exact ⟨-b, -c, by ext <;> simp <;> omega⟩
  · rintro ⟨x, y, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    ring

theorem piQEG_kernel_independent (x y : ℤ) (h : (x + y, -x, -y) = ((0 : ℤ), (0 : ℤ), (0 : ℤ))) :
    x = 0 ∧ y = 0 := by
  simp only [Prod.mk.injEq] at h
  omega

/-- **Lemma «Propagation of the primitive mechanical degree», from the field action.** Let the
quadratic carrier action be `S⁽²⁾[h] = ∫ Q(∂h) μ` on a `D`-dimensional carrier, with `Q` homogeneous
of degree two in the derivative (`action_degree`), and let `red m K q` be a modal reduction of it to a
coordinate `q`: `S⁽²⁾[red m K q] = ∫ (½ m q̇² − ½ K q²)`. If the modal coefficients have degrees
`p_m, p_K` under the carrier dilation (`σ_λ (red m K q) = red (λ^{p_m} m) (λ^{p_K} K) (σ_λ q)`, the
definition of degree), then `p_m = D − 3` and `p_K = D − 5`. The dilation maps the static solutions
of the sourced modal law `K q = J` to solutions exactly when `deg J = D − 4`. -/
theorem mechanical_degree_from_action {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure E) [μ.IsAddHaarMeasure] (Q : (E →L[ℝ] F) → ℝ)
    (hQ : ∀ (c : ℝ) L, Q (c • L) = c ^ 2 * Q L)
    (red : ℝ → ℝ → (ℝ → ℝ) → E → F)
    (hdiff : ∀ m K q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → Differentiable ℝ (red m K q))
    (hred : ∀ m K q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∫ x, Q (fderiv ℝ (red m K q) x) ∂μ = modalAction m K 0 q)
    (pm pK : ℤ)
    (hdeg : ∀ lam : ℝ, 0 < lam → ∀ m K q, (fun y => red m K q (lam⁻¹ • y)) =
      red (lam ^ pm * m) (lam ^ pK * K) (dil lam q))
    (m K : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) :
    pm = (Module.finrank ℝ E : ℤ) - 3 ∧ pK = (Module.finrank ℝ E : ℤ) - 5 ∧
      ∀ (J : ℝ) (pJ : ℤ), J ≠ 0 → ((∀ lam : ℝ, 0 < lam →
        (lam ^ pK * K) * (lam * (J / K)) = lam ^ pJ * J) ↔
          pJ = (Module.finrank ℝ E : ℤ) - 4) := by
  set D : ℕ := Module.finrank ℝ E
  -- the reduced sourced action with a unit source is homogeneous of degree `D − 2`
  have hhom : ∀ q : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∀ lam : ℝ, 0 < lam →
        modalAction (lam ^ pm * m) (lam ^ pK * K) (lam ^ ((D : ℤ) - 2 - 2) * 1) (dil lam q) =
          lam ^ ((D : ℤ) - 2) * modalAction m K 1 q := by
    intro q hq hcs lam hl
    have hqd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (dil lam q) :=
      contDiff_const.mul (hq.comp (contDiff_const.mul contDiff_id))
    have hdc : HasCompactSupport (dil lam q) := by
      have h1 : HasCompactSupport (fun t => q (lam⁻¹ * t)) :=
        hcs.comp_homeomorph (Homeomorph.mulLeft₀ lam⁻¹ (inv_ne_zero hl.ne'))
      exact h1.mul_left
    have e1 := action_degree μ Q hQ (hdiff m K q hq) lam hl
    rw [hdeg lam hl, hred _ _ _ hqd hdc, hred _ _ _ hq hcs] at e1
    have hsrc := source_scaling q hl
    have hpow : lam ^ ((D : ℤ) - 2) = lam ^ D * lam⁻¹ ^ 2 := by
      rw [zpow_sub₀ hl.ne', zpow_natCast, inv_pow]; norm_cast
    have hpow2 : lam ^ ((D : ℤ) - 2 - 2) * lam ^ 2 = lam ^ ((D : ℤ) - 2) := by
      rw [← zpow_natCast lam 2, ← zpow_add₀ hl.ne']; congr 1; push_cast; ring
    simp only [modalAction] at e1 ⊢
    rw [hpow]
    rw [hpow] at hpow2
    have : lam ^ ((D : ℤ) - 2 - 2) * 1 * ∫ t, dil lam q t =
        lam ^ D * lam⁻¹ ^ 2 * (1 * ∫ t, q t) := by rw [hsrc, ← hpow2]; ring
    simp only [mul_zero, zero_mul, add_zero] at e1
    linarith
  obtain ⟨h1, h2, -⟩ := modal_degree_equations m K 1 hm hK one_ne_zero pm pK _ _ hhom
  refine ⟨by omega, by omega, fun J pJ hJ => ⟨fun h => ?_, fun h lam hl => ?_⟩⟩
  · have e := h 2 two_pos
    have hJr : J ≠ 0 := hJ
    have : (2 : ℝ) ^ (pK + 1) = 2 ^ pJ := by
      rw [zpow_add_one₀ two_ne_zero]
      have : (2 : ℝ) ^ pK * K * (2 * (J / K)) = 2 ^ pK * 2 * J := by field_simp
      rw [this] at e
      exact mul_right_cancel₀ hJr e
    have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) this
    omega
  · have hJr : J ≠ 0 := hJ
    have : pJ = pK + 1 := by omega
    rw [this, zpow_add_one₀ hl.ne']; field_simp

/-- **The temporal and spatial factors of a dilation of the complete comparison coincide**
(Lemma «No sector weights», used in Theorem «Rank-one active scaling»): if an active map `D` of
increments has positive factors `l_t` on a timelike increment `u` and `l_s` on a spacelike increment
`w` (both non-null for the comparison `G`) and dilates the comparison by one factor, `G(Dv, Dv) =
μ G(v, v)`, then `l_t = l_s`. -/
theorem sector_factors_equal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (G : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Dm : V →ₗ[ℝ] V) (μ lt ls : ℝ) (hlt : 0 < lt) (hls : 0 < ls)
    {u w : V} (hu : G u u ≠ 0) (hw : G w w ≠ 0) (hDu : Dm u = lt • u) (hDw : Dm w = ls • w)
    (hdil : ∀ v, G (Dm v) (Dm v) = μ * G v v) : lt = ls := by
  have e1 := hdil u
  have e2 := hdil w
  simp only [hDu, map_smul, LinearMap.smul_apply, smul_eq_mul] at e1
  simp only [hDw, map_smul, LinearMap.smul_apply, smul_eq_mul] at e2
  have h1 : lt ^ 2 = μ := by
    have : (lt * lt - μ) * G u u = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hu; nlinarith
  have h2 : ls ^ 2 = μ := by
    have : (ls * ls - μ) * G w w = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_right hw; nlinarith
  have : lt ^ 2 = ls ^ 2 := by rw [h1, h2]
  nlinarith [sq_nonneg (lt - ls), sq_nonneg (lt + ls)]

/-- **Theorem «Rank-one active scaling of the primitive carrier law», derived.** The temporal and
spatial factors of a dilation of the complete comparison coincide (`sector_factors_equal`); an
amplitude factor that, with the background factor, dilates the complete comparison `Ḡ + h` is not
independent (`amplitude_factor`); and the degrees of the modal coefficients are not assumed but come
from the field action of degree `D − 2` (`mechanical_degree_from_action`), giving at `D = 4`
`p_m = 1`, `p_K = −1`, and `deg J = 0` for the sourced law. -/
theorem rank_one_active_scaling_derived {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Gc : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (Dm : V →ₗ[ℝ] V) (μ lt ls : ℝ) (hlt : 0 < lt) (hls : 0 < ls)
    {u w : V} (hu : Gc u u ≠ 0) (hw : Gc w w ≠ 0) (hDu : Dm u = lt • u) (hDw : Dm w = ls • w)
    (hdilc : ∀ v, Gc (Dm v) (Dm v) = μ * Gc v v)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (Gbar : W) (hG : Gbar ≠ 0) (a b ν : ℝ)
    (hamp : ∀ h : W, a • Gbar + b • h = ν • (Gbar + h))
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hE : Module.finrank ℝ E = 4) (meas : Measure E) [meas.IsAddHaarMeasure]
    (Q : (E →L[ℝ] F) → ℝ) (hQ : ∀ (c : ℝ) L, Q (c • L) = c ^ 2 * Q L)
    (red : ℝ → ℝ → (ℝ → ℝ) → E → F)
    (hdiff : ∀ m K q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → Differentiable ℝ (red m K q))
    (hred : ∀ m K q, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) q → HasCompactSupport q →
      ∫ x, Q (fderiv ℝ (red m K q) x) ∂meas = modalAction m K 0 q)
    (pm pK : ℤ)
    (hdeg : ∀ lam : ℝ, 0 < lam → ∀ m K q, (fun y => red m K q (lam⁻¹ • y)) =
      red (lam ^ pm * m) (lam ^ pK * K) (dil lam q))
    (m K : ℝ) (hm : m ≠ 0) (hK : K ≠ 0) :
    lt = ls ∧ a = b ∧ pm = 1 ∧ pK = -1 ∧
      ∀ (J : ℝ) (pJ : ℤ), J ≠ 0 → ((∀ lam : ℝ, 0 < lam →
        (lam ^ pK * K) * (lam * (J / K)) = lam ^ pJ * J) ↔ pJ = 0) := by
  have h1 := sector_factors_equal Gc Dm μ lt ls hlt hls hu hw hDu hDw hdilc
  obtain ⟨ha, hb⟩ := amplitude_factor Gbar hG a b ν hamp
  obtain ⟨hpm, hpK, hJ⟩ := mechanical_degree_from_action meas Q hQ red hdiff hred pm pK hdeg m K hm hK
  rw [hE] at hpm hpK hJ
  refine ⟨h1, by rw [ha, hb], by omega, by omega, fun J pJ hJ0 => ?_⟩
  rw [hJ J pJ hJ0]; constructor <;> intro h <;> omega

end QEG.PaperI
