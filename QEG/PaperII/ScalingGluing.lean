module

public import Mathlib

@[expose] public section

/-!
# Results of the long Paper I used by Paper II: one action character and rank-one scaling

* `single_action_character` (Prop. B.1): two regional central characters `exp(i S/ħ_A)`,
  `exp(i S/ħ_B)` that agree for every small common action increment have `ħ_A = ħ_B`.
* `common_lorentz_factor` (Lemma 4.x, Lorentz-sector normalization): a componentwise
  rescaling `diag(a,b,b,b)` that preserves the Lorentz form up to a factor has `a² = b²`;
  with positive factors, `a = b`.
* `no_amplitude_weight`: a map `Ḡ + v ↦ Ḡ + t v` that rescales the complete comparison by one
  factor has `t = 1`; an independent amplitude weight is not a dilation of `Ḡ + h`.
* `action_degree` (Lemma 5.x): the scale-free quadratic action
  `S⁽²⁾[h] = ½ ∫ Qᵘᵛ ∂ᵤh ∂ᵥh` (written without its factor `½`) obeys `S⁽²⁾[h ∘ δ_λ⁻¹] = λ^(D-2) S⁽²⁾[h]`.
* `modal_weights`: termwise homogeneity of the modal action fixes
  `deg m = D-3`, `deg K = D-5`, `deg J = D-4`, `deg E = D-3`.
* `piQEG`, `piQEG_ker` (Thm. 5.26): `π(L) = π(T) = π(M) = 1`, with kernel spanned by the
  classes of a velocity `LT⁻¹` and of a length per mass `LM⁻¹`.
* `reference_covariance`, `degree_zero_invariant` (Prop. 5.27).
-/

namespace QEG.PaperII.Scaling

open Complex

/-! ### One central action character (Prop. B.1) -/

theorem hasDerivAt_character (ħ : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((I / ħ) * (s : ℂ))) (I / ħ) 0 := by
  have hg : HasDerivAt (fun s : ℝ => (I / ħ) * (s : ℂ)) (I / ħ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I / (ħ : ℂ))
  simpa using hg.cexp

/-- **One central action character across a connected carrier.** -/
theorem single_action_character {ħA ħB : ℝ} (hA : ħA ≠ 0) (hB : ħB ≠ 0)
    (h : ∀ᶠ s : ℝ in nhds (0 : ℝ),
      Complex.exp ((I / ħA) * (s : ℂ)) = Complex.exp ((I / ħB) * (s : ℂ))) : ħA = ħB := by
  have h1 := hasDerivAt_character ħA
  have h2 := (hasDerivAt_character ħB).congr_of_eventuallyEq h
  have he : I / (ħA : ℂ) = I / (ħB : ℂ) := h1.unique h2
  have hA' : (ħA : ℂ) ≠ 0 := by exact_mod_cast hA
  have hB' : (ħB : ℂ) ≠ 0 := by exact_mod_cast hB
  field_simp at he
  exact_mod_cast he.symm

/-! ### One primitive scale character -/

/-- **Lorentz-sector normalization.** -/
theorem common_lorentz_factor (a b s : ℝ)
    (h : ∀ x : Fin 4 → ℝ, (a * x 0) ^ 2 - (b * x 1) ^ 2 - (b * x 2) ^ 2 - (b * x 3) ^ 2 =
      s * (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2)) : a ^ 2 = b ^ 2 := by
  have h0 := h (Pi.single 0 1)
  have h1 := h (Pi.single 1 1)
  simp at h0 h1
  linarith

theorem common_lorentz_factor_pos {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ x : Fin 4 → ℝ, (a * x 0) ^ 2 - (b * x 1) ^ 2 - (b * x 2) ^ 2 - (b * x 3) ^ 2 =
      s * (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2)) : a = b := by
  have := common_lorentz_factor a b s h
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- **No independent amplitude weight.** -/
theorem no_amplitude_weight {E : Type*} [AddCommGroup E] [Module ℝ E] {G : E} (hG : G ≠ 0)
    {t c : ℝ} (h : ∀ v : E, G + t • v = c • (G + v)) : t = 1 ∧ c = 1 := by
  have h0 := h 0
  simp only [smul_zero, add_zero] at h0
  have hc : c = 1 := by
    by_contra hc
    have : (c - 1) • G = 0 := by rw [sub_smul, one_smul, ← h0, sub_self]
    exact hG ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hc))
  have hG2 := h G
  rw [hc, one_smul] at hG2
  have : (t - 1) • G = 0 := by
    rw [sub_smul, one_smul]
    have := congrArg (fun z => z - G) hG2
    exact sub_eq_zero.mpr (by simpa using this)
  refine ⟨?_, hc⟩
  by_contra ht
  exact hG ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ht))

/-! ### Degree of the scale-free quadratic action -/

section Action

variable {D : ℕ}

/-- Partial derivative along a coordinate of `ℝ^D`. -/
noncomputable def pdD (h : (Fin D → ℝ) → ℝ) (μ : Fin D) (x : Fin D → ℝ) : ℝ :=
  fderiv ℝ h x (Pi.single μ 1)

/-- The density `Qᵘᵛ ∂ᵤh ∂ᵥh` of the scale-free normal form. -/
noncomputable def dens (Q : Matrix (Fin D) (Fin D) ℝ) (h : (Fin D → ℝ) → ℝ)
    (x : Fin D → ℝ) : ℝ :=
  ∑ μ, ∑ ν, Q μ ν * pdD h μ x * pdD h ν x

/-- The scale-free quadratic carrier action, up to its factor `½`. -/
noncomputable def S2 (Q : Matrix (Fin D) (Fin D) ℝ) (h : (Fin D → ℝ) → ℝ) : ℝ :=
  ∫ x, dens Q h x

/-- The carrier dilation of states `σ_λ h = h ∘ δ_λ⁻¹`. -/
noncomputable def dil (lam : ℝ) (h : (Fin D → ℝ) → ℝ) : (Fin D → ℝ) → ℝ := fun x => h (lam⁻¹ • x)

theorem pd_dil {h : (Fin D → ℝ) → ℝ} (hh : Differentiable ℝ h) (lam : ℝ) (μ : Fin D)
    (x : Fin D → ℝ) : pdD (dil lam h) μ x = lam⁻¹ * pdD h μ (lam⁻¹ • x) := by
  have hL : HasFDerivAt (fun y : Fin D → ℝ => lam⁻¹ • y)
      (lam⁻¹ • ContinuousLinearMap.id ℝ (Fin D → ℝ)) x :=
    (lam⁻¹ • ContinuousLinearMap.id ℝ (Fin D → ℝ)).hasFDerivAt
  have hc := (hh (lam⁻¹ • x)).hasFDerivAt.comp x hL
  unfold pdD
  rw [show dil lam h = h ∘ (fun y => lam⁻¹ • y) from rfl, hc.fderiv]
  simp [smul_eq_mul]

theorem dens_dil (Q : Matrix (Fin D) (Fin D) ℝ) {h : (Fin D → ℝ) → ℝ}
    (hh : Differentiable ℝ h) (lam : ℝ) (x : Fin D → ℝ) :
    dens Q (dil lam h) x = lam⁻¹ ^ 2 * dens Q h (lam⁻¹ • x) := by
  simp only [dens, pd_dil hh, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- **The scale-free quadratic action has degree `D - 2`.** -/
theorem action_degree (Q : Matrix (Fin D) (Fin D) ℝ) {h : (Fin D → ℝ) → ℝ}
    (hh : Differentiable ℝ h) {lam : ℝ} (hlam : 0 < lam) :
    S2 Q (dil lam h) = lam ^ D * lam⁻¹ ^ 2 * S2 Q h := by
  unfold S2
  simp_rw [dens_dil Q hh lam]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg MeasureTheory.volume
      (dens Q h) hlam.le, Module.finrank_fin_fun, smul_eq_mul]
  ring

/-- At `D = 4` the quadratic action has degree two. -/
theorem action_degree_four (Q : Matrix (Fin 4) (Fin 4) ℝ) {h : (Fin 4 → ℝ) → ℝ}
    (hh : Differentiable ℝ h) {lam : ℝ} (hlam : 0 < lam) :
    S2 Q (dil lam h) = lam ^ 2 * S2 Q h := by
  rw [action_degree Q hh hlam]
  field_simp

end Action

/-- **Modal weights from termwise homogeneity** of `∫ dt (½ m q̇² - ½ K q² + J q)`. -/
theorem modal_weights (D dm dK dJ dE dq dt : ℤ) (hq : dq = 1) (ht : dt = 1)
    (hkin : dm + 2 * (dq - dt) + dt = D - 2) (hpot : dK + 2 * dq + dt = D - 2)
    (hsrc : dJ + dq + dt = D - 2) (hE : dE + dt = D - 2) :
    dm = D - 3 ∧ dK = D - 5 ∧ dJ = D - 4 ∧ dE = D - 3 := by
  omega

/-! ### The rank-one projection of laboratory dimensions (Thm. 5.26) -/

/-- `π_QEG(L^a T^b M^c) = a + b + c`. -/
def piQEG : ℤ × ℤ × ℤ →+ ℤ where
  toFun v := v.1 + v.2.1 + v.2.2
  map_zero' := by simp
  map_add' u v := by simp; ring

theorem piQEG_basis :
    piQEG (1, 0, 0) = 1 ∧ piQEG (0, 1, 0) = 1 ∧ piQEG (0, 0, 1) = 1 := by
  simp [piQEG]

/-- **The kernel is spanned by a velocity and a length per mass.** -/
theorem piQEG_ker (v : ℤ × ℤ × ℤ) :
    piQEG v = 0 ↔ ∃ m n : ℤ, v = m • ((1 : ℤ), (-1 : ℤ), (0 : ℤ)) + n • ((1 : ℤ), (0 : ℤ), (-1 : ℤ)) := by
  obtain ⟨a, b, c⟩ := v
  simp only [piQEG, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · intro h
    refine ⟨-b, -c, ?_⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    omega
  · rintro ⟨m, n, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at h
    omega

/-! ### Reference-coordinate covariance (Prop. 5.27) -/

/-- **Numeral and unit rescale inversely; their product is intrinsic.** -/
theorem reference_covariance (x U lam : ℝ) (p : ℤ) (hl : lam ≠ 0) :
    (lam ^ p * x) * (lam ^ (-p) * U) = x * U := by
  rw [zpow_neg]
  field_simp

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) {lam : ℝ}
    (hl : lam ≠ 0) : ∏ i ∈ s, lam ^ f i = lam ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hl]

/-- **Every degree-zero relation is invariant** under a change of reference coordinate. -/
theorem degree_zero_invariant {n : ℕ} (x : Fin n → ℝ) (p k : Fin n → ℤ)
    (h0 : ∑ i, p i * k i = 0) {lam : ℝ} (hl : lam ≠ 0) :
    ∏ i, (lam ^ p i * x i) ^ k i = ∏ i, x i ^ k i := by
  simp_rw [mul_zpow, ← zpow_mul]
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ _ hl, h0, zpow_zero, one_mul]

end QEG.PaperII.Scaling
