module

public import QEG.Principle.GravityChainsDerived
public import QEG.Gravity.VertexForm
public import QEG.Gravity.FastPotential
public import QEG.Gravity.FastGapBL

/-!
# `η_b` at the carrier point, on the retained window

The vertex bound of one block step at the carrier point, with the scale window: the degree-one
constant is `α_n = 3κ_n⁺/(2(κ_n⁻)^{1/2})` (Lemma S-dressed (e) with `Δ_f = 1`), the ground-window
value is `U₂(κ_n⁻)`, the window bounds of the retained coordinates are derived
(`VertexForm.eta_window`), and the carrier window gives `κ_n⁺ ≤ (11/10)γ₄`, `κ_n⁻ ≥ γ₄/2`
(`window_params`). Then `η_b < 10⁻¹⁹` (`eta_carrier_window`).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Gravity QEG.Gravity.VertexForm QEG.Gravity.RetainedWindow MeasureTheory
open scoped Matrix

/-- **`η_b < 10⁻¹⁹` at the carrier point under the scale window.** The fast ground energy is
bounded by the variational bound with the Gaussian vacuum of the 42 fast frequencies and the
storage expectation (`ground_energy_derived`), and the fast components of the state lie in the
range of `Q`, where `T = Q(H_f' - E₀)Q` is gapped. -/
theorem eta_carrier_window {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8)) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    (pr : Fin 21 → Fin 6 × Fin 6)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H T Nf : LinearMap.BilinForm ℝ E) (RQ : Set E)
    (hF₁ : ∀ i y, |F₁ i y y| ≤ 3 * κp n / (2 * Real.sqrt (κm n) * 1) * H y y)
    (hF₂ : ∀ p y, |F₂ p y y| ≤ 3 / 8 * 3 ^ 2 * κp n * H y y)
    {E₀ Δ s4 : ℝ} (sf ef : Fin 42 → ℝ) (hsf0 : ∀ j, 0 ≤ sf j) (hsf : ∀ j, sf j ≤ 3)
    (hef0 : ∀ j, 0 ≤ ef j) (hef : ∀ j, ef j ≤ 6e-50) (hs4 : s4 < 1 / 10 ^ 90)
    (hvar : E₀ ≤ (1 / 2) * ∑ j, Real.sqrt (sf j + ef j) + s4) (hE0 : 0 ≤ E₀)
    (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hN : ∀ z, 0 ≤ Nf z z) (hdec : ∀ z ∈ RQ, H z z = T z z + E₀ * Nf z z)
    (hgapz : ∀ z ∈ RQ, Δ * Nf z z ≤ T z z)
    (x : Win (Fin 6) → E) (hx : ∀ m, x m ∈ RQ) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (Real.sqrt (Mixing.U2 1 64 (κm n)) • winMat (ladK i)) (F₁ i) x +
        ∑ p, tform (Mixing.U2 1 64 (κm n) • winMat (pairK (pr p))) (F₂ p) x| ≤
        η * tform 1 T x := by
  obtain ⟨hκ0, hκ, hκm', -, -⟩ :=
    window_params lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin
  have hγ := gammaQEG_window
  have hα := (CoeffLemma.alpha_carrier gammaQEG (κp n) (κm n) hγ.1 hγ.2 hκ0 hκ hκm').1
  have hU := CoeffLemma.U2_carrier gammaQEG (κm n) hγ.1 hκm'
  have hκm0 : 0 < κm n := by linarith [gammaQEG_pos]
  have hE := EtaDerived.ground_energy_derived E₀ s4 sf ef hsf0 hsf hef0 hef hs4 hvar
  exact eta_window_gap pr (by positivity) hα (by unfold Mixing.U2; positivity) hU hκ0
    (by nlinarith [hγ.2]) F₁ F₂ H T Nf RQ hF₁ hF₂ hE0 hE hΔ hΔ1 hN hdec hgapz x hx

/-- **The quartic potential of step `n` bounds `κ_n⁻ F₀`.** The running couplings `λ_i(n)` are at
least `κ_n⁻/γ₄` times their ray values `γ₄(9, 6, 1)`, since `κ_n⁻ = γ₄ min_i λ_i(n)/λ_i(0)`. -/
theorem quartic_lower_window (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (κm : ℕ → ℝ)
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0)) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    (y : Fin 8 → Fin 6 → ℝ) :
    κm n * CoeffDerived.F0 y ≤ FastPotential.H4 (fun i => lam i n) y := by
  have hγ := gammaQEG_pos
  have hr : κm n / gammaQEG =
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0) := by
    rw [hκm n]; field_simp
  have h0p : ∀ i, 0 < lam i 0 := by
    intro i; fin_cases i <;> simp [hl0, hl1, hl2] <;> linarith
  have hle : ∀ i, κm n / gammaQEG * lam i 0 ≤ lam i n := by
    intro i
    have hm : κm n / gammaQEG ≤ lam i n / lam i 0 := by
      rw [hr]; fin_cases i
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    calc κm n / gammaQEG * lam i 0 ≤ lam i n / lam i 0 * lam i 0 :=
          mul_le_mul_of_nonneg_right hm (h0p i).le
      _ = lam i n := div_mul_cancel₀ _ (h0p i).ne'
  have hκm0 : 0 ≤ κm n := by
    rw [hκm n]; apply mul_nonneg hγ.le
    have := fun i => div_nonneg (le_trans (div_nonneg (h0p i).le (by norm_num)) (hwin i).1) (h0p i).le
    exact le_min (le_min (this 0) (this 1)) (this 2)
  apply FastPotential.quartic_lower gammaQEG (κm n) hγ hκm0
  · have := hle 0; rwa [hl0] at this
  · have := hle 1; rwa [hl1] at this
  · have := hle 2; rwa [hl2] at this

/-- The factor of a degree-two vertex: `F_{u_i²}` on the diagonal, `F_{u_iu_j}` off it. -/
noncomputable def Fpair (p : Fin 6 × Fin 6) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  if p.1 = p.2 then CoeffDerived.Fuu p.1 y else CoeffDerived.Fuv p.1 p.2 y

theorem Fpair_pointwise (p : Fin 6 × Fin 6) (y : Fin 8 → Fin 6 → ℝ) :
    |Fpair p y| ≤ 27 / 16 * CoeffDerived.N y := by
  unfold Fpair; split_ifs with h
  · have := CoeffDerived.Fuu_pointwise p.1 y; rw [abs_of_nonneg this.1]; exact this.2
  · have := CoeffDerived.Fuv_pointwise p.1 p.2 h y
    have := CoeffDerived.N_nonneg y; linarith

/-- **The fast form bounds of Lemma S-dressed (e), derived from the Schrödinger form.** The form of
`H_f'` on a fast state `z` is its kinetic energy `K(z) ≥ 0` plus the expectations of the harmonic
part (frequencies `≥ 1`) and of the quartic potential of step `n` in the density `μ_z` of `z`; the
vertex factors are `κ_n⁺` times the expectations of `F_{u_i}` and of `F_{u_iu_j}`. Then
`|⟨z, κ⁺F_{u_i} z⟩| ≤ α_n ⟨z, H_f' z⟩` (`form_bound_e`, with `H₄ ≥ κ_n⁻F₀`) and
`|⟨z, κ⁺F_{u_iu_j} z⟩| ≤ (3/8) C_*² κ⁺ ⟨z, H_f' z⟩` (pointwise factor bounds). -/
theorem fast_forms_derived {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8)) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    (pr : Fin 21 → Fin 6 × Fin 6)
    {Ω : Type*} [MeasurableSpace Ω] (μ : E → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (Kin : E → ℝ) (hKin : ∀ z, 0 ≤ Kin z) (ω : Fin 8 → Fin 6 → ℝ) (hω : ∀ c i, 1 ≤ ω c i)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H : LinearMap.BilinForm ℝ E)
    (hH : ∀ z, H z z = Kin z + ∫ o, FastPotential.Vharm ω (yω o) ∂μ z +
      ∫ o, FastPotential.H4 (fun i => lam i n) (yω o) ∂μ z)
    (hF₁ : ∀ i z, F₁ i z z = κp n * ∫ o, CoeffDerived.Fu i (yω o) ∂μ z)
    (hF₂ : ∀ p z, F₂ p z z = κp n * ∫ o, Fpair (pr p) (yω o) ∂μ z)
    (hiF : ∀ i z, Integrable (fun o => CoeffDerived.Fu i (yω o)) (μ z))
    (hiP : ∀ p z, Integrable (fun o => Fpair (pr p) (yω o)) (μ z))
    (hi0 : ∀ z, Integrable (fun o => CoeffDerived.F0 (yω o)) (μ z))
    (hiN : ∀ z, Integrable (fun o => CoeffDerived.N (yω o)) (μ z))
    (hiV : ∀ z, Integrable (fun o => FastPotential.Vharm ω (yω o)) (μ z))
    (hiH : ∀ z, Integrable (fun o => FastPotential.H4 (fun i => lam i n) (yω o)) (μ z)) :
    (∀ i z, |F₁ i z z| ≤ 3 * κp n / (2 * Real.sqrt (κm n) * 1) * H z z) ∧
    (∀ p z, |F₂ p z z| ≤ 3 / 8 * 3 ^ 2 * κp n * H z z) := by
  obtain ⟨hκ0, -, hκm', -, -⟩ := window_params lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin
  have hκm0 : 0 < κm n := by linarith [gammaQEG_pos]
  have hH4 := quartic_lower_window lam hl0 hl1 hl2 κm hκm n hwin
  have hVf := FastPotential.harmonic_lower 1 zero_le_one ω hω
  have hF0 : ∀ y, 0 ≤ CoeffDerived.F0 y := fun y => by
    unfold CoeffDerived.F0; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun c _ => sq_nonneg _)
  have hH4n : ∀ y, 0 ≤ FastPotential.H4 (fun i => lam i n) y :=
    fun y => le_trans (mul_nonneg hκm0.le (hF0 y)) (hH4 y)
  refine ⟨fun i z => ?_, fun p z => ?_⟩
  · rw [hF₁, abs_mul, abs_of_nonneg hκ0, hH]
    have := CoeffDerived.form_bound_e (μ z) yω (FastPotential.Vharm ω)
      (FastPotential.H4 (fun i => lam i n)) (κp n) (κm n) 1 (Kin z) hκ0 hκm0 one_pos (hKin z)
      (by simpa using hVf) hH4 i (hiF i z) (hi0 z) (hiN z) (hiV z) (hiH z)
    simpa using this
  · rw [hF₂, abs_mul, abs_of_nonneg hκ0, hH]
    have hI : |∫ o, Fpair (pr p) (yω o) ∂μ z| ≤ 27 / 8 * ∫ o, FastPotential.Vharm ω (yω o) ∂μ z := by
      calc |∫ o, Fpair (pr p) (yω o) ∂μ z| ≤ ∫ o, |Fpair (pr p) (yω o)| ∂μ z :=
            abs_integral_le_integral_abs
        _ ≤ ∫ o, 27 / 8 * FastPotential.Vharm ω (yω o) ∂μ z := by
            apply integral_mono (hiP p z).abs ((hiV z).const_mul _)
            intro o
            have h1 := Fpair_pointwise (pr p) (yω o)
            have h2 := hVf (yω o)
            have := CoeffDerived.N_nonneg (yω o)
            simp only at h2 ⊢
            nlinarith
        _ = 27 / 8 * ∫ o, FastPotential.Vharm ω (yω o) ∂μ z := integral_const_mul _ _
    have hVn : 0 ≤ ∫ o, FastPotential.H4 (fun i => lam i n) (yω o) ∂μ z :=
      integral_nonneg fun o => hH4n _
    have hκ := hκ0
    nlinarith [hKin z, abs_nonneg (∫ o, Fpair (pr p) (yω o) ∂μ z)]

/-- **`η_b < 10⁻¹⁹` at the carrier point from the Schrödinger form of the fast operator.** The fast
form bounds are derived (`fast_forms_derived`), and the window bounds, the ground energy and the
form ratio enter through `eta_carrier_window`. What remains as data is the Schrödinger form itself,
the range of `Q` with its gap (Lemma S-dressed (b)), and the frequency window of the fast modes. -/
theorem eta_carrier_fast {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8)) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    (pr : Fin 21 → Fin 6 × Fin 6)
    {Ω : Type*} [MeasurableSpace Ω] (μ : E → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (Kin : E → ℝ) (hKin : ∀ z, 0 ≤ Kin z) (ω : Fin 8 → Fin 6 → ℝ) (hω : ∀ c i, 1 ≤ ω c i)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H T Nf : LinearMap.BilinForm ℝ E) (RQ : Set E)
    (hH : ∀ z, H z z = Kin z + ∫ o, FastPotential.Vharm ω (yω o) ∂μ z +
      ∫ o, FastPotential.H4 (fun i => lam i n) (yω o) ∂μ z)
    (hF₁ : ∀ i z, F₁ i z z = κp n * ∫ o, CoeffDerived.Fu i (yω o) ∂μ z)
    (hF₂ : ∀ p z, F₂ p z z = κp n * ∫ o, Fpair (pr p) (yω o) ∂μ z)
    (hiF : ∀ i z, Integrable (fun o => CoeffDerived.Fu i (yω o)) (μ z))
    (hiP : ∀ p z, Integrable (fun o => Fpair (pr p) (yω o)) (μ z))
    (hi0 : ∀ z, Integrable (fun o => CoeffDerived.F0 (yω o)) (μ z))
    (hiN : ∀ z, Integrable (fun o => CoeffDerived.N (yω o)) (μ z))
    (hiV : ∀ z, Integrable (fun o => FastPotential.Vharm ω (yω o)) (μ z))
    (hiH : ∀ z, Integrable (fun o => FastPotential.H4 (fun i => lam i n) (yω o)) (μ z))
    {E₀ Δ s4 : ℝ} (sf ef : Fin 42 → ℝ) (hsf0 : ∀ j, 0 ≤ sf j) (hsf : ∀ j, sf j ≤ 3)
    (hef0 : ∀ j, 0 ≤ ef j) (hef : ∀ j, ef j ≤ 6e-50) (hs4 : s4 < 1 / 10 ^ 90)
    (hvar : E₀ ≤ (1 / 2) * ∑ j, Real.sqrt (sf j + ef j) + s4) (hE0 : 0 ≤ E₀)
    (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hN : ∀ z, 0 ≤ Nf z z) (hdec : ∀ z ∈ RQ, H z z = T z z + E₀ * Nf z z)
    (hgapz : ∀ z ∈ RQ, Δ * Nf z z ≤ T z z)
    (x : Win (Fin 6) → E) (hx : ∀ m, x m ∈ RQ) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (Real.sqrt (Mixing.U2 1 64 (κm n)) • winMat (ladK i)) (F₁ i) x +
        ∑ p, tform (Mixing.U2 1 64 (κm n) • winMat (pairK (pr p))) (F₂ p) x| ≤
        η * tform 1 T x := by
  obtain ⟨h1, h2⟩ := fast_forms_derived lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin pr μ yω Kin hKin
    ω hω F₁ F₂ H hH hF₁ hF₂ hiF hiP hi0 hiN hiV hiH
  exact eta_carrier_window lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin pr F₁ F₂ H T Nf RQ h1 h2
    sf ef hsf0 hsf hef0 hef hs4 hvar hE0 hΔ hΔ1 hN hdec hgapz x hx

/-- **`η_b < 10⁻¹⁹` at the carrier point, with the gap of the fast operator derived.** The fast
operator above `ψ₀` is `T = H_f' - E₀`; its gap `Δ_f = 1` on the complement of `ψ₀` follows from
Brascamp–Lieb in the ground-state representation, with the Hessian `W + ∇²v`, `W` the diagonal of
the same fast frequencies `ω ≥ 1` that enter the harmonic part, and `v` convex (`FastGapBL.fast_gap`). -/
theorem eta_carrier_BL {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8)) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    (pr : Fin 21 → Fin 6 × Fin 6)
    {Ω : Type*} [MeasurableSpace Ω] (μ : E → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (Kin : E → ℝ) (hKin : ∀ z, 0 ≤ Kin z) (ω : Fin 8 → Fin 6 → ℝ) (hω : ∀ c i, 1 ≤ ω c i)
    (F₁ : Fin 6 → LinearMap.BilinForm ℝ E) (F₂ : Fin 21 → LinearMap.BilinForm ℝ E)
    (H Nf : LinearMap.BilinForm ℝ E) (R : Set E)
    (hH : ∀ z, H z z = Kin z + ∫ o, FastPotential.Vharm ω (yω o) ∂μ z +
      ∫ o, FastPotential.H4 (fun i => lam i n) (yω o) ∂μ z)
    (hF₁ : ∀ i z, F₁ i z z = κp n * ∫ o, CoeffDerived.Fu i (yω o) ∂μ z)
    (hF₂ : ∀ p z, F₂ p z z = κp n * ∫ o, Fpair (pr p) (yω o) ∂μ z)
    (hiF : ∀ i z, Integrable (fun o => CoeffDerived.Fu i (yω o)) (μ z))
    (hiP : ∀ p z, Integrable (fun o => Fpair (pr p) (yω o)) (μ z))
    (hi0 : ∀ z, Integrable (fun o => CoeffDerived.F0 (yω o)) (μ z))
    (hiN : ∀ z, Integrable (fun o => CoeffDerived.N (yω o)) (μ z))
    (hiV : ∀ z, Integrable (fun o => FastPotential.Vharm ω (yω o)) (μ z))
    (hiH : ∀ z, Integrable (fun o => FastPotential.H4 (fun i => lam i n) (yω o)) (μ z))
    {E₀ s4 : ℝ} (sf ef : Fin 42 → ℝ) (hsf0 : ∀ j, 0 ≤ sf j) (hsf : ∀ j, sf j ≤ 3)
    (hef0 : ∀ j, 0 ≤ ef j) (hef : ∀ j, ef j ≤ 6e-50) (hs4 : s4 < 1 / 10 ^ 90)
    (hvar : E₀ ≤ (1 / 2) * ∑ j, Real.sqrt (sf j + ef j) + s4) (hE0 : 0 ≤ E₀)
    (hN : ∀ z, 0 ≤ Nf z z)
    -- ground-state representation in `μg = ψ₀²` and Brascamp–Lieb on the complement `R` of `ψ₀`;
    -- the Hessian of `-log ψ₀` is the diagonal of the same fast frequencies `ω` plus `∇²v ≥ 0`
    {Ωg : Type*} [MeasurableSpace Ωg] (μg : Measure Ωg) (g : E → Ωg → (Fin 8 × Fin 6) → ℝ)
    (Hv : Ωg → Matrix (Fin 8 × Fin 6) (Fin 8 × Fin 6) ℝ) (hHv : ∀ o v, 0 ≤ v ⬝ᵥ (Hv o *ᵥ v))
    (hdir : ∀ y ∈ R, H y y - E₀ * Nf y y = 1 / 2 * ∫ o, g y o ⬝ᵥ g y o ∂μg)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ o, g y o ⬝ᵥ
      ((2 • (Matrix.diagonal (fun p : Fin 8 × Fin 6 => ω p.1 p.2) + Hv o))⁻¹ *ᵥ g y o) ∂μg)
    (hg1 : ∀ y, Integrable (fun o => g y o ⬝ᵥ
      ((2 • (Matrix.diagonal (fun p : Fin 8 × Fin 6 => ω p.1 p.2) + Hv o))⁻¹ *ᵥ g y o)) μg)
    (hg2 : ∀ y, Integrable (fun o => g y o ⬝ᵥ g y o) μg)
    (x : Win (Fin 6) → E) (hx : ∀ k, x k ∈ R) :
    ∃ η, η < 1 / 10 ^ 19 ∧
      |∑ i, tform (Real.sqrt (Mixing.U2 1 64 (κm n)) • winMat (ladK i)) (F₁ i) x +
        ∑ p, tform (Mixing.U2 1 64 (κm n) • winMat (pairK (pr p))) (F₂ p) x| ≤
        η * tform 1 (H - E₀ • Nf) x := by
  have hgap := FastGapBL.fast_gap H Nf R E₀ one_pos μg g
    (Matrix.diagonal (fun p : Fin 8 × Fin 6 => ω p.1 p.2))
    (FastGapBL.diag_lower _ (fun p => hω p.1 p.2)) Hv hHv hdir hBL hg1 hg2
  exact eta_carrier_fast lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin pr μ yω Kin hKin ω hω F₁ F₂
    H (H - E₀ • Nf) Nf R hH hF₁ hF₂ hiF hiP hi0 hiN hiV hiH sf ef hsf0 hsf hef0 hef hs4 hvar hE0
    (by norm_num) le_rfl hN (fun z _ => by simp)
    (fun z hz => by have := hgap z hz; simpa using this) x hx

/-- **Convexity of the quartic potential of step `n` on the whole scale window.** Each coupling
lies in `[λ_i(0)/2, (11/10) λ_i(0)]` with `λ(0) = γ₄(9, 6, 1)`, so `λ₂² ≤ (6.6γ₄)² < 54γ₄² ≤ 24λ₁λ₃`,
and `H₄` is convex (`FastPotential.H4_convex`). This is the convexity that Lemma S-dressed (a) feeds
into Feynman–Kac and Prékopa; it holds on the whole window, not only near the ray. -/
theorem H4_convex_window (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * gammaQEG)
    (hl1 : lam 1 0 = 6 * gammaQEG) (hl2 : lam 2 0 = gammaQEG) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) :
    ConvexOn ℝ Set.univ (FastPotential.H4 (fun i => lam i n)) := by
  have hγ := gammaQEG_pos
  have w0 := hwin 0; have w1 := hwin 1; have w2 := hwin 2
  rw [hl0] at w0; rw [hl1] at w1; rw [hl2] at w2
  apply FastPotential.H4_convex
  · show 0 ≤ lam 0 n; linarith
  · show 0 ≤ lam 1 n; linarith
  · show 0 ≤ lam 2 n; linarith
  · show lam 1 n ^ 2 ≤ 24 * lam 0 n * lam 2 n
    have hB : lam 1 n ≤ 66 / 10 * gammaQEG := by linarith
    have hB0 : 0 ≤ lam 1 n := by linarith
    have hA : 9 / 2 * gammaQEG ≤ lam 0 n := by linarith
    have hC : gammaQEG / 2 ≤ lam 2 n := by linarith
    have h1 : lam 1 n ^ 2 ≤ (66 / 10 * gammaQEG) ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have h2 : 24 * (9 / 2 * gammaQEG) * (gammaQEG / 2) ≤ 24 * lam 0 n * lam 2 n := by
      have := mul_le_mul hA hC (by positivity) (by linarith); nlinarith
    nlinarith

end QEG.Principle
