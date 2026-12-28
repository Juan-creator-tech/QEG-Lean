module

public import Mathlib

/-!
# Paper IV, §12: retarded friction, telegrapher channel and energy dissipation

Pieces for Proposition 12.3 (positivity of the retarded imaginary part on a finite spectral
realization, the Ohmic criterion as a change of variable, the Rayleigh friction), Theorem 12.5
(reduced operator, plane-wave dispersion, oscillation criterion, overdamped branches; the
branches lemma is a neutral copy of the one formerly in `Partials2`) and Theorem 12.6 (the
resolvent reduction used for Lumer–Phillips).
-/

@[expose] public section

open Filter Topology Complex

namespace QEG.PaperIV.ThermalDissipation

/-- **Passivity of one spectral term**: for `λ` real, `ω > 0` and `ε ≥ 0`,
`Im (λ − (ω + iε)²)⁻¹ ≥ 0`. On a finite spectral realization `Σ_R = Σ_j (λ_j − z²)⁻¹ V*P_jV`
the imaginary part is therefore a nonnegative combination of the positive semidefinite residues. -/
theorem passive_im_nonneg (lam ω ε : ℝ) (hω : 0 < ω) (hε : 0 ≤ ε) :
    0 ≤ (((lam : ℂ) - ((ω : ℂ) + ε * I) ^ 2)⁻¹).im := by
  rw [Complex.inv_im]
  have hnum : -(((lam : ℂ) - ((ω : ℂ) + ε * I) ^ 2).im) = 2 * ω * ε := by
    simp [sq, Complex.mul_im]; ring
  rw [hnum]
  exact div_nonneg (by positivity) (Complex.normSq_nonneg _)

/-- **The Ohmic criterion is a change of variable**: `πw(ω²)/ω → γ` as `ω ↓ 0` iff
`w(λ)/√λ → γ/π` as `λ ↓ 0`, i.e. `w(λ) ∼ (γ/π)λ^{1/2}`. -/
theorem ohmic_iff (w : ℝ → ℝ) (γ : ℝ) :
    Tendsto (fun ω => Real.pi * w (ω ^ 2) / ω) (𝓝[>] 0) (𝓝 γ) ↔
      Tendsto (fun l => w l / Real.sqrt l) (𝓝[>] 0) (𝓝 (γ / Real.pi)) := by
  have hsq : Tendsto (fun ω : ℝ => ω ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun ω : ℝ => ω ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      exact pow_pos hω 2
  have hrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_sqrt.tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with l hl
      exact Real.sqrt_pos.mpr hl
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have h2 := (h.comp hrt).const_mul (Real.pi⁻¹)
    rw [show Real.pi⁻¹ * γ = γ / Real.pi by field_simp] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    simp only [Function.comp, Real.sq_sqrt (le_of_lt hl)]
    field_simp
  · intro h
    have h2 := (h.comp hsq).const_mul Real.pi
    rw [show Real.pi * (γ / Real.pi) = γ by field_simp] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ω hω
    simp only [Function.comp, Real.sqrt_sq (le_of_lt hω)]
    field_simp

/-- **Rayleigh friction**: the Euler–Lagrange image of `ℛ = (γ/2)v²` is `γv`, and on a mode
`e^{−iωt}` the time derivative is multiplication by `−iω`, so `−iγω ↔ γ∂_t`. -/
theorem rayleigh_friction (γ v ω t : ℝ) :
    HasDerivAt (fun u : ℝ => γ / 2 * u ^ 2) (γ * v) v ∧
      HasDerivAt (fun s : ℝ => Complex.exp (-(I * ω * s))) (-(I * ω) * Complex.exp (-(I * ω * t))) t := by
  constructor
  · have := ((hasDerivAt_pow 2 v).const_mul (γ / 2))
    convert this using 1; ring
  · have h : HasDerivAt (fun s : ℝ => -(I * ω * (s : ℂ))) (-(I * ω)) t := by
      have h0 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have := h0.const_mul (-(I * (ω : ℂ)))
      convert this using 1
      · funext s; ring
      · ring
    have := h.cexp
    convert this using 1; ring

/-- **Reduced operator and its normalized form**: with `Z_S = c²κ`, the Euler–Lagrange operator
`Z_S(c⁻²∂_t² − ∇² + μ²)` equals `κ(∂_t² − c²∇² + c²μ²)`, and adding the friction `γ∂_t` and
dividing by `γ` gives the telegrapher form with `τ = κ/γ`, `D_th = c²τ` (pointwise values of the
derivatives are the real numbers `A = ∂_t²Θ`, `B = ∇²Θ`, `C = Θ`, `v = ∂_tΘ`). -/
theorem reduced_operator {c κ γ μ A B C v f : ℝ} (hc : c ≠ 0) (hγ : γ ≠ 0) :
    (c ^ 2 * κ) * (A / c ^ 2 - B + μ ^ 2 * C) = κ * (A - c ^ 2 * B + c ^ 2 * μ ^ 2 * C) ∧
      (κ * (A - c ^ 2 * B + c ^ 2 * μ ^ 2 * C) + γ * v = f ↔
        (κ / γ) * A + v - c ^ 2 * (κ / γ) * (B - μ ^ 2 * C) = f / γ) := by
  refine ⟨by field_simp, ?_⟩
  constructor
  · intro h; rw [← h]; field_simp; ring
  · intro h; field_simp at h; linarith

/-- **Plane-wave dispersion**: for `Θ = e^{i(k·x − ωt)}`, `∂_t → −iω`, `∂_t² → −ω²`, `∇² → −|k|²`,
the homogeneous equation `κ(−ω² + c²(|k|² + μ²)) − iγω = 0` is equivalent to
`τω² + iω − D_th(|k|² + μ²) = 0`. -/
theorem plane_wave_dispersion {c κ γ K : ℝ} (hγ : γ ≠ 0) (ω : ℂ) :
    (κ : ℂ) * (-ω ^ 2 + (c : ℂ) ^ 2 * K) + γ * (-(I * ω)) = 0 ↔
      ((κ / γ : ℝ) : ℂ) * ω ^ 2 + I * ω - ((c ^ 2 * (κ / γ) : ℝ) : ℂ) * K = 0 := by
  have hγ' : (γ : ℂ) ≠ 0 := by exact_mod_cast hγ
  push_cast
  constructor
  · intro h
    have : ((κ : ℂ) * (-ω ^ 2 + (c : ℂ) ^ 2 * K) + γ * (-(I * ω))) / (-(γ : ℂ)) = 0 := by
      rw [h, zero_div]
    rw [← this]; field_simp; ring
  · intro h
    have : -(γ : ℂ) * ((κ : ℂ) / γ * ω ^ 2 + I * ω - (c : ℂ) ^ 2 * (κ / γ) * K) = 0 := by
      rw [h, mul_zero]
    rw [← this]; field_simp; ring

/-- **Oscillation criterion**: a root `ω = −i/(2τ) + a` with `a² = R` real has nonzero real part
iff `R > 0`. -/
theorem oscillates_iff (τ R : ℝ) (a : ℂ) (ha : a ^ 2 = (R : ℂ)) :
    (-I / (2 * τ) + a).re ≠ 0 ↔ 0 < R := by
  have hre : (-I / (2 * τ) + a).re = a.re := by
    simp [Complex.div_re]
  rw [hre]
  have h1 : a.re ^ 2 - a.im ^ 2 = R := by
    have := congrArg Complex.re ha; simpa [sq, Complex.mul_re] using this
  have h2 : a.re * a.im = 0 := by
    have := congrArg Complex.im ha
    simp [sq, Complex.mul_im] at this; linarith
  constructor
  · intro hx
    have hy : a.im = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hx
      · exact h
    rw [hy] at h1; nlinarith [sq_pos_of_ne_zero hx]
  · intro hR hx
    rw [hx] at h1; nlinarith [sq_nonneg a.im]

/-! ## Telegrapher equation: diffusive and fast branches (Thm. `thm:telegrapher`) -/

/-- **Overdamped branches at `μ_Θ = 0`**: with `a = 1/(2τ)` and `x = c²|k|² ≤ a²`, the decay rates
`γ_∓ = a ∓ √(a² − x)` solve `τγ² − γ + D_th|k|² = 0` (i.e. `ω = −iγ` solves the dispersion
relation), the slow rate is diffusive, `|γ₋ − D_th|k|²| ≤ x²/(2a³)`, i.e. `γ₋ = D_th|k|² + O(|k|⁴)`,
and the fast rate tends to `2a = 1/τ`. -/
theorem telegrapher_branches {τ c : ℝ} (hτ : 0 < τ) (k : ℝ)
    (hx : c ^ 2 * k ^ 2 ≤ (1 / (2 * τ)) ^ 2) :
    let a := 1 / (2 * τ)
    let x := c ^ 2 * k ^ 2
    let γs := a - Real.sqrt (a ^ 2 - x)
    let γf := a + Real.sqrt (a ^ 2 - x)
    τ * γs ^ 2 - γs + c ^ 2 * τ * k ^ 2 = 0 ∧ τ * γf ^ 2 - γf + c ^ 2 * τ * k ^ 2 = 0 ∧
      |γs - c ^ 2 * τ * k ^ 2| ≤ x ^ 2 / (2 * a ^ 3) ∧ 0 ≤ γs ∧ γs + γf = 1 / τ := by
  intro a x γs γf
  have ha : 0 < a := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hd : 0 ≤ a ^ 2 - x := by linarith
  set r := Real.sqrt (a ^ 2 - x) with hr
  have hr2 : r ^ 2 = a ^ 2 - x := Real.sq_sqrt hd
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hra : r ≤ a := by nlinarith
  have hτa : τ = 1 / (2 * a) := by simp only [a]; field_simp
  have hD : c ^ 2 * τ * k ^ 2 = x / (2 * a) := by rw [hτa]; simp only [x]; field_simp
  refine ⟨?_, ?_, ?_, by simp only [γs]; linarith, ?_⟩
  · simp only [γs]; rw [hD, hτa]; field_simp; nlinarith [hr2]
  · simp only [γf]; rw [hD, hτa]; field_simp; nlinarith [hr2]
  · -- γs = x/(a + r), so γs − x/(2a) = x(a − r)/(2a(a + r))
    have hpos : 0 < a + r := by linarith
    have hγ : γs = x / (a + r) := by
      simp only [γs]; rw [eq_div_iff hpos.ne']; nlinarith [hr2]
    rw [hD, hγ]
    have e : x / (a + r) - x / (2 * a) = x * (a - r) / (2 * a * (a + r)) := by
      field_simp; ring
    rw [e]
    have har : a - r = x / (a + r) := by rw [eq_div_iff hpos.ne']; nlinarith [hr2]
    rw [har, abs_of_nonneg (by positivity)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : a ^ 2 ≤ (a + r) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ x ^ 2 * (2 * a))
    have e2 : x * (x / (a + r)) * (2 * a ^ 3) * (a + r) = x ^ 2 * (2 * a) * a ^ 2 := by
      field_simp
    rw [← mul_le_mul_iff_of_pos_right hpos, e2]
    nlinarith
  · simp only [γs, γf]; rw [hτa]; field_simp; ring

/-- **Resolvent reduction for Lumer–Phillips**: for the generator
`A(Θ, v) = (v, c²(Δ − μ²)Θ − τ⁻¹v)`, the equation `(λ − A)(Θ, v) = (f, g)` holds iff
`v = λΘ − f` and `(λ² + λ/τ)Θ − c²(Δ − μ²)Θ = g + (λ + τ⁻¹)f` (pointwise, with `L = (Δ − μ²)Θ`
the value of the elliptic part). -/
theorem resolvent_reduction {lam τ c Θ v f g L : ℝ} :
    (lam * Θ - v = f ∧ lam * v - (c ^ 2 * L - τ⁻¹ * v) = g) ↔
      (v = lam * Θ - f ∧ (lam ^ 2 + lam * τ⁻¹) * Θ - c ^ 2 * L = g + (lam + τ⁻¹) * f) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    have hv : v = lam * Θ - f := by linarith
    subst hv; linarith
  · rintro ⟨h1, h2⟩
    subst h1
    refine ⟨by ring, by linarith⟩

end QEG.PaperIV.ThermalDissipation
