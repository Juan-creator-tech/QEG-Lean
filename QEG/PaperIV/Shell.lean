module

public import Mathlib

/-!
# Paper IV, Props 4.15 and 4.16: prescribed-norm shell and unscreened winding

* `shell_derivative`, `potential_second`, `kernel_rotation`, `norm_infinite_plane`: tangent space of
  the shell, the second variation `8c₄⟨Y_*,h⟩²` of the potential part, its kernel (constant phase
  rotations), and the divergence of `∫_{ℝ²}|Y|²` when `|Y| → v > 0` (Prop 4.15);
* `ii_sq_div`, `unscreened_liminf` (neutral copies), `angular_covariant`, `comparable_tail`:
  `liminf T(L)/log L ≥ πκv²n²`, the angular covariant derivative `I(n − a_ϑ)Y`, and the eventual
  comparability `v²/2 ≤ u² ≤ 2v²` behind the finiteness criterion (Prop 4.16).
-/

@[expose] public section

namespace QEG.PaperIV.Shell

open MeasureTheory Filter Topology Real intervalIntegral

/-- `d/ds|Y + sh|²` at `0` is `2⟨Y, h⟩`, `⟨Y,h⟩ = Re(Ȳh)`. -/
theorem shell_derivative (Y h : ℂ) :
    HasDerivAt (fun s : ℝ => Complex.normSq (Y + s * h)) (2 * (starRingEnd ℂ Y * h).re) 0 := by
  have e : (fun s : ℝ => Complex.normSq (Y + s * h)) = fun s =>
      Complex.normSq Y + 2 * s * (starRingEnd ℂ Y * h).re + s ^ 2 * Complex.normSq h := by
    funext s; simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]; ring
  rw [e]
  have := (((hasDerivAt_id' (0:ℝ)).const_mul (2 * (starRingEnd ℂ Y * h).re)).const_add
    (Complex.normSq Y)).add ((hasDerivAt_pow 2 (0:ℝ)).const_mul (Complex.normSq h))
  convert this using 1
  · funext s; simp only [Pi.add_apply]; ring
  · simp

/-- **The potential part of the second variation**: `c₄(2sa + s²b)²` has second derivative
`8c₄a²` at `s = 0` (`a = ⟨Y_*,h⟩`, `b = |h|²`). -/
theorem potential_second (c₄ a b : ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => c₄ * (2 * t * a + t ^ 2 * b) ^ 2) s)
      (8 * c₄ * a ^ 2) 0 := by
  have d : ∀ s : ℝ, deriv (fun t : ℝ => c₄ * (2 * t * a + t ^ 2 * b) ^ 2) s =
      c₄ * (2 * (2 * s * a + s ^ 2 * b) * (2 * a + 2 * s * b)) := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t * a + t ^ 2 * b) (2 * a + 2 * s * b) s := by
      have := ((hasDerivAt_id' s).const_mul 2 |>.mul_const a).add ((hasDerivAt_pow 2 s).mul_const b)
      convert this using 1; push_cast; ring
    have := (h1.pow 2).const_mul c₄
    exact this.deriv.trans (by push_cast; ring)
  simp_rw [d]
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * a + t ^ 2 * b) (2 * a + 2 * 0 * b) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul 2 |>.mul_const a).add ((hasDerivAt_pow 2 (0:ℝ)).mul_const b)
    convert this using 1; push_cast; ring
  have h2 : HasDerivAt (fun t : ℝ => 2 * a + 2 * t * b) (2 * b) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).const_mul 2 |>.mul_const b).const_add (2 * a)
    convert this using 1; ring
  have := ((h1.const_mul 2).mul h2).const_mul c₄
  convert this using 1
  ring

/-- **Kernel of the constrained second variation**: if `⟨Y, h⟩ = 0`, `Y ≠ 0`, then `h = IλY` with
`λ` real. -/
theorem kernel_rotation (Y h : ℂ) (hY : Y ≠ 0) (h0 : (starRingEnd ℂ Y * h).re = 0) :
    ∃ lam : ℝ, h = Complex.I * lam * Y := by
  set m : ℝ := (starRingEnd ℂ Y * h).im
  refine ⟨m / Complex.normSq Y, ?_⟩
  have hc : starRingEnd ℂ Y ≠ 0 := by simpa using hY
  have hn : (Complex.normSq Y : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hY).ne'
  have key : starRingEnd ℂ Y * h = Complex.I * (m : ℂ) := by
    apply Complex.ext <;> simp [m, h0]
  have hYY : starRingEnd ℂ Y * Y = (Complex.normSq Y : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
  calc h = (starRingEnd ℂ Y * h) / starRingEnd ℂ Y := by field_simp
    _ = Complex.I * m / starRingEnd ℂ Y := by rw [key]
    _ = Complex.I * m * Y / (starRingEnd ℂ Y * Y) := by field_simp
    _ = Complex.I * ((m / Complex.normSq Y : ℝ) : ℂ) * Y := by
        rw [hYY]; push_cast; field_simp

/-- **The total norm diverges on the plane** (Prop 4.15 (iii)): if `|Y|² → v² > 0` at infinity,
`∫_{ℝ²}|Y|² = ∞`. -/
theorem norm_infinite_plane (u : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ)
    (hu : Tendsto u (cocompact _) (𝓝 L)) (hL : 0 < L) : ∫⁻ x, ENNReal.ofReal (u x) = ⊤ := by
  have hev : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)), L / 2 < u x :=
    hu.eventually (lt_mem_nhds (by linarith))
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.1 hev
  have hKc : volume Kᶜ = ⊤ := by
    by_contra h
    have h1 : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ≤ volume K + volume Kᶜ := by
      rw [← Set.union_compl_self K]; exact measure_union_le _ _
    rw [measure_univ_of_isAddLeftInvariant volume] at h1
    exact absurd (lt_of_le_of_lt h1
      (ENNReal.add_lt_top.2 ⟨hK.measure_lt_top, lt_top_iff_ne_top.2 h⟩)) (lt_irrefl _)
  have hle : ∫⁻ x in Kᶜ, ENNReal.ofReal (L / 2) ≤ ∫⁻ x, ENNReal.ofReal (u x) := by
    calc ∫⁻ x in Kᶜ, ENNReal.ofReal (L / 2) ≤ ∫⁻ x in Kᶜ, ENNReal.ofReal (u x) := by
          apply setLIntegral_mono' hK.isClosed.isOpen_compl.measurableSet
          intro x hx; exact ENNReal.ofReal_le_ofReal (hsub hx).le
      _ ≤ ∫⁻ x, ENNReal.ofReal (u x) := setLIntegral_le_lintegral _ _
  rw [setLIntegral_const, hKc, ENNReal.mul_top (by simp; linarith)] at hle
  exact top_le_iff.1 hle

theorem ii_sq_div {u : ℝ → ℝ} (hu : Continuous u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun r => u r ^ 2 / r) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (hu.pow 2).continuousOn continuousOn_id
  intro x hx
  have : 0 < x := by
    rcases Set.mem_uIcc.mp hx with h | h <;> linarith [h.1]
  exact this.ne'

/-- **Liminf bound** (Prop. `prop:unscreened`): for a continuous amplitude `u → v`, the angular
gradient energy `T(L) = πκn² ∫_{r_c}^L u²/r dr` satisfies, for every `ε > 0`, eventually
`T(L)/log L ≥ πκn²(v² − ε)`; i.e. `liminf T(L)/log L ≥ πκv²n²`. -/
theorem unscreened_liminf {u : ℝ → ℝ} {v rc κ : ℝ} (n : ℝ) (hrc : 0 < rc) (hκ : 0 ≤ κ)
    (hu : Continuous u) (hlim : Tendsto u atTop (𝓝 v)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, Real.pi * κ * n ^ 2 * (v ^ 2 - ε) ≤
      (Real.pi * κ * n ^ 2 * ∫ r in rc..L, u r ^ 2 / r) / Real.log L := by
  set C := Real.pi * κ * n ^ 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hsq : Tendsto (fun r => u r ^ 2) atTop (𝓝 (v ^ 2)) := hlim.pow 2
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    (hsq.eventually (Ioi_mem_nhds (show v ^ 2 - ε / 2 < v ^ 2 by linarith)))
  set R := max R₀ (max rc 1) with hR
  have hRrc : rc ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR1 : 1 ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRpos : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR1
  -- eventually log L is large
  have hbig : ∀ᶠ L in atTop, 2 * |v ^ 2 - ε / 2| * Real.log R / ε + 1 ≤ Real.log L :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [hbig, eventually_ge_atTop (max R (Real.exp 1))] with L hL hLR
  have hRL : R ≤ L := le_trans (le_max_left _ _) hLR
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < Real.log L := by
    have : Real.exp 1 ≤ L := le_trans (le_max_right _ _) hLR
    have := Real.log_le_log (Real.exp_pos 1) this
    rw [Real.log_exp] at this; linarith
  -- lower bound on the integral
  have hsplit : ∫ r in rc..L, u r ^ 2 / r = (∫ r in rc..R, u r ^ 2 / r) + ∫ r in R..L, u r ^ 2 / r :=
    (integral_add_adjacent_intervals (ii_sq_div hu hrc hRpos) (ii_sq_div hu hRpos hLpos)).symm
  have hnn1 : 0 ≤ ∫ r in rc..R, u r ^ 2 / r := by
    apply integral_nonneg hRrc
    intro x hx; have : 0 < x := by linarith [hx.1]
    positivity
  have hnn2 : 0 ≤ ∫ r in R..L, u r ^ 2 / r := by
    apply integral_nonneg hRL
    intro x hx; have : 0 < x := by linarith [hx.1]
    positivity
  have hlow : (v ^ 2 - ε / 2) * (Real.log L - Real.log R) ≤ ∫ r in R..L, u r ^ 2 / r := by
    have h1 : ∫ r in R..L, (v ^ 2 - ε / 2) / r = (v ^ 2 - ε / 2) * (Real.log L - Real.log R) := by
      rw [show (fun r : ℝ => (v ^ 2 - ε / 2) / r) = fun r => (v ^ 2 - ε / 2) * (1 / r) by
        funext r; ring, intervalIntegral.integral_const_mul, integral_one_div_of_pos hRpos hLpos,
        Real.log_div hLpos.ne' hRpos.ne']
    rw [← h1]
    apply integral_mono_on hRL
    · exact (continuousOn_const.div continuousOn_id (fun x hx => by
        have : 0 < x := by linarith [hx.1]
        exact this.ne')).intervalIntegrable_of_Icc hRL
    · exact ii_sq_div hu hRpos hLpos
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have := hR₀ x (le_trans (le_max_left _ _) hx.1)
      exact div_le_div_of_nonneg_right (le_of_lt this) hx0.le
  rw [le_div_iff₀ hlogL, hsplit]
  by_cases hv : v ^ 2 - ε ≤ 0
  · have : C * (v ^ 2 - ε) * Real.log L ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC0 hv) hlogL.le
    have : 0 ≤ C * ((∫ r in rc..R, u r ^ 2 / r) + ∫ r in R..L, u r ^ 2 / r) := by positivity
    linarith
  · push_neg at hv
    have hpos : 0 < v ^ 2 - ε / 2 := by linarith
    have habs : |v ^ 2 - ε / 2| = v ^ 2 - ε / 2 := abs_of_pos hpos
    rw [habs] at hL
    -- (v² − ε/2)(log L − log R) ≥ (v² − ε) log L
    have hkey : (v ^ 2 - ε) * Real.log L ≤ (v ^ 2 - ε / 2) * (Real.log L - Real.log R) := by
      have h2 : 2 * (v ^ 2 - ε / 2) * Real.log R ≤ ε * Real.log L := by
        have := hL
        rw [div_add_one hε.ne', div_le_iff₀ hε] at this
        nlinarith [hlogL]
      nlinarith
    have := mul_le_mul_of_nonneg_left (hkey.trans (hlow.trans (le_add_of_nonneg_left hnn1))) hC0
    linarith

/-- **Angular covariant derivative** (Prop 4.16): for `Y(ϑ) = u e^{Inϑ}`,
`(∂_ϑ − Ia_ϑ)Y = I(n − a_ϑ)Y`. -/
theorem angular_covariant (u : ℝ) (n : ℤ) (a θ : ℝ) :
    HasDerivAt (fun t : ℝ => (u : ℂ) * Complex.exp (Complex.I * n * t))
      ((u : ℂ) * Complex.exp (Complex.I * n * θ) * (Complex.I * n)) θ ∧
    (u : ℂ) * Complex.exp (Complex.I * n * θ) * (Complex.I * n) -
        Complex.I * a * ((u : ℂ) * Complex.exp (Complex.I * n * θ)) =
      Complex.I * ((n : ℂ) - a) * ((u : ℂ) * Complex.exp (Complex.I * n * θ)) := by
  refine ⟨?_, by ring⟩
  have := ((((hasDerivAt_id' θ).ofReal_comp).const_mul (Complex.I * n)).cexp).const_mul (u : ℂ)
  convert this using 1
  simp; ring

/-- **Comparable tail** (Prop 4.16): `u → v > 0` gives eventually `v²/2 ≤ u² ≤ 2v²`, so
`∫^∞ u²(n − a)²dr/r` and `∫^∞ (n − a)²dr/r` converge together (limit comparison). -/
theorem comparable_tail {u : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (hu : Tendsto u atTop (𝓝 v)) :
    ∀ᶠ r in atTop, v ^ 2 / 2 ≤ u r ^ 2 ∧ u r ^ 2 ≤ 2 * v ^ 2 := by
  have h2 := hu.pow 2
  have hv2 : 0 < v ^ 2 := by positivity
  exact (h2.eventually (Ioo_mem_nhds (show v ^ 2 / 2 < v ^ 2 by linarith)
    (show v ^ 2 < 2 * v ^ 2 by linarith))).mono fun r hr => ⟨hr.1.le, hr.2.le⟩

end QEG.PaperIV.Shell
