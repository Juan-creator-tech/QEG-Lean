module

public import Mathlib
public import QEG.PaperV.DarkSector
public import QEG.N.Gravity.CarrierInputs

/-!
# Paper V: completion of partially formalized statements (third batch)

* Passive scalar readout for a general spectral measure (Prop. `prop:passive`): `passiveKernel`,
  `passiveInt`, `passive_bounds`, `passive_mono`, `passive_lt_one`, `passive_tendsto_top`,
  `passive_tendsto_zero`, `passive_le_linear`, `activation_from_readout`.
* Static transfer and constant-source activation (Thm. `thm:memory`,
  Prop. `prop:v54activationvalue`): `static_transfer`, `static_factor_props`,
  `constant_source_response`, `constant_source_average`.
* Oriented-area port of the cube block (Lemma `lem:v64areaport`): `diag_blind_dark`,
  `diag_diff_invariant`, `diagLapR`, `sum_sq_diff`, `charge_two_port`, `dark_coupling_size`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set intervalIntegral

namespace QEG.PaperV.Partials

/-! ## Passive scalar readout for a general spectral measure (Prop. `prop:passive`) -/

/-- Integrand of the passive readout, `λ/(λ+s)`, for the spectral variable `s ≥ 0`. -/
noncomputable def passiveKernel (L s : ℝ) : ℝ := L / (L + s)

/-- Unnormalized passive readout `∫ λ/(λ+s) dμ_b(s)`. -/
noncomputable def passiveInt (μ : Measure ℝ) (L : ℝ) : ℝ := ∫ s, passiveKernel L s ∂μ

variable {μ : Measure ℝ}

theorem passiveKernel_mem (L s : ℝ) (hL : 0 < L) (hs : 0 ≤ s) :
    0 < passiveKernel L s ∧ passiveKernel L s ≤ 1 := by
  unfold passiveKernel
  refine ⟨div_pos hL (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem passiveKernel_measurable (L : ℝ) : Measurable (passiveKernel L) := by
  unfold passiveKernel; fun_prop

theorem passiveKernel_integrable [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) {L : ℝ}
    (hL : 0 < L) : Integrable (passiveKernel L) μ := by
  refine Integrable.mono' (integrable_const (1:ℝ)) (passiveKernel_measurable L).aestronglyMeasurable ?_
  filter_upwards [hsupp] with s hs
  have h := passiveKernel_mem L s hL hs
  rw [Real.norm_eq_abs, abs_of_pos h.1]; exact h.2

/-- **Bounds**: `0 ≤ ∫ λ/(λ+s) dμ ≤ μ(ℝ)`, i.e. `0 ≤ F ≤ 1` after normalization by `‖b‖² = μ(ℝ)`. -/
theorem passive_bounds [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) {L : ℝ} (hL : 0 < L) :
    0 ≤ passiveInt μ L ∧ passiveInt μ L ≤ (μ univ).toReal := by
  refine ⟨integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [hsupp] with s hs using (passiveKernel_mem L s hL hs).1.le
  · have : passiveInt μ L ≤ ∫ _s, (1:ℝ) ∂μ :=
      integral_mono_ae (passiveKernel_integrable hsupp hL) (integrable_const _)
        (by filter_upwards [hsupp] with s hs using (passiveKernel_mem L s hL hs).2)
    simpa [Measure.real] using this

/-- **Monotonicity**: the readout increases with `λ`. -/
theorem passive_mono [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) {L₁ L₂ : ℝ} (h₁ : 0 < L₁)
    (h : L₁ ≤ L₂) : passiveInt μ L₁ ≤ passiveInt μ L₂ := by
  refine integral_mono_ae (passiveKernel_integrable hsupp h₁)
    (passiveKernel_integrable hsupp (by linarith)) ?_
  filter_upwards [hsupp] with s hs
  unfold passiveKernel
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Strict upper bound**: if `b ∉ Ker L`, i.e. the spectral measure charges `(0,∞)`, then `F < 1`. -/
theorem passive_lt_one [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) (hb : μ (Ioi 0) ≠ 0)
    {L : ℝ} (hL : 0 < L) : passiveInt μ L < (μ univ).toReal := by
  have hint := passiveKernel_integrable hsupp hL
  have hdiff : 0 < ∫ s, (1 - passiveKernel L s) ∂μ := by
    have hnn : 0 ≤ᵐ[μ] fun s => 1 - passiveKernel L s := by
      filter_upwards [hsupp] with s hs
      show (0:ℝ) ≤ 1 - passiveKernel L s
      linarith [(passiveKernel_mem L s hL hs).2]
    rw [integral_pos_iff_support_of_nonneg_ae hnn ((integrable_const 1).sub hint)]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 hb) (measure_mono ?_)
    intro s hs
    simp only [Function.mem_support]
    unfold passiveKernel
    have hs' : (0:ℝ) < s := hs
    intro h0
    have : L / (L + s) = 1 := by linarith
    rw [div_eq_one_iff_eq (by linarith)] at this; linarith
  rw [integral_sub (integrable_const 1) hint] at hdiff
  simp [Measure.real] at hdiff
  unfold passiveInt; linarith

/-- **Ultraviolet limit**: `F(λ) → 1` as `λ → ∞`. -/
theorem passive_tendsto_top [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) :
    Tendsto (passiveInt μ) atTop (𝓝 (μ univ).toReal) := by
  have : Tendsto (fun L => ∫ s, passiveKernel L s ∂μ) atTop (𝓝 (∫ _s, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun L => (passiveKernel_measurable L).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      filter_upwards [hsupp] with s hs
      have h := passiveKernel_mem L s hL hs
      rw [Real.norm_eq_abs, abs_of_pos h.1]; exact h.2
    · filter_upwards [hsupp] with s hs
      have h1 : Tendsto (fun L : ℝ => 1 + s * L⁻¹) atTop (𝓝 (1 + s * 0)) :=
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul s)
      rw [mul_zero, add_zero] at h1
      have : Tendsto (fun L : ℝ => (1 + s * L⁻¹)⁻¹) atTop (𝓝 ((1:ℝ)⁻¹)) :=
        h1.inv₀ one_ne_zero
      rw [inv_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
      unfold passiveKernel
      field_simp
  have h2 : ∫ _s, (1:ℝ) ∂μ = (μ univ).toReal := by simp [Measure.real]
  rw [h2] at this; exact this

/-- **Infrared limit**: `F(λ) → μ({0})`, the weight `‖P_{Ker L} b‖²` of the kernel, as `λ ↓ 0`. -/
theorem passive_tendsto_zero [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s) :
    Tendsto (passiveInt μ) (𝓝[>] 0) (𝓝 (μ {0}).toReal) := by
  have : Tendsto (fun L => ∫ s, passiveKernel L s ∂μ) (𝓝[>] 0)
      (𝓝 (∫ s, ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) s ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) ?_ ?_
      (integrable_const _) ?_
    · exact Eventually.of_forall fun L => (passiveKernel_measurable L).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with L hL
      filter_upwards [hsupp] with s hs
      have h := passiveKernel_mem L s hL hs
      rw [Real.norm_eq_abs, abs_of_pos h.1]; exact h.2
    · filter_upwards [hsupp] with s hs
      rcases hs.eq_or_lt with h0 | hpos
      · subst h0
        simp only [Set.indicator_of_mem (Set.mem_singleton (0:ℝ))]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with L hL
        unfold passiveKernel; simp [ne_of_gt (show (0:ℝ) < L from hL)]
      · rw [Set.indicator_of_notMem (by simpa using hpos.ne')]
        have hc : ContinuousAt (fun L : ℝ => L / (L + s)) 0 :=
          (continuous_id.continuousAt).div (continuous_id.add continuous_const).continuousAt
            (show (id (0:ℝ)) + s ≠ 0 by simp only [id]; rw [zero_add]; exact hpos.ne')
        have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
        simpa [passiveKernel] using this
  have hi : ∫ s, ({0} : Set ℝ).indicator (fun _ => (1:ℝ)) s ∂μ = (μ {0}).toReal := by
    rw [MeasureTheory.integral_indicator (measurableSet_singleton 0)]; simp [Measure.real]
  rw [hi] at this; exact this

/-- **Linear bound used for the activation** (Prop. `prop:v54activationvalue`(ii)): if `b ⊥ Ker L`,
`F(λ)·‖b‖² ≤ λ ∫ s⁻¹ dμ_b`. -/
theorem passive_le_linear [IsFiniteMeasure μ] (hpos : ∀ᵐ s ∂μ, 0 < s)
    (hinv : Integrable (fun s : ℝ => s⁻¹) μ) {L : ℝ} (hL : 0 < L) :
    passiveInt μ L ≤ L * ∫ s, s⁻¹ ∂μ := by
  have hsupp : ∀ᵐ s ∂μ, 0 ≤ s := by filter_upwards [hpos] with s hs using hs.le
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_ae (passiveKernel_integrable hsupp hL) (hinv.const_mul L) ?_
  filter_upwards [hpos] with s hs
  unfold passiveKernel
  rw [div_le_iff₀ (by linarith)]
  field_simp
  nlinarith

/-- **Activation as a passive readout** (Thm. `thm:memory`): the normalized readout
`𝒳 = F(λ) = ∫ λ/(λ+s) dμ_b / ‖b‖²` lies in `[0,1]`, so `μ_coh = 1 − 𝒳/6 ∈ [5/6, 1]`. -/
theorem activation_from_readout [IsFiniteMeasure μ] (hsupp : ∀ᵐ s ∂μ, 0 ≤ s)
    (hb : 0 < (μ univ).toReal) {L : ℝ} (hL : 0 < L) :
    let X := passiveInt μ L / (μ univ).toReal
    0 ≤ X ∧ X ≤ 1 ∧ 5 / 6 ≤ 1 - X / 6 ∧ 1 - X / 6 ≤ 1 := by
  intro X
  have h := passive_bounds hsupp hL
  have h0 : 0 ≤ X := div_nonneg h.1 hb.le
  have h1 : X ≤ 1 := (div_le_one hb).2 h.2
  refine ⟨h0, h1, by linarith, by linarith⟩

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## Static transfer and constant-source activation (Thm. `thm:memory`, Prop. `prop:v54activationvalue`) -/

/-- **One-pole static transfer**: `H/(H + Z k²/a²) = k*²/(k² + k*²)` with `k*² = a² H / Z`. -/
theorem static_transfer (H Z a k : ℝ) (hH : 0 < H) (hZ : 0 < Z) (ha : a ≠ 0) :
    H / (H + Z * k ^ 2 / a ^ 2) = (a ^ 2 * H / Z) / (k ^ 2 + a ^ 2 * H / Z) := by
  have ha2 : 0 < a ^ 2 := by positivity
  have : 0 < H + Z * k ^ 2 / a ^ 2 := by positivity
  have : 0 < k ^ 2 + a ^ 2 * H / Z := by positivity
  field_simp
  ring

/-- The static factor lies in `(0,1]` and vanishes on subhorizon scales `k ≫ k*`. -/
theorem static_factor_props (ks : ℝ) (hks : 0 < ks) :
    (∀ k : ℝ, 0 < ks ^ 2 / (k ^ 2 + ks ^ 2) ∧ ks ^ 2 / (k ^ 2 + ks ^ 2) ≤ 1) ∧
    Tendsto (fun k : ℝ => ks ^ 2 / (k ^ 2 + ks ^ 2)) atTop (𝓝 0) := by
  refine ⟨fun k => ⟨by positivity, (div_le_one (by positivity)).2 (by nlinarith [sq_nonneg k])⟩, ?_⟩
  have h : Tendsto (fun k : ℝ => k ^ 2 + ks ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop two_ne_zero)
  have := h.inv_tendsto_atTop.const_mul (ks ^ 2)
  rw [mul_zero] at this
  simpa [div_eq_mul_inv] using this

/-- **Retarded response to a constant source** in the matter–vacuum kernel
`g(t,t') = sin ω(t−t')/(K ω)` (at fixed `a`): `∫₀ᵗ g u dt' = u (1 − cos ωt)/(K ω²)`. -/
theorem constant_source_response (K ω u t : ℝ) (hK : K ≠ 0) (hω : ω ≠ 0) :
    ∫ s in (0:ℝ)..t, Real.sin (ω * (t - s)) / (K * ω) * u =
      u * (1 - Real.cos (ω * t)) / (K * ω ^ 2) := by
  have hd : ∀ s ∈ uIcc (0:ℝ) t, HasDerivAt (fun s => u * Real.cos (ω * (t - s)) / (K * ω ^ 2))
      (Real.sin (ω * (t - s)) / (K * ω) * u) s := by
    intro s _
    have h1 : HasDerivAt (fun s => ω * (t - s)) (-ω) s := by
      simpa using ((hasDerivAt_id s).const_sub t).const_mul ω
    have h2 := (h1.cos.const_mul u).div_const (K * ω ^ 2)
    convert h2 using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt hd]
  · simp; field_simp
  · apply Continuous.intervalIntegrable; fun_prop

/-- **The static value**: with `K ω_M² = H_M` the response is `(u/H_M)(1 − cos ω_M t)`, whose time
average tends to `u/H_M = ū_se/ρ_vac` (`ω_M ≫ H`). -/
theorem constant_source_average (H ω u : ℝ) (hω : 0 < ω) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ t in (0:ℝ)..T, u / H * (1 - Real.cos (ω * t))) atTop
      (𝓝 (u / H)) := by
  have hI : ∀ T : ℝ, ∫ t in (0:ℝ)..T, u / H * (1 - Real.cos (ω * t)) =
      u / H * (T - Real.sin (ω * T) / ω) := by
    intro T
    have hd : ∀ t ∈ uIcc (0:ℝ) T, HasDerivAt (fun t => u / H * (t - Real.sin (ω * t) / ω))
        (u / H * (1 - Real.cos (ω * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun t => ω * t) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      have h2 := ((hasDerivAt_id' t).sub (h1.sin.div_const ω)).const_mul (u / H)
      convert h2 using 1
      field_simp
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  simp_rw [hI]
  have hb : Tendsto (fun T : ℝ => Real.sin (ω * T) / ω / T) atTop (𝓝 0) := by
    have hg : Tendsto (fun T : ℝ => ω⁻¹ * T⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul ω⁻¹
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos hω, abs_of_pos hT, div_div]
    rw [div_le_iff₀ (by positivity)]
    have := Real.abs_sin_le_one (ω * T)
    field_simp; linarith
  have : Tendsto (fun T : ℝ => u / H * (1 - Real.sin (ω * T) / ω / T)) atTop (𝓝 (u / H * (1 - 0))) :=
    (tendsto_const_nhds.sub hb).const_mul _
  rw [sub_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  field_simp

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

open QEG.PaperV


/-! ## Oriented-area port of the cube block (Lemma `lem:v64areaport`) (ii)–(v) -/

/-- **(ii) The face diagonals do not see the characters `000` and `111`**: across every face
diagonal (displacement `e_k + e_l`) the characters `000` and `111` take equal values, so every
function of the oriented face areas, a function of the diagonal differences, is independent of
the components of `X` in those characters. -/
theorem diag_blind_dark :
    ∀ c : Fin 3 → ZMod 2, ∀ v ∈ ({![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} : Finset (Fin 3 → ZMod 2)),
      walsh 0 (c + v) = walsh 0 c ∧ walsh ![1, 1, 1] (c + v) = walsh ![1, 1, 1] c := by
  decide

/-- Linear consequence: adding any multiple of the characters `000`, `111` leaves every
face-diagonal difference unchanged. -/
theorem diag_diff_invariant (z : (Fin 3 → ZMod 2) → ℝ) (α β : ℝ) (c v : Fin 3 → ZMod 2)
    (hv : v ∈ ({![1, 1, 0], ![1, 0, 1], ![0, 1, 1]} : Finset (Fin 3 → ZMod 2))) :
    let z' := fun c => z c + α * walsh 0 c + β * walsh ![1, 1, 1] c
    z' (c + v) - z' c = z (c + v) - z c := by
  intro z'
  obtain ⟨h0, h1⟩ := diag_blind_dark c v hv
  simp only [z', h0, h1]; ring

/-- Real face-diagonal Laplacian. -/
noncomputable def diagLapR (z : (Fin 3 → ZMod 2) → ℝ) (c : Fin 3 → ZMod 2) : ℝ :=
  (z c - z (c + ![1, 1, 0])) + (z c - z (c + ![1, 0, 1])) + (z c - z (c + ![0, 1, 1]))

theorem sum_sq_diff (z : (Fin 3 → ZMod 2) → ℝ) (v : Fin 3 → ZMod 2) :
    ∑ c, (z (c + v) - z c) ^ 2 = 2 * ∑ c, z c * (z c - z (c + v)) := by
  have ht : ∑ c, z (c + v) ^ 2 = ∑ c, z c ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight v) _ _ (fun c => rfl)
  have : ∑ c, (z (c + v) - z c) ^ 2 = ∑ c, z (c + v) ^ 2 + ∑ c, z c ^ 2 - 2 * ∑ c, z c * z (c + v) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [this, ht]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **(iii) Charge-two port**: summing over the cells and the three diagonal directions counts each
of the twelve face diagonals twice, so
`𝒫₂(z) = ¼ ∑_d (D_diag z)_d² = ⟨z, P₆ z⟩` with `P₆ = ¼ D*D` the face-diagonal Laplacian over four. -/
theorem charge_two_port (z : (Fin 3 → ZMod 2) → ℝ) :
    (1 / 4) * ((1 / 2) * ∑ c, ((z (c + ![1, 1, 0]) - z c) ^ 2 + (z (c + ![1, 0, 1]) - z c) ^ 2 +
      (z (c + ![0, 1, 1]) - z c) ^ 2)) = ∑ c, z c * ((1 / 4) * diagLapR z c) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_sq_diff, sum_sq_diff, sum_sq_diff]
  simp only [diagLapR, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **(v) Size of the only coupling of `111`**: with `γ₄ ∈ [5.227, 5.228]·10⁻⁹⁶`, the coefficient
`γ₄/4 ≈ 1.3·10⁻⁹⁶` and the induced conversion rate `(γ₄/4)²` is below `10⁻¹⁹⁰`. -/
theorem dark_coupling_size (ν lam : ℝ) (hν1 : 2.1922e-52 ≤ ν) (hν2 : ν ≤ 2.1923e-52)
    (hl1 : 2.3844e-44 ≤ lam) (hl2 : lam ≤ 2.3847e-44) :
    1.3e-96 ≤ ν * lam / 4 ∧ ν * lam / 4 ≤ 1.31e-96 ∧ (ν * lam / 4) ^ 2 < 1e-190 := by
  obtain ⟨h1, h2⟩ := QEG.N.Gravity.CarrierInputs.gamma_range ν lam hν1 hν2 hl1 hl2
  refine ⟨by linarith, by linarith, ?_⟩
  have h0 : 0 ≤ ν * lam / 4 := by linarith
  nlinarith

end QEG.PaperV.Partials
