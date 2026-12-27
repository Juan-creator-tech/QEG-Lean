module

public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Supplement §8: the exterior phase–storage endpoint

* `dirichlet_split` (Def. S8.1): the Dirichlet energy of the homogeneous storage ball splits into the
  interior part `(1/10)Q²/(4πκR)` and the exterior part `(1/2)Q²/(4πκR)`, total `3/5`.
* `endpoint_seed` (Thm. S8.2): `N_C^{[σ]} = σ/N_Δ` gives `N_C^{[form]} = (3/5)4π`, `N_C^{[ext]} = 2π`,
  `z_form = z` of the chain and `z_ext/z_form = √(6/5)`.
* `ext_window`, `dressed_endpoint` (Cor. S8.3): the return functional at `z_ext` lies in
  `[125.01135, 125.01136]`, at `z_form` in `[137.035998, 137.036]`.
* `endpoint_monotone` (Prop. S8.4): on `0 < z₁ < z₂` with `z₁z₂ < 1/2` and a positive non-decreasing
  moment, `B = 𝒜_ret⁻¹` decreases; the moment `q(4π²(1 − e^{−z}))` is positive and non-decreasing
  below the pair threshold; the storage-indexed seed is non-decreasing.
-/

@[expose] public section

namespace QEG.PaperIII

open Real MeasureTheory Set QEG.Unification.Chain QEG.PaperI QEG.Gravity.Alpha

/-- **Definition S8.1 (energy split)**: for the potential of the homogeneous ball,
`Φ'(r) = −Qr/(4πκR³)` inside and `−Q/(4πκr²)` outside, `(κ/2)∫|∇Φ|²dV` is `(1/10)Q²/(4πκR)` inside,
`(1/2)Q²/(4πκR)` outside, and the two add to the formation determination `3/5`. -/
theorem dirichlet_split (Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) :
    κ / 2 * ∫ r in (0 : ℝ)..R, (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2) =
        1 / 10 * (Q ^ 2 / (4 * π * κ * R)) ∧
      κ / 2 * ∫ r in Ioi R, (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2) =
        1 / 2 * (Q ^ 2 / (4 * π * κ * R)) ∧
      (1 / 10 : ℝ) + 1 / 2 = 3 / 5 := by
  have hπ : 0 < π := pi_pos
  refine ⟨?_, ?_, by norm_num⟩
  · have hpt : ∀ r : ℝ, (Q * r / (4 * π * κ * R ^ 3)) ^ 2 * (4 * π * r ^ 2) =
        Q ^ 2 / (4 * π * κ ^ 2 * R ^ 6) * r ^ 4 := by intro r; field_simp
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp; ring
  · have hpt : ∀ r ∈ Ioi R, (Q / (4 * π * κ * r ^ 2)) ^ 2 * (4 * π * r ^ 2) =
        Q ^ 2 / (4 * π * κ ^ 2) * r ^ (-2 : ℝ) := by
      intro r hr
      have hr0 : 0 < r := lt_trans hR hr
      rw [Real.rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
      integral_Ioi_rpow_of_lt (by norm_num) hR]
    have : R ^ ((-2 : ℝ) + 1) = R⁻¹ := by norm_num [Real.rpow_neg_one]
    rw [this]; field_simp; ring

/-- the endpoint seed `z_σ = N_gN_Δ(σ/N_Δ)^{−1/2}` for residues `N_g`, `N_Δ` (Def. S8.1) -/
noncomputable def endpointZG (Ng NΔ σ : ℝ) : ℝ := Ng * NΔ / √(σ / NΔ)

/-- the endpoint seed at the derived residues `N_g = 1/4` (row 2373, `gluing_number`) and
`N_Δ = 1/(4π)` (row 2496, `green_number`) -/
noncomputable def endpointZ (σ : ℝ) : ℝ := endpointZG (1 / 4) (1 / (4 * π)) σ

/-- **Theorem S8.2 (exact formation–exterior endpoint)**: `N_C^{[form]} = (3/5)4π`,
`N_C^{[ext]} = 2π`; the formation seed is the seed of the chain, `z_form = P.z`, and
`z_ext/z_form = √(N_C^{[form]}/N_C^{[ext]}) = √(6/5)`. -/
theorem endpoint_seed {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    (3 / 5 : ℝ) / (1 / (4 * π)) = 3 / 5 * (4 * π) ∧ (1 / 2 : ℝ) / (1 / (4 * π)) = 2 * π ∧
      endpointZ (3 / 5) = P.z ∧ endpointZ (1 / 2) = 1 / (16 * π) * √(1 / (2 * π)) ∧
      endpointZ (1 / 2) / endpointZ (3 / 5) = √(6 / 5) := by
  have hπ : 0 < π := pi_pos
  have hf : endpointZ (3 / 5) = 1 / (16 * π) * √(5 / (12 * π)) := by
    unfold endpointZ endpointZG
    rw [show (3 / 5 : ℝ) / (1 / (4 * π)) = (5 / (12 * π))⁻¹ by field_simp; ring, Real.sqrt_inv]
    field_simp; norm_num
  have he : endpointZ (1 / 2) = 1 / (16 * π) * √(1 / (2 * π)) := by
    unfold endpointZ endpointZG
    rw [show (1 / 2 : ℝ) / (1 / (4 * π)) = (1 / (2 * π))⁻¹ by field_simp; ring, Real.sqrt_inv]
    field_simp; norm_num
  refine ⟨by field_simp, by field_simp; ring, by rw [hf, P.z_eq h𝒲], he, ?_⟩
  rw [he, hf]
  have h1 : (0 : ℝ) < √(5 / (12 * π)) := Real.sqrt_pos.2 (by positivity)
  have key : √(1 / (2 * π)) = √(6 / 5) * √(5 / (12 * π)) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; field_simp; ring
  rw [key]; field_simp

/-- **Corollary S8.3 (window)**: the return functional at the exterior seed lies in `[125.01135, 125.01136]`. -/
theorem ext_window (z ε q a : ℝ) (hz : z = 1 / (16 * π) * √(1 / (2 * π)))
    (hε : ε = 4 * π ^ 2 * (1 - Real.exp (-z)))
    (hq : q = 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
      (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3))))
    (ha : a = 1 / z - 1 + 2 * z / (1 + z * q)) :
    125.01135 ≤ a ∧ a ≤ 125.01136 := by
  have hp1 : 3.1415926535 < π := by linarith [Real.pi_gt_d20]
  have hp2 : π < 3.1415926536 := by linarith [Real.pi_lt_d20]
  have hπ : 0 < π := pi_pos
  set s := √(1 / (2 * π)) with hs
  have hs1 : 0.3989422803 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hs2 : s ≤ 0.3989422805 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hs0 : 0 < s := by linarith
  have hz' : z = s / (16 * π) := by rw [hz]; ring
  have hz1 : 0.0079367044 ≤ z := by
    rw [hz', le_div_iff₀ (by positivity)]; nlinarith
  have hz2 : z ≤ 0.0079367046 := by
    rw [hz', div_le_iff₀ (by positivity)]; nlinarith
  have hz0 : 0 < z := by linarith
  have hiz : 1 / z = 16 * π / s := by rw [hz']; field_simp
  have hiz1 : 125.9968794 ≤ 1 / z := by
    rw [hiz, le_div_iff₀ hs0]; nlinarith
  have hiz2 : 1 / z ≤ 125.9968797 := by
    rw [hiz, div_le_iff₀ hs0]; nlinarith
  set w := 1 - Real.exp (-z) with hw
  have hw2 : w ≤ z := by have := Real.add_one_le_exp (-z); simp only [hw]; linarith
  have hw1 : z ≤ w * (1 + z) := by
    have h1 := Real.add_one_le_exp z
    have h2 : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp (-z) := Real.exp_pos _
    simp only [hw]; nlinarith
  have hw1' : 0.0078742 ≤ w := by nlinarith
  have hε1 : 0.31086 ≤ ε := by
    rw [hε]
    have : 3.1415926535 ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hp1.le 2
    nlinarith
  have hε2 : ε ≤ 0.31334 := by
    rw [hε]
    have : π ^ 2 ≤ 3.1415926536 ^ 2 := pow_le_pow_left₀ hπ.le hp2.le 2
    have hw0 : 0 ≤ w := by linarith
    nlinarith
  have r2a : 1.41421356 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r2b : √2 ≤ 1.41421357 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have r3a : 1.73205080 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r3b : √3 ≤ 1.73205081 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have t1a : 1.77605 ≤ 3 / (2 - ε) := by rw [le_div_iff₀ (by linarith)]; linarith
  have t1b : 3 / (2 - ε) ≤ 1.77867 := by rw [div_le_iff₀ (by linarith)]; linarith
  have t2a : 0.59581 ≤ 3 / (2 * (2 * √2 - ε)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have t2b : 3 / (2 * (2 * √2 - ε)) ≤ 0.59641 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have t3a : 0.10571 ≤ 1 / (3 * (2 * √3 - ε)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have t3b : 1 / (3 * (2 * √3 - ε)) ≤ 0.10580 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have d2a : 3 / (4 * 1.41421357) ≤ 3 / (4 * √2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
  have d2b : 3 / (4 * √2) ≤ 3 / (4 * 1.41421356) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  have d3a : 1 / (6 * 1.73205081) ≤ 1 / (6 * √3) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
  have d3b : 1 / (6 * √3) ≤ 1 / (6 * 1.73205080) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  set N := 3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε)) with hN
  set D := 3 / 2 + 3 / (4 * √2) + 1 / (6 * √3) with hD
  have hDa : 2.126555 ≤ D := by
    have : (2.126555 : ℝ) ≤ 3 / 2 + 3 / (4 * 1.41421357) + 1 / (6 * 1.73205081) := by norm_num
    linarith
  have hDb : D ≤ 2.126556 := by
    have : 3 / 2 + 3 / (4 * 1.41421356) + 1 / (6 * 1.73205080) ≤ (2.126556 : ℝ) := by norm_num
    linarith
  have hD0 : 0 < D := by linarith
  have hND1 : 1.16505 ≤ N / D := by rw [le_div_iff₀ hD0]; linarith
  have hND2 : N / D ≤ 1.16663 := by rw [div_le_iff₀ hD0]; linarith
  have hq1 : 12.1327 ≤ q := by rw [hq]; linarith
  have hq2 : q ≤ 12.1478 := by rw [hq]; linarith
  have hzq1 : z * q ≤ 0.0079367046 * 12.1478 := by
    have := mul_le_mul hz2 hq2 (by linarith) (by norm_num); linarith
  have hzq2 : 0.0079367044 * 12.1327 ≤ z * q := by
    have := mul_le_mul hz1 hq1 (by norm_num) hz0.le; linarith
  have hden : 0 < 1 + z * q := by linarith
  have hT1 : 0.0144775 ≤ 2 * z / (1 + z * q) := by
    rw [le_div_iff₀ hden]; linarith only [hz1, hzq1]
  have hT2 : 2 * z / (1 + z * q) ≤ 0.0144793 := by
    rw [div_le_iff₀ hden]; linarith only [hz2, hzq2]
  exact ⟨by rw [ha]; linarith only [hiz1, hT1], by rw [ha]; linarith only [hiz2, hT2]⟩

/-- **Corollary S8.3 (dressed exterior endpoint)**: `𝒜_ret(z_form)⁻¹ ∈ [137.035998, 137.036]` (the
formation seed is the chain's, `return_window`) and `𝒜_ret(z_ext)⁻¹ ∈ [125.01135, 125.01136]`,
with the load `4π²(1 − e^{−z})` and the moment `1 + (86/9)R(ε)` of the closure. -/
theorem dressed_endpoint {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) (P : PhaseCarrier 𝒲) :
    (137.035998 ≤ 1 / P.returned ∧ 1 / P.returned ≤ 137.036) ∧
      let z := endpointZ (1 / 2)
      let ε := 4 * π ^ 2 * (1 - Real.exp (-z))
      let q := 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) + 1 / (3 * (2 * √3 - ε))) /
        (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))
      125.01135 ≤ 1 / z - 1 + 2 * z / (1 + z * q) ∧ 1 / z - 1 + 2 * z / (1 + z * q) ≤ 125.01136 := by
  refine ⟨⟨(P.return_window h𝒲).1, (P.return_window h𝒲).2.1⟩, ?_⟩
  intro z ε q
  exact ext_window z ε q _ (endpoint_seed h𝒲 P).2.2.2.1 rfl rfl rfl

/-- the moment of the closure as a function of the load -/
noncomputable def qMom (ε : ℝ) : ℝ := 1 + 86 / 9 * ((3 / (2 - ε) + 3 / (2 * (2 * √2 - ε)) +
  1 / (3 * (2 * √3 - ε))) / (3 / 2 + 3 / (4 * √2) + 1 / (6 * √3)))

/-- **Proposition S8.4 (monotonicity)**: (i) below the pair threshold each summand
`m_k/[k(2√k − ε)]` increases, so the moment is positive and non-decreasing, and so is
`q̂(z) = q(4π²(1 − e^{−z}))` for `0 ≤ z₁ ≤ z₂` with load below `2`; (ii) for `0 < z₁ < z₂` with
`z₁z₂ < 1/2` and `0 < q₁ ≤ q₂`, `B(z) = z⁻¹ − 1 + 2z/(1 + zq)` satisfies `B(z₂) < B(z₁)` (the finite
form of `B' < −1/z² + 2 < 0`); (iii) a non-increasing storage determination gives a non-decreasing
seed. -/
theorem endpoint_monotone :
    (∀ ε₁ ε₂ : ℝ, 0 ≤ ε₁ → ε₁ ≤ ε₂ → ε₂ < 2 → 0 < qMom ε₁ ∧ qMom ε₁ ≤ qMom ε₂) ∧
    (∀ z₁ z₂ : ℝ, 0 ≤ z₁ → z₁ ≤ z₂ → 1 - Real.exp (-z₁) ≤ 1 - Real.exp (-z₂)) ∧
    (∀ z₁ z₂ q₁ q₂ : ℝ, 0 < z₁ → z₁ < z₂ → z₁ * z₂ < 1 / 2 → 0 < q₁ → q₁ ≤ q₂ →
      1 / z₂ - 1 + 2 * z₂ / (1 + z₂ * q₂) < 1 / z₁ - 1 + 2 * z₁ / (1 + z₁ * q₁)) ∧
    (∀ σ₁ σ₂ : ℝ, 0 < σ₂ → σ₂ ≤ σ₁ → endpointZ σ₁ ≤ endpointZ σ₂) := by
  have hπ : 0 < π := pi_pos
  have r2 : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have r3 : (1 : ℝ) < √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun ε₁ ε₂ h0 h12 h2 => ?_, fun z₁ z₂ h0 h12 => ?_, fun z₁ z₂ q₁ q₂ hz1 h12 hzz hq1 hq12 => ?_,
    fun σ₁ σ₂ hσ2 h21 => ?_⟩
  · have hD : 0 < 3 / 2 + 3 / (4 * √2) + 1 / (6 * √3) := by positivity
    have a1 : 0 < 2 - ε₂ := by linarith
    have a2 : 0 < 2 * √2 - ε₂ := by linarith
    have a3 : 0 < 2 * √3 - ε₂ := by linarith
    have m1 : 3 / (2 - ε₁) ≤ 3 / (2 - ε₂) :=
      div_le_div_of_nonneg_left (by norm_num) a1 (by linarith)
    have m2 : 3 / (2 * (2 * √2 - ε₁)) ≤ 3 / (2 * (2 * √2 - ε₂)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have m3 : 1 / (3 * (2 * √3 - ε₁)) ≤ 1 / (3 * (2 * √3 - ε₂)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have p1 : 0 < 3 / (2 - ε₁) := div_pos (by norm_num) (by linarith)
    have p2 : 0 < 3 / (2 * (2 * √2 - ε₁)) := div_pos (by norm_num) (by nlinarith)
    have p3 : 0 < 1 / (3 * (2 * √3 - ε₁)) := div_pos (by norm_num) (by nlinarith)
    unfold qMom
    refine ⟨by positivity, ?_⟩
    have := div_le_div_of_nonneg_right (add_le_add (add_le_add m1 m2) m3) hD.le
    linarith
  · have := Real.exp_le_exp.2 (neg_le_neg h12); linarith
  · have hz2 : 0 < z₂ := by linarith
    have d1 : 0 < 1 + z₁ * q₁ := by positivity
    have d2 : 0 < 1 + z₂ * q₁ := by positivity
    have d2' : 0 < 1 + z₂ * q₂ := by nlinarith
    -- the larger moment lowers the returned term
    have s1 : 2 * z₂ / (1 + z₂ * q₂) ≤ 2 * z₂ / (1 + z₂ * q₁) :=
      div_le_div_of_nonneg_left (by linarith) d2 (by nlinarith)
    -- difference at fixed moment
    have s2 : 2 * z₂ / (1 + z₂ * q₁) - 2 * z₁ / (1 + z₁ * q₁) ≤ 2 * (z₂ - z₁) := by
      have e : 2 * z₂ / (1 + z₂ * q₁) - 2 * z₁ / (1 + z₁ * q₁) =
          2 * (z₂ - z₁) / ((1 + z₂ * q₁) * (1 + z₁ * q₁)) := by field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      have hp1 : 0 ≤ z₂ * q₁ := by positivity
      have hp2 : 0 ≤ z₁ * q₁ := by positivity
      have : 1 ≤ (1 + z₂ * q₁) * (1 + z₁ * q₁) := by nlinarith [mul_nonneg hp1 hp2]
      nlinarith
    have s3 : 1 / z₂ - 1 / z₁ = -((z₂ - z₁) / (z₁ * z₂)) := by field_simp; ring
    have s4 : 2 * (z₂ - z₁) < (z₂ - z₁) / (z₁ * z₂) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · unfold endpointZ endpointZG
    apply div_le_div_of_nonneg_left (by positivity)
    · exact Real.sqrt_pos.2 (by positivity)
    · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h21 (by positivity))

/-- the dressed return as a function of the seed, `𝒜_ret(z)` -/
noncomputable def aRet (z : ℝ) : ℝ := 1 / (1 / z - 1 + 2 * z / (1 + z * qMom (4 * π ^ 2 * (1 - Real.exp (-z)))))

/-- **Proposition S8.4 (bounds on the endpoint interval)**: `0 < z_form`, `z_ext < 0.008`, and for
`0 ≤ z ≤ z_ext` the load `4π²(1 − e^{−z})` stays below `0.32 < 2`. -/
theorem ext_bounds :
    0 < endpointZ (3 / 5) ∧ endpointZ (1 / 2) < 0.008 ∧
      ∀ z, 0 ≤ z → z ≤ endpointZ (1 / 2) → 4 * π ^ 2 * (1 - Real.exp (-z)) < 0.32 := by
  have hπ : 0 < π := pi_pos
  have hp2 : π < 3.1416 := Real.pi_lt_d4
  have hp1 : 3.14 < π := Real.pi_gt_d2
  have hze : endpointZ (1 / 2) < 0.008 := by
    unfold endpointZ endpointZG
    have hs : (2.5 : ℝ) < √((1 / 2) / (1 / (4 * π))) := by
      rw [show (1 / 2 : ℝ) / (1 / (4 * π)) = 2 * π by field_simp; ring]
      exact Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [div_lt_iff₀ (by linarith)]
    have : 1 / 4 * (1 / (4 * π)) < 0.01991 := by
      rw [show 1 / 4 * (1 / (4 * π)) = 1 / (16 * π) by ring, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  refine ⟨by unfold endpointZ endpointZG; positivity, hze, fun z hz0 hz => ?_⟩
  have hw : 1 - Real.exp (-z) ≤ z := by have := Real.add_one_le_exp (-z); linarith
  have hw0 : 0 ≤ 1 - Real.exp (-z) := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hz0); linarith
  have : π ^ 2 < 9.87 := by nlinarith
  nlinarith

/-- **Proposition S8.4 (aligned endpoint family)**: for storage determinations
`1/2 ≤ σ₂ ≤ σ₁ ≤ 3/5`, `𝒜_ret(z(σ₁)) ≤ 𝒜_ret(z(σ₂))`, and every member lies between the two endpoints,
`𝒜_ret(z_form) ≤ 𝒜_ret(z(σ)) ≤ 𝒜_ret(z_ext)`. -/
theorem endpoint_family :
    (∀ σ₁ σ₂ : ℝ, 1 / 2 ≤ σ₂ → σ₂ ≤ σ₁ → σ₁ ≤ 3 / 5 → aRet (endpointZ σ₁) ≤ aRet (endpointZ σ₂)) ∧
      ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 5 →
        aRet (endpointZ (3 / 5)) ≤ aRet (endpointZ σ) ∧ aRet (endpointZ σ) ≤ aRet (endpointZ (1 / 2)) := by
  obtain ⟨hq, hload, hB, hz⟩ := endpoint_monotone
  obtain ⟨hf0, hze, hε⟩ := ext_bounds
  have mono : ∀ σ₁ σ₂ : ℝ, 1 / 2 ≤ σ₂ → σ₂ ≤ σ₁ → σ₁ ≤ 3 / 5 →
      aRet (endpointZ σ₁) ≤ aRet (endpointZ σ₂) := by
    intro σ₁ σ₂ h2 h21 h1
    set z₁ := endpointZ σ₁; set z₂ := endpointZ σ₂
    have hz12 : z₁ ≤ z₂ := hz σ₁ σ₂ (by linarith) h21
    have hz1 : endpointZ (3 / 5) ≤ z₁ := hz (3 / 5) σ₁ (by linarith) h1
    have hz2 : z₂ ≤ endpointZ (1 / 2) := hz σ₂ (1 / 2) (by norm_num) h2
    have p1 : 0 < z₁ := lt_of_lt_of_le hf0 hz1
    have p2 : 0 < z₂ := lt_of_lt_of_le p1 hz12
    set e₁ := 4 * π ^ 2 * (1 - Real.exp (-z₁)); set e₂ := 4 * π ^ 2 * (1 - Real.exp (-z₂))
    have he0 : 0 ≤ e₁ := by
      have := Real.exp_le_one_iff.2 (neg_nonpos.2 p1.le); have := sq_nonneg π; positivity
    have he12 : e₁ ≤ e₂ := by
      have := hload z₁ z₂ p1.le hz12; have := sq_nonneg π; nlinarith
    have he2 : e₂ < 2 := by linarith [hε z₂ p2.le hz2]
    obtain ⟨hq1, hq12⟩ := hq e₁ e₂ he0 he12 he2
    rcases eq_or_lt_of_le hz12 with h | h
    · rw [h]
    · have hzz : z₁ * z₂ < 1 / 2 := by nlinarith
      have hBd := hB z₁ z₂ _ _ p1 h hzz hq1 hq12
      have hBpos : 0 < 1 / z₂ - 1 + 2 * z₂ / (1 + z₂ * qMom e₂) := by
        have hq2 : 0 < qMom e₂ := lt_of_lt_of_le hq1 hq12
        have : 1 < 1 / z₂ := by rw [lt_div_iff₀ p2]; linarith
        have : 0 < 2 * z₂ / (1 + z₂ * qMom e₂) := by positivity
        linarith
      unfold aRet
      exact one_div_le_one_div_of_le hBpos hBd.le
  exact ⟨mono, fun σ h1 h2 => ⟨mono (3 / 5) σ h1 h2 le_rfl, mono σ (1 / 2) le_rfl h1 h2⟩⟩

/-- **Corollary S8.3 (dressed versus rescaled)**: the rescaled value `𝒜_ret(z_form)⁻¹/√(6/5)` exceeds
`125.08`, so it differs from the dressed exterior value, which is below `125.01136`. -/
theorem rescaled_differs (a : ℝ) (ha : 137.035998 ≤ a) : 125.08 < a / √(6 / 5) := by
  have hs : √(6 / 5) < 1.0955 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < √(6 / 5) := Real.sqrt_pos.2 (by norm_num)
  rw [lt_div_iff₀ hs0]; nlinarith

end QEG.PaperIII
