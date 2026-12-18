module

public import Mathlib
public import QEG.PaperIV.Series

/-!
# Paper IV, Supplemental Material (second part)

* Reducing modes and two-mode dynamical elimination: `two_mode_elimination`, `frequency_quotient`.
* Aligned bound mode and the interface stiffness slope: `aligned_mode`, `interface_K_derivative`.
* Expansion calculus (inverse, square root from an `O(α³)` remainder, uniqueness of
  coefficients): `inv_expansion`, `sqrt_expansion'`, `coeff_unique`.
* Second-order return condition for a canonical muon mode: `muon_second_gate`,
  `muon_gate_fixed_action`.
* Electron normalization in the relative coefficients: `electron_normalization`.
* Primitive director and the electric upper shell: `director_weight`, `director_resolvent`.
* Common centre of the matter representations: `common_centre`.
* Stationary-state counts as global data: `stationary_counts`.
* Overlap algebra (Ginsparg–Wilson and index formula): `overlap_gw`.
* Euler relation of a homogeneous record energy: `euler_homogeneous`.
* Action of a marked mode: `marked_action`.
* Anisotropic scalar-port curvature: `anisotropic_shear_curvature`, `anisotropic_sign`.
* First-order frequency derivative: `eigen_first_order`, `log_frequency_slope`.
* Stationary-energy curvature after elimination (Schur correction): `stationary_schur`.
-/

@[expose] public section

open Real Matrix Filter Topology Asymptotics Set

namespace QEG.PaperIV

/-- Two-mode dynamical elimination: Feshbach function, static stiffness, inertia, lower root. -/
theorem two_mode_elimination {k g l my : ℝ} (hl : 0 < l) (hm : 0 < my) (hkl : g ^ 2 < k * l) (hg : g ≠ 0) :
    let D := fun s : ℝ => k - s - g ^ 2 / (l - my * s)
    (∀ s, l - my * s ≠ 0 → (k - s) * (l - my * s) - g ^ 2 = (l - my * s) * D s) ∧
    D 0 = k - g ^ 2 / l ∧ 0 < k - g ^ 2 / l ∧
    HasDerivAt D (-(1 + g ^ 2 * my / l ^ 2)) 0 ∧ 1 < 1 + g ^ 2 * my / l ^ 2 ∧
    ∃! s, s ∈ Ioo 0 (l / my) ∧ D s = 0 ∧ (∀ s', s' ∈ Ioo 0 (l / my) → D s' = 0 → s' < k - g ^ 2 / l) := by
  intro D
  have hks : 0 < k - g ^ 2 / l := by rw [sub_pos, div_lt_iff₀ hl]; linarith
  have hg2 : 0 < g ^ 2 := by positivity
  -- strict decrease of D on (0, l/my)
  have hdec : ∀ a b, 0 ≤ a → a < b → b < l / my → D b < D a := by
    intro a b ha hab hb
    have hbl : my * b < l := by rwa [lt_div_iff₀ hm, mul_comm] at hb
    have hal : my * a < l := by nlinarith
    simp only [D]
    have : g ^ 2 / (l - my * a) ≤ g ^ 2 / (l - my * b) :=
      div_le_div_of_nonneg_left hg2.le (by linarith) (by nlinarith)
    linarith
  refine ⟨fun s hs => ?_, by simp [D], hks, ?_, ?_, ?_⟩
  · have hc : (l - my * s) * (g ^ 2 / (l - my * s)) = g ^ 2 := by field_simp
    simp only [D]; rw [mul_sub _ (k - s), hc]; ring
  · have h := ((hasDerivAt_id' (0:ℝ)).const_sub k).sub
      (((hasDerivAt_id' (0:ℝ)).const_mul my).const_sub l |>.inv (by simp; exact hl.ne') |>.const_mul (g ^ 2))
    convert h using 1
    · funext s; simp [D, div_eq_mul_inv]
    · have := hl.ne'; simp; field_simp; ring
  · have : 0 < g ^ 2 * my / l ^ 2 := by positivity
    linarith
  · -- existence by IVT on [0, b] with b close to l/my
    have hcont : ContinuousOn D (Ico 0 (l / my)) := by
      intro s hs
      have : l - my * s ≠ 0 := by
        have := hs.2; rw [lt_div_iff₀ hm] at this; nlinarith
      exact (by fun_prop (disch := exact this) : ContinuousAt D s).continuousWithinAt
    -- choose b with D b < 0
    set b := l / my - min (l / (2 * my)) (g ^ 2 / (my * (k + |k| + 1 + l / my))) with hb
    have hpos1 : 0 < l / (2 * my) := by positivity
    have hden : 0 < my * (k + |k| + 1 + l / my) := by
      have : 0 ≤ k + |k| := by linarith [neg_abs_le k]
      positivity
    have hpos2 : 0 < g ^ 2 / (my * (k + |k| + 1 + l / my)) := by positivity
    set δ := min (l / (2 * my)) (g ^ 2 / (my * (k + |k| + 1 + l / my)))
    have hδpos : 0 < δ := lt_min hpos1 hpos2
    have hδ1 : δ ≤ l / (2 * my) := min_le_left _ _
    have hδ2 : δ ≤ g ^ 2 / (my * (k + |k| + 1 + l / my)) := min_le_right _ _
    have hb0 : 0 < b := by
      rw [hb]; have : l / (2 * my) < l / my := by rw [div_lt_div_iff₀ (by positivity) hm]; nlinarith
      linarith
    have hbl : b < l / my := by rw [hb]; linarith
    have hDb : D b < 0 := by
      have hlb : l - my * b = my * δ := by rw [hb]; field_simp; ring
      simp only [D]; rw [hlb]
      have h1 : g ^ 2 / (my * δ) ≥ k + |k| + 1 + l / my := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        rw [le_div_iff₀ hden] at hδ2; nlinarith
      have : k - b < k + |k| + 1 + l / my := by linarith [abs_nonneg k, hb0, div_pos hl hm]
      linarith
    obtain ⟨s, hs, hDs⟩ := intermediate_value_Ioo' hb0.le (hcont.mono (Icc_subset_Ico_right hbl))
      ⟨hDb, by simp only [D]; simp; linarith [hks]⟩
    have hs' : s ∈ Ioo 0 (l / my) := ⟨hs.1, hs.2.trans hbl⟩
    have hlower : ∀ s', s' ∈ Ioo 0 (l / my) → D s' = 0 → s' < k - g ^ 2 / l := by
      intro s' hs'' hD'
      by_contra hge; push Not at hge
      -- D s' = k_stat - s' - g²(1/(l-my s') - 1/l) < 0
      have hbl' : my * s' < l := by have := hs''.2; rw [lt_div_iff₀ hm] at this; linarith
      have : g ^ 2 / l < g ^ 2 / (l - my * s') :=
        div_lt_div_of_pos_left hg2 (by linarith) (by nlinarith [hs''.1])
      simp only [D] at hD'; linarith
    refine ⟨s, ⟨hs', hDs, hlower⟩, fun s' ⟨hs'', hD', _⟩ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hdec s' s hs''.1.le h hs'.2; linarith
    · have := hdec s s' hs'.1.le h hs''.2; linarith

/-- Frequency quotient of two isometric incidences with stiffness quotient `D²`. -/
theorem frequency_quotient {H m Dq : ℝ} (hH : 0 < H) (hm : 0 < m) (hD : 0 < Dq) :
    √(Dq ^ 2 * H / m) / √(H / m) = Dq := by
  rw [mul_div_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hD.le]
  field_simp


/-- Aligned bound mode: `ψ` is an exact eigenvector of `S K_Σ S` with eigenvalue `λ₀ D²`. -/
theorem aligned_mode {V : Type*} [AddCommGroup V] [Module ℝ V] (S P : V →ₗ[ℝ] V) (ψ : V) (μ c a : ℝ)
    (hS : S ψ = μ • ψ) (hP : P ψ = ψ) :
    S (c • (ψ - P ψ + exp (2 * a) • P ψ)) = (c * exp (2 * a) * μ) • ψ ∧
    S (S (c • (ψ - P ψ + exp (2 * a) • P ψ)) ) = (μ ^ 2 * (c * exp (2 * a))) • ψ := by
  have h1 : c • (ψ - P ψ + exp (2 * a) • P ψ) = (c * exp (2 * a)) • ψ := by
    rw [hP, sub_self, zero_add, smul_smul]
  constructor
  · rw [h1, map_smul, hS, smul_smul]
  · rw [h1, map_smul, hS, smul_smul, map_smul, hS, smul_smul]; congr 1; ring

/-- `K_Σ(0) = 1`, `K_Σ'(0) = -2/5 · 1 + 2Π` (scalar coefficients). -/
theorem interface_K_derivative :
    HasDerivAt (fun a : ℝ => (1 - a / 5) / (1 + a / 5)) (-2 / 5) 0 ∧
    HasDerivAt (fun a : ℝ => (1 - a / 5) / (1 + a / 5) * exp (2 * a)) (8 / 5) 0 ∧
    (-2 / 5 : ℝ) + 2 = 8 / 5 := by
  have h1 : HasDerivAt (fun a : ℝ => (1 - a / 5) / (1 + a / 5)) (-2 / 5) 0 := by
    have := ((hasDerivAt_id' (0:ℝ)).div_const 5 |>.const_sub 1).div
      ((hasDerivAt_id' (0:ℝ)).div_const 5 |>.const_add 1) (by norm_num)
    convert this using 1; norm_num
  refine ⟨h1, ?_, by norm_num⟩
  have h2 : HasDerivAt (fun a : ℝ => exp (2 * a)) (exp (2 * 0) * 2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul 2).exp
  convert h1.mul h2 using 1; norm_num

/-- Inverse expansion: if `D = P + O(α³)` with `P(0) = 1` then `1/D = Q + O(α³)` when `PQ - 1 = O(α³)`. -/
lemma inv_expansion {D P Q : ℝ → ℝ} (hD : (fun a => D a - P a) =O[𝓝 0] fun a => a ^ 3)
    (hP : ContinuousAt P 0) (hP0 : P 0 = 1) (hQ : ContinuousAt Q 0)
    (hPQ : (fun a => P a * Q a - 1) =O[𝓝 0] fun a => a ^ 3) :
    (fun a => (D a)⁻¹ - Q a) =O[𝓝 0] fun a => a ^ 3 := by
  have hcube : (fun x : ℝ => x ^ 3) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (continuous_pow 3).continuousAt.isBigO_one ℝ
  have hDt : Tendsto D (𝓝 0) (𝓝 1) := by
    have h1 : Tendsto (fun a => D a - P a) (𝓝 0) (𝓝 0) :=
      hD.trans_tendsto (by simpa using ((continuous_pow 3).tendsto (0:ℝ)))
    have := h1.add (hP0 ▸ hP.tendsto)
    simpa using this
  have hinv : (fun a => (D a)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) :=
    ((hDt.inv₀ one_ne_zero).isBigO_one ℝ)
  have hev : ∀ᶠ a in 𝓝 (0:ℝ), D a ≠ 0 := hDt.eventually_ne one_ne_zero
  have e : ∀ᶠ a in 𝓝 (0:ℝ), (D a)⁻¹ - Q a = (D a)⁻¹ * (-(P a * Q a - 1) - (D a - P a) * Q a) := by
    filter_upwards [hev] with a ha; field_simp; ring
  have h2 : (fun a => -(P a * Q a - 1) - (D a - P a) * Q a) =O[𝓝 0] fun a => a ^ 3 :=
    hPQ.neg_left.sub (by simpa using hD.mul (hQ.isBigO_one ℝ))
  have := (hinv.mul h2).congr' (e.mono fun a h => h.symm) EventuallyEq.rfl
  simpa using this

/-- Uniqueness of second-order coefficients. -/
lemma coeff_unique {c₀ c₁ c₂ : ℝ} (h : (fun a : ℝ => c₀ + c₁ * a + c₂ * a ^ 2) =O[𝓝 0] fun a => a ^ 3) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hcube0 : Tendsto (fun a : ℝ => a ^ 3) (𝓝 0) (𝓝 0) := by simpa using (continuous_pow 3).tendsto (0:ℝ)
  have t0 : Tendsto (fun a : ℝ => c₀ + c₁ * a + c₂ * a ^ 2) (𝓝 0) (𝓝 0) := h.trans_tendsto hcube0
  have hc0 : c₀ = 0 := by
    have : Tendsto (fun a : ℝ => c₀ + c₁ * a + c₂ * a ^ 2) (𝓝 0) (𝓝 (c₀ + c₁ * 0 + c₂ * 0 ^ 2)) :=
      (by fun_prop : Continuous fun a : ℝ => c₀ + c₁ * a + c₂ * a ^ 2).tendsto 0
    simpa using tendsto_nhds_unique this t0
  subst hc0
  -- divide by a on a punctured neighbourhood
  have h1 : (fun a : ℝ => c₁ + c₂ * a) =O[𝓝[≠] 0] fun a => a ^ 2 := by
    have h' := (h.mono nhdsWithin_le_nhds).mul (isBigO_refl (fun a : ℝ => a⁻¹) (𝓝[≠] 0))
    refine (h'.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a ≠ 0 := ha
      field_simp; ring
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a ≠ 0 := ha
      field_simp
  have t1 : Tendsto (fun a : ℝ => c₁ + c₂ * a) (𝓝[≠] 0) (𝓝 0) :=
    h1.trans_tendsto (by simpa using ((continuous_pow 2).tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds)
  have hc1 : c₁ = 0 := by
    have : Tendsto (fun a : ℝ => c₁ + c₂ * a) (𝓝[≠] 0) (𝓝 (c₁ + c₂ * 0)) :=
      ((by fun_prop : Continuous fun a : ℝ => c₁ + c₂ * a).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_nhds_unique this t1
  subst hc1
  have h2 : (fun _ : ℝ => c₂) =O[𝓝[≠] 0] fun a => a := by
    have h' := h1.mul (isBigO_refl (fun a : ℝ => a⁻¹) (𝓝[≠] 0))
    refine (h'.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a ≠ 0 := ha
      field_simp; ring
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a ≠ 0 := ha
      field_simp
  have t2 : Tendsto (fun _ : ℝ => c₂) (𝓝[≠] 0) (𝓝 0) :=
    h2.trans_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ⟨rfl, rfl, tendsto_nhds_unique tendsto_const_nhds t2⟩

/-- Square-root expansion from an `O(α³)` remainder. -/
lemma sqrt_expansion' {q : ℝ → ℝ} (p₁ p₂ : ℝ) (hq : Tendsto q (𝓝 0) (𝓝 1))
    (h : (fun x => q x - (1 + p₁ * x + p₂ * x ^ 2) ^ 2) =O[𝓝 0] fun x => x ^ 3) :
    (fun x => √(q x) - (1 + p₁ * x + p₂ * x ^ 2)) =O[𝓝 0] fun x => x ^ 3 := by
  set P := fun x : ℝ => 1 + p₁ * x + p₂ * x ^ 2
  have hPt : Tendsto P (𝓝 0) (𝓝 1) := by
    have := (by fun_prop : Continuous P).tendsto 0; simpa [P] using this
  have hden : Tendsto (fun x => √(q x) + P x) (𝓝 0) (𝓝 2) := by
    have := ((Real.continuous_sqrt.tendsto 1).comp hq).add hPt; norm_num at this; exact this
  have hinv : (fun x => (√(q x) + P x)⁻¹) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (hden.inv₀ (by norm_num)).isBigO_one ℝ
  have hqpos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < q x := hq.eventually (lt_mem_nhds (by norm_num))
  have hPpos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < P x := hPt.eventually (lt_mem_nhds (by norm_num))
  have e : ∀ᶠ x in 𝓝 (0:ℝ), √(q x) - P x = (√(q x) + P x)⁻¹ * (q x - P x ^ 2) := by
    filter_upwards [hqpos, hPpos] with x hx hPx
    have hsum : 0 < √(q x) + P x := by positivity
    have hsq : √(q x) ^ 2 = q x := Real.sq_sqrt hx.le
    field_simp; nlinarith [hsq]
  have := (hinv.mul h).congr' (e.mono fun x hx => hx.symm) EventuallyEq.rfl
  simpa using this

/-- Second-order return condition for a canonical muon mode. -/
theorem muon_second_gate (X : ℝ → ℝ) :
    (fun a : ℝ => exp (1 * a) * √((1 - a / 5) / (1 + a / 5)) * X a - (1 + 4 / 5 * a + 33 / 25 * a ^ 2))
      =O[𝓝 0] (fun a => a ^ 3) ↔
    (fun a : ℝ => X a - (1 + a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  have hD := interface_characters.2.2
  constructor
  · intro h
    have hinv := inv_expansion hD (by fun_prop) (by norm_num) (Q := fun a => 1 - 4 / 5 * a + 8 / 25 * a ^ 2)
      (by fun_prop) (bigO_cube_of_eq (c := fun a => 64 / 625 * a)
        (by fun_prop) (Eventually.of_forall fun a => by ring))
    have hmul := mul_expansion h hinv (by fun_prop) (by fun_prop)
      (R := fun a => 1 + a ^ 2) (bigO_cube_of_eq (c := fun a => 264 / 625 * a - 4 / 5)
        (by fun_prop) (Eventually.of_forall fun a => by ring))
    have hD0 : ∀ᶠ a in 𝓝 (0:ℝ), exp (1 * a) * √((1 - a / 5) / (1 + a / 5)) ≠ 0 := by
      have hc : ContinuousAt (fun a : ℝ => exp (1 * a) * √((1 - a / 5) / (1 + a / 5))) 0 := by
        fun_prop (disch := norm_num)
      exact hc.eventually_ne (by norm_num)
    refine hmul.congr' (hD0.mono fun a ha => ?_) EventuallyEq.rfl
    show exp (1 * a) * √((1 - a / 5) / (1 + a / 5)) * X a * (exp (1 * a) * √((1 - a / 5) / (1 + a / 5)))⁻¹
      - (1 + a ^ 2) = X a - (1 + a ^ 2)
    rw [mul_comm _ (X a), mul_inv_cancel_right₀ ha]
  · intro h
    exact mul_expansion hD h (by fun_prop) (by fun_prop)
      (bigO_cube_of_eq (c := fun a => 4 / 5 + 8 / 25 * a) (by fun_prop) (Eventually.of_forall fun a => by ring))

/-- At constant action the condition reads `𝒦 = 1 + 2α² + O(α³)`. -/
theorem muon_gate_fixed_action {K : ℝ → ℝ} (hK : ∀ a, 0 ≤ K a) :
    (fun a => √(K a) - (1 + a ^ 2)) =O[𝓝 0] (fun a => a ^ 3) ↔
    (fun a => K a - (1 + 2 * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  constructor
  · intro h
    have := mul_expansion h h (by fun_prop) (by fun_prop) (R := fun a => 1 + 2 * a ^ 2)
      (bigO_cube_of_eq (f := fun a : ℝ => (1 + a ^ 2) * (1 + a ^ 2) - (1 + 2 * a ^ 2)) (c := fun a => a)
        (by fun_prop) (Eventually.of_forall fun a => by ring))
    have e : ∀ a, √(K a) * √(K a) = K a := fun a => Real.mul_self_sqrt (hK a)
    exact this.congr_left fun a => by rw [e]
  · intro h
    have hq : Tendsto K (𝓝 0) (𝓝 1) := by
      have h1 : Tendsto (fun a => K a - (1 + 2 * a ^ 2)) (𝓝 0) (𝓝 0) :=
        h.trans_tendsto (by simpa using (continuous_pow 3).tendsto (0:ℝ))
      have h2 : Tendsto (fun a : ℝ => 1 + 2 * a ^ 2) (𝓝 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun a : ℝ => 1 + 2 * a ^ 2).tendsto 0)
      simpa using h1.add h2
    have h4 : (fun a : ℝ => a ^ 4) =O[𝓝 0] fun a => a ^ 3 :=
      bigO_cube_of_eq (c := fun a => a) (by fun_prop) (Eventually.of_forall fun a => by ring)
    have := sqrt_expansion' 0 1 hq ((h.sub h4).congr_left fun a => by ring)
    exact this.congr_left fun a => by ring

/-- Electron normalization in the relative coefficients. -/
theorem electron_normalization {ae be aμ bμ : ℝ} {εe εμ : ℝ → ℝ}
    (he : εe =O[𝓝 0] fun a => a ^ 3) (hμ : εμ =O[𝓝 0] fun a => a ^ 3) :
    (fun a : ℝ => (1 + aμ * a + bμ * a ^ 2 + εμ a) / (1 + ae * a + be * a ^ 2 + εe a)
      - (1 + 4 / 5 * a + 33 / 25 * a ^ 2)) =O[𝓝 0] (fun a => a ^ 3) ↔
    (aμ - ae = 4 / 5 ∧ bμ - be - 4 / 5 * ae = 33 / 25) := by
  set c₁ := aμ - ae; set c₂ := bμ - be - ae * (aμ - ae)
  have hDe : (fun a => (1 + ae * a + be * a ^ 2 + εe a) - (1 + ae * a + be * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 :=
    he.congr_left fun a => by ring
  have hNe : (fun a => (1 + aμ * a + bμ * a ^ 2 + εμ a) - (1 + aμ * a + bμ * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 :=
    hμ.congr_left fun a => by ring
  have hinv := inv_expansion hDe (by fun_prop) (by simp) (Q := fun a => 1 - ae * a + (ae ^ 2 - be) * a ^ 2)
    (by fun_prop) (bigO_cube_of_eq (c := fun a => a * ae ^ 2 * be - a * be ^ 2 + ae ^ 3 - 2 * ae * be)
      (by fun_prop) (Eventually.of_forall fun a => by ring))
  have hratio := mul_expansion hNe hinv (by fun_prop) (by fun_prop) (R := fun a => 1 + c₁ * a + c₂ * a ^ 2)
    (bigO_cube_of_eq (c := fun a => a * ae ^ 2 * bμ - a * be * bμ + ae ^ 2 * aμ - ae * bμ - aμ * be) (by fun_prop)
      (Eventually.of_forall fun a => by simp only [c₁, c₂]; ring))
  have hr : (fun a : ℝ => (1 + aμ * a + bμ * a ^ 2 + εμ a) / (1 + ae * a + be * a ^ 2 + εe a)
      - (1 + c₁ * a + c₂ * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 :=
    hratio.congr_left fun a => by rw [div_eq_mul_inv]
  constructor
  · intro h
    have hp : (fun a : ℝ => 0 + (c₁ - 4 / 5) * a + (c₂ - 33 / 25) * a ^ 2) =O[𝓝 0] fun a => a ^ 3 :=
      (h.sub hr).congr_left fun a => by ring
    obtain ⟨-, h1, h2⟩ := coeff_unique hp
    have h1' : c₁ = 4 / 5 := by linarith
    refine ⟨h1', ?_⟩
    have : c₂ = 33 / 25 := by linarith
    simp only [c₁, c₂] at h1' this; rw [h1'] at this; linarith
  · rintro ⟨h1, h2⟩
    have hc1 : c₁ = 4 / 5 := h1
    have hc2 : c₂ = 33 / 25 := by
      have : aμ - ae = 4 / 5 := h1
      simp only [c₂]; rw [this]; linarith
    refine hr.congr_left fun a => ?_
    rw [hc1, hc2]

/-- Primitive director and the electric upper shell. -/
theorem director_weight (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    let Q : Matrix (Fin 3) (Fin 3) ℝ := vecMulVec n n - (1 / 3 : ℝ) • 1
    let PQ : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i => n i ^ 2 - 1 / 3
    (Q * Q).trace = 2 / 3 ∧
    (PQ * PQ).trace / (Q * Q).trace = 3 / 2 * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) - 1 / 2 ∧
    0 ≤ 3 / 2 * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) - 1 / 2 ∧ 3 / 2 * (n 0 ^ 4 + n 1 ^ 4 + n 2 ^ 4) - 1 / 2 ≤ 1 := by
  intro Q PQ
  have hQ : (Q * Q).trace = 2 / 3 := by
    simp [Q, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, vecMulVec_apply, Matrix.one_apply]
    nlinarith [hn]
  refine ⟨hQ, ?_, ?_, ?_⟩
  · rw [hQ]; simp [PQ, Matrix.trace, Fin.sum_univ_three, diagonal_mul_diagonal]
    field_simp; nlinarith [hn]
  · nlinarith [sq_nonneg (n 0 ^ 2 - n 1 ^ 2), sq_nonneg (n 1 ^ 2 - n 2 ^ 2), sq_nonneg (n 0 ^ 2 - n 2 ^ 2)]
  · nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 1)),
      mul_nonneg (sq_nonneg (n 1)) (sq_nonneg (n 2)), mul_nonneg (sq_nonneg (n 0)) (sq_nonneg (n 2))]

theorem director_resolvent {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) (u : m → ℝ)
    (hu : u ⬝ᵥ u = 1) (hA : A *ᵥ u = (3 : ℝ) • u) {a : ℝ} (ha : 1 + 3 * a ≠ 0)
    (hinv : IsUnit (1 + a • A).det) :
    u ⬝ᵥ (1 + a • A)⁻¹ *ᵥ u = 1 / (1 + 3 * a) := by
  have h1 : (1 + a • A) *ᵥ u = (1 + 3 * a) • u := by
    rw [add_mulVec, one_mulVec, smul_mulVec, hA, smul_smul, add_smul, one_smul, mul_comm a 3]
  have h2 : (1 + a • A)⁻¹ *ᵥ u = (1 + 3 * a)⁻¹ • u := by
    have := congrArg (fun v => (1 + a • A)⁻¹ *ᵥ ((1 + 3 * a)⁻¹ • v)) h1
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hinv, one_mulVec, smul_smul,
      inv_mul_cancel₀ ha, one_smul] at this
    exact this.symm
  rw [h2, dotProduct_smul, hu, smul_eq_mul, mul_one, one_div]

/-- Common centre of the matter representations: `2t + 3s + q ≡ 0 (mod 6)`. -/
theorem common_centre :
    ∀ x ∈ ([(1, 1, 1), (1, 0, 4), (1, 0, -2), (0, 1, -3), (0, 0, -6), (0, 0, 0), (0, 1, 3)] :
      List (ℤ × ℤ × ℤ)), (2 * x.1 + 3 * x.2.1 + x.2.2) % 6 = 0 := by
  decide

/-- Stationary-state counts as global data: `1 - cos` has a decoupled positive mode and
infinitely many stationary points. -/
theorem stationary_counts (N : ℕ) :
    deriv (deriv fun y : ℝ => 1 - cos y) 0 = 1 ∧
    ∀ k ≤ N, deriv (fun y : ℝ => 1 - cos y) (k * π) = 0 := by
  have hd : deriv (fun y : ℝ => 1 - cos y) = sin := by
    funext y; have := ((hasDerivAt_cos y).const_sub 1); rw [this.deriv]; ring
  refine ⟨by rw [hd, Real.deriv_sin]; simp, fun k _ => ?_⟩
  rw [hd]; exact Real.sin_nat_mul_pi k

/-- Overlap algebra: Ginsparg–Wilson identity and the index formula. -/
theorem overlap_gw {R : Type*} [Ring R] [Algebra ℚ R] (g ε : R) (hg : g * g = 1) (he : ε * ε = 1) (ℓ : ℚ)
    (hℓ : ℓ ≠ 0) :
    let D := ℓ⁻¹ • (1 + g * ε)
    g * D + D * g = ℓ • (D * g * D) ∧ g * (1 - (ℓ / 2) • D) = (1 / 2 : ℚ) • g - (1 / 2 : ℚ) • ε := by
  intro D
  constructor
  · simp only [D, smul_mul_assoc, mul_smul_comm, smul_smul, mul_add, add_mul, one_mul, mul_one]
    have e1 : g * (g * ε) = ε := by rw [← mul_assoc, hg, one_mul]
    have e2 : g * ε * g * (g * ε) = g := by
      rw [show g * ε * g * (g * ε) = g * ε * (g * g) * ε by noncomm_ring, hg, mul_one, mul_assoc, he, mul_one]
    have e3 : g * ε * g * g = g * ε := by rw [mul_assoc, hg, mul_one]
    rw [mul_inv_cancel₀ hℓ, one_smul, e1, e2]; abel
  · simp only [D, mul_sub, mul_one, smul_smul, mul_smul_comm, mul_add, ← mul_assoc, hg, one_mul]
    rw [show ℓ / 2 * ℓ⁻¹ = 1 / 2 by field_simp]
    module

/-- Euler relation of a degree-one homogeneous record energy. -/
theorem euler_homogeneous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {E : V → ℝ}
    {L : V →L[ℝ] ℝ} {p : V} (hE : HasFDerivAt E L p) (hom : ∀ t : ℝ, 0 < t → E (t • p) = t * E p) :
    E p = L p := by
  have h1 : HasDerivAt (fun t : ℝ => E (t • p)) (L p) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • p) p 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const p
    have hE' : HasFDerivAt E L ((1:ℝ) • p) := by rwa [one_smul]
    have := hE'.comp_hasDerivAt (1:ℝ) hl
    exact this
  have h2 : HasDerivAt (fun t : ℝ => t * E p) (E p) 1 := by simpa using (hasDerivAt_id (1:ℝ)).mul_const (E p)
  have heq : (fun t : ℝ => E (t • p)) =ᶠ[𝓝 1] fun t => t * E p := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with t ht using hom t ht
  exact (h1.congr_of_eventuallyEq heq.symm).unique h2 |>.symm

/-- Primitive action and the action of a marked mode. -/
theorem marked_action {A C B J ħ : ℝ} (hJ : J = ħ) :
    J * √(A * C - B ^ 2) = ħ * √(A * C - B ^ 2) := by rw [hJ]

/-- Anisotropic affine curvature on the two marked shear directions (diagonal background). -/
theorem anisotropic_shear_curvature {g₁ g₂ g₃ : ℝ} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) (h3 : g₃ ≠ 0) :
    let Gi : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![g₁⁻¹, g₂⁻¹, g₃⁻¹]
    let h12 : Matrix (Fin 3) (Fin 3) ℝ := (1 / √2) • !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    let h13 : Matrix (Fin 3) (Fin 3) ℝ := (1 / √2) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]
    (Gi * h12).trace = 0 ∧ (Gi * h12 * (Gi * h12)).trace = 1 / (g₁ * g₂) ∧
    (Gi * h13).trace = 0 ∧ (Gi * h13 * (Gi * h13)).trace = 1 / (g₁ * g₃) := by
  intro Gi h12 h13
  have hs : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Gi, h12, h13, Matrix.trace, Fin.sum_univ_three, Matrix.mul_apply, Matrix.diagonal] <;>
    field_simp <;> rw [Real.sq_sqrt (by norm_num)] <;> ring

theorem anisotropic_sign {c₂ c₄ I : ℝ} (h2 : 0 < c₂) (h4 : 0 < c₄) (hI : I < 0) :
    0 < -(2 * c₂ * I + 4 * c₄ * I ^ 3) ∧ 0 < 2 * c₂ + 12 * c₄ * I ^ 2 := by
  constructor
  · have hI' : 0 < -I := by linarith
    have : I ^ 3 < 0 := by
      have : 0 < (-I) ^ 3 := by positivity
      nlinarith
    nlinarith
  · positivity

/-- First-order eigenvalue derivative of a generalized eigenproblem (algebraic core). -/
theorem eigen_first_order {n : Type*} [Fintype n] (K₀ K₁ M₀ M₁ : Matrix n n ℝ) (u₀ u₁ : n → ℝ)
    (l₀ l₁ : ℝ) (hK : K₀ᵀ = K₀) (hM : M₀ᵀ = M₀) (h0 : K₀ *ᵥ u₀ = l₀ • (M₀ *ᵥ u₀))
    (h1 : K₁ *ᵥ u₀ + K₀ *ᵥ u₁ = l₁ • (M₀ *ᵥ u₀) + l₀ • (M₁ *ᵥ u₀) + l₀ • (M₀ *ᵥ u₁))
    (hnorm : u₀ ⬝ᵥ M₀ *ᵥ u₀ = 1) :
    l₁ = u₀ ⬝ᵥ (K₁ - l₀ • M₁) *ᵥ u₀ := by
  have hs : ∀ (A : Matrix n n ℝ), Aᵀ = A → ∀ x y : n → ℝ, x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := by
    intro A hA x y; rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have e := congrArg (u₀ ⬝ᵥ ·) h1
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at e
  have eK : u₀ ⬝ᵥ K₀ *ᵥ u₁ = l₀ * (u₀ ⬝ᵥ M₀ *ᵥ u₁) := by
    rw [hs K₀ hK, h0, dotProduct_smul, smul_eq_mul, hs M₀ hM]
  rw [eK, hnorm] at e
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

theorem log_frequency_slope {l₀ l₁ : ℝ} (hl : 0 < l₀) :
    HasDerivAt (fun t : ℝ => Real.log (√(l₀ + t * l₁))) (l₁ / (2 * l₀)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => l₀ + t * l₁) l₁ 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const l₁).const_add l₀
  have hs := hlin.sqrt (by simp; exact hl.ne')
  have := hs.log (by simp; exact (Real.sqrt_pos.mpr hl).ne')
  convert this using 1
  simp
  rw [div_div, mul_assoc, Real.mul_self_sqrt hl.le]

/-- Stationary-energy curvature after elimination: Schur correction (algebraic core). -/
theorem stationary_schur {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℝ) (hH : H.PosDef)
    (b : n → ℝ) (Eaa : ℝ) :
    let q' := -(H⁻¹ *ᵥ b)
    H *ᵥ q' + b = 0 ∧ Eaa + b ⬝ᵥ q' = Eaa - b ⬝ᵥ H⁻¹ *ᵥ b ∧
    Eaa - b ⬝ᵥ H⁻¹ *ᵥ b ≤ Eaa ∧ (Eaa - b ⬝ᵥ H⁻¹ *ᵥ b = Eaa ↔ b = 0) := by
  intro q'
  have hU : IsUnit H.det := hH.det_pos.ne'.isUnit
  have hHi : H⁻¹.PosDef := hH.inv
  refine ⟨?_, by simp [q', dotProduct_neg]; ring, ?_, ?_⟩
  · simp [q', mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hU]
  · have := hHi.posSemidef.dotProduct_mulVec_nonneg b
    simp at this; linarith
  · constructor
    · intro h
      have h0 : b ⬝ᵥ H⁻¹ *ᵥ b = 0 := by linarith
      by_contra hb
      have := hHi.dotProduct_mulVec_pos hb
      simp at this; linarith
    · rintro rfl; simp

end QEG.PaperIV
