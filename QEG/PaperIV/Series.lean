module

public import Mathlib

/-!
# Paper IV, Sections 10 and 14: the series in the fine-structure coupling

* Expansion toolkit: `bigO_cube_of_eq`, `sqrt_expansion`, `mul_expansion`, `exp_expansion`,
  `frac_identity`, `pow_bigO`, `log_expansion`, `log_comp`, `lin_bigO`.
* Cayley node half-amplitude: `node_series`.
* Core constitutive characters: `coreR`, `core_characters_exact`, `FZ_series`, `FZinv_series`.
* Core and Cayley interface characters: `interface_characters`.
* Muon/electron return ratio and its logarithmic form: `muon_ratio_series`, `muon_log_series`.
* Tau/electron logarithmic form: `tau_log_series`.
* Core weak-boson characters and mixing angle: `zw_dressing`, `core_mixing_angle`, `sw2_series`.
* Scalar-to-`Z` ratio: `higgs_character`, `higgs_ratio`.
-/

@[expose] public section

open Real Filter Topology Asymptotics

namespace QEG.PaperIV

/-- A function that is `x³` times a function continuous at `0` is `O(x³)`. -/
lemma bigO_cube_of_eq {f c : ℝ → ℝ} (hc : ContinuousAt c 0) (h : ∀ᶠ x in 𝓝 (0:ℝ), f x = x ^ 3 * c x) :
    f =O[𝓝 0] fun x => x ^ 3 := by
  have h1 : (fun x => x ^ 3 * c x) =O[𝓝 (0:ℝ)] fun x => x ^ 3 * (1 : ℝ) :=
    (isBigO_refl (fun x : ℝ => x ^ 3) _).mul (hc.isBigO_one ℝ)
  simp only [mul_one] at h1
  exact h1.congr' (h.mono fun x hx => hx.symm) EventuallyEq.rfl

/-- Square-root expansion. -/
lemma sqrt_expansion {q c : ℝ → ℝ} (p₁ p₂ : ℝ) (hq : ContinuousAt q 0) (hq0 : q 0 = 1)
    (hc : ContinuousAt c 0) (h : ∀ᶠ x in 𝓝 (0:ℝ), q x - (1 + p₁ * x + p₂ * x ^ 2) ^ 2 = x ^ 3 * c x) :
    (fun x => √(q x) - (1 + p₁ * x + p₂ * x ^ 2)) =O[𝓝 0] fun x => x ^ 3 := by
  set P := fun x : ℝ => 1 + p₁ * x + p₂ * x ^ 2
  have hP : ContinuousAt P 0 := by fun_prop
  have hs : ContinuousAt (fun x => √(q x)) 0 := Real.continuous_sqrt.continuousAt.comp hq
  have hden : ContinuousAt (fun x => √(q x) + P x) 0 := hs.add hP
  have hden0 : √(q 0) + P 0 ≠ 0 := by simp [P, hq0]
  refine bigO_cube_of_eq (c := fun x => c x / (√(q x) + P x)) (hc.div hden hden0) ?_
  have hqpos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < q x := hq.eventually (lt_mem_nhds (by rw [hq0]; norm_num))
  have hPpos : ∀ᶠ x in 𝓝 (0:ℝ), 0 < P x := hP.eventually (lt_mem_nhds (by simp [P]))
  filter_upwards [hqpos, hPpos, h] with x hx hPx hx3
  have hsum : 0 < √(q x) + P x := by positivity
  have hsq : √(q x) ^ 2 = q x := Real.sq_sqrt hx.le
  rw [mul_div_assoc', ← hx3, eq_div_iff hsum.ne']
  show (√(q x) - P x) * (√(q x) + P x) = q x - P x ^ 2
  nlinarith [hsq]

/-- Product of expansions. -/
lemma mul_expansion {f g P Q R : ℝ → ℝ} (hf : (fun x => f x - P x) =O[𝓝 0] fun x => x ^ 3)
    (hg : (fun x => g x - Q x) =O[𝓝 0] fun x => x ^ 3) (hP : ContinuousAt P 0) (hQ : ContinuousAt Q 0)
    (hR : (fun x => P x * Q x - R x) =O[𝓝 0] fun x => x ^ 3) :
    (fun x => f x * g x - R x) =O[𝓝 0] fun x => x ^ 3 := by
  have hcube : (fun x : ℝ => x ^ 3) =O[𝓝 0] fun _ => (1 : ℝ) :=
    (continuous_pow 3).continuousAt.isBigO_one ℝ
  have hg1 : g =O[𝓝 0] fun _ => (1 : ℝ) := by
    have := (hg.trans hcube).add (hQ.isBigO_one ℝ)
    simpa using this
  have e : (fun x => f x * g x - R x)
      = fun x => (f x - P x) * g x + P x * (g x - Q x) + (P x * Q x - R x) := by funext x; ring
  rw [e]
  have h1 : (fun x => (f x - P x) * g x) =O[𝓝 0] fun x => x ^ 3 := by
    simpa using hf.mul hg1
  have h2 : (fun x => P x * (g x - Q x)) =O[𝓝 0] fun x => x ^ 3 := by
    simpa using (hP.isBigO_one ℝ).mul hg
  exact (h1.add h2).add hR

/-- Second-order exponential expansion at slope `a`. -/
lemma exp_expansion (a : ℝ) :
    (fun x => exp (a * x) - (1 + a * x + a ^ 2 / 2 * x ^ 2)) =O[𝓝 0] fun x => x ^ 3 := by
  have h0 : (fun y => exp y - (1 + y + y ^ 2 / 2)) =O[𝓝 (0:ℝ)] fun y => y ^ 3 := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with y hy
    have hy1 : |y| ≤ 1 := by
      have : |y| < 1 := by simpa [Real.dist_eq] using hy
      exact this.le
    have := Real.exp_bound hy1 (n := 3) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at this
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, one_mul]
    have h18 : (4 : ℝ) / (6 * 3) = 4 / 18 := by norm_num
    rw [h18] at this
    nlinarith [pow_nonneg (abs_nonneg y) 3]
  have ht : Tendsto (fun x : ℝ => a * x) (𝓝 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => a * x) (𝓝 0) (𝓝 (a * 0)) := tendsto_const_nhds.mul tendsto_id
    rwa [mul_zero] at h
  have h1 := h0.comp_tendsto ht
  refine (h1.trans ?_).congr_left fun x => by simp [Function.comp]; ring
  refine IsBigO.of_bound (|a| ^ 3) (Eventually.of_forall fun x => ?_)
  simp [mul_pow]

/-- Clearing one quotient. -/
lemma frac_identity {N D Nc Dc P a : ℝ} (hD : D ≠ 0) (hDc : Dc ≠ 0)
    (h : N * Dc - P * D * Dc = a ^ 3 * Nc * D) : N / D - P = a ^ 3 * (Nc / Dc) := by
  field_simp; linarith [h]

/-- Eventually-nonzero helper near `0`. -/
lemma ev_ne {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) : ∀ᶠ x in 𝓝 (0:ℝ), f x ≠ 0 :=
  hf.eventually_ne h0

/-- Node half-amplitude `ρ_Σ^{-1/2} = 1 - α/5 + α²/50 + O(α³)`. -/
theorem node_series :
    (fun a : ℝ => √((1 - a / 5) / (1 + a / 5)) - (1 + (-1 / 5) * a + (1 / 50) * a ^ 2)) =O[𝓝 0]
      fun a => a ^ 3 := by
  have hq : ∀ a : ℝ, (1 - a / 5) / (1 + a / 5) = (5 - a) / (5 + a) := fun a => by
    rw [show 1 - a / 5 = (5 - a) / 5 by ring, show 1 + a / 5 = (5 + a) / 5 by ring,
      div_div_div_cancel_right₀ (by norm_num : (5:ℝ) ≠ 0)]
  simp only [hq]
  refine sqrt_expansion (c := fun a => -(a ^ 2 - 15 * a + 100) / (2500 * (a + 5))) _ _
    (by fun_prop (disch := norm_num)) (by norm_num) (by fun_prop (disch := norm_num)) ?_
  filter_upwards [ev_ne (f := fun a : ℝ => 5 + a) (by fun_prop) (by norm_num)] with a ha
  exact frac_identity ha (by contrapose! ha; linarith) (by ring)

/-- `r(α) = F_E/F_B` and the two core characters. -/
noncomputable def coreR (a : ℝ) : ℝ := (1 + 5 * a) * (5 + 12 * a) / (5 * (1 + 3 * a) * (1 + 4 * a))

theorem core_characters_exact {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    (1 + a * (6 / (5 * (1 + 2 * a)) + 6 / (5 * (1 + 3 * a)))) / (1 + 2 * a / (1 + 2 * a)) = coreR a ∧
    (1 - 4 * a / (1 + 3 * a))⁻¹ = (1 + 3 * a) / (1 - a) ∧
    1 < (1 + 3 * a) / (1 - a) ∧ 1 < coreR a := by
  have h1 : 0 < 1 - a := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coreR; field_simp; ring
  · have : 1 - 4 * a / (1 + 3 * a) = (1 - a) / (1 + 3 * a) := by field_simp; ring
    rw [this, inv_div]
  · rw [lt_div_iff₀ h1]; linarith
  · unfold coreR; rw [lt_div_iff₀ (by positivity)]; nlinarith

/-- `F_Z = r^{1/2} = 1 + α/5 - 71α²/50 + O(α³)`. -/
theorem FZ_series :
    (fun a : ℝ => √(coreR a) - (1 + (1 / 5) * a + (-71 / 50) * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  refine sqrt_expansion (c := fun a => -(60492 * a ^ 3 + 18247 * a ^ 2 - 88899 * a - 38420) /
      (2500 * (3 * a + 1) * (4 * a + 1))) _ _ (by unfold coreR; fun_prop (disch := norm_num))
    (by simp [coreR]) (by fun_prop (disch := norm_num)) ?_
  filter_upwards [ev_ne (f := fun a : ℝ => 3 * a + 1) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 4 * a + 1) (by fun_prop) (by norm_num)] with a h3 h4
  have h3' : 1 + 3 * a ≠ 0 := by contrapose! h3; linarith
  have h4' : 1 + 4 * a ≠ 0 := by contrapose! h4; linarith
  unfold coreR
  exact frac_identity (by positivity) (by simp [h3, h4]) (by ring)

/-- `F_Z^{-1} = r^{-1/2} = 1 - α/5 + 73α²/50 + O(α³)`. -/
theorem FZinv_series :
    (fun a : ℝ => √((coreR a)⁻¹) - (1 + (-1 / 5) * a + (73 / 50) * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  refine sqrt_expansion (c := fun a => -(319740 * a ^ 3 + 109573 * a ^ 2 + 416625 * a + 206500) /
      (2500 * (5 * a + 1) * (12 * a + 5))) _ _ (by unfold coreR; fun_prop (disch := norm_num))
    (by simp [coreR]) (by fun_prop (disch := norm_num)) ?_
  filter_upwards [ev_ne (f := fun a : ℝ => 5 * a + 1) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 12 * a + 5) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 1 + 3 * a) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 1 + 4 * a) (by fun_prop) (by norm_num)] with a h5 h12 h3 h4
  have h5' : 1 + 5 * a ≠ 0 := by contrapose! h5; linarith
  have h12' : 5 + 12 * a ≠ 0 := by contrapose! h12; linarith
  unfold coreR
  rw [inv_div]
  exact frac_identity (by simp [h5', h12']) (by simp [h5, h12]) (by ring)

/-- Interface gap and the two transported characters. -/
theorem interface_characters :
    (fun a : ℝ => √((coreR a)⁻¹) - √((1 - a / 5) / (1 + a / 5)) - (36 / 25) * a ^ 2) =O[𝓝 0] (fun a => a ^ 3) ∧
    (fun a : ℝ => exp (1 * a) * √((coreR a)⁻¹) - (1 + 4 / 5 * a + 44 / 25 * a ^ 2)) =O[𝓝 0] (fun a => a ^ 3) ∧
    (fun a : ℝ => exp (1 * a) * √((1 - a / 5) / (1 + a / 5)) - (1 + 4 / 5 * a + 8 / 25 * a ^ 2)) =O[𝓝 0]
      (fun a => a ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · have := FZinv_series.sub node_series
    refine this.congr_left fun a => by ring
  · refine mul_expansion (exp_expansion 1) FZinv_series (by fun_prop) (by fun_prop) ?_
    exact bigO_cube_of_eq (c := fun a => 34 / 25 + 73 / 100 * a) (by fun_prop)
      (Eventually.of_forall fun a => by ring)
  · refine mul_expansion (exp_expansion 1) node_series (by fun_prop) (by fun_prop) ?_
    exact bigO_cube_of_eq (c := fun a => -2 / 25 + 1 / 100 * a) (by fun_prop)
      (Eventually.of_forall fun a => by ring)

/-- Muon/electron return ratio: the bracket through second order. -/
theorem muon_ratio_series {ε : ℝ → ℝ} (hε : ε =O[𝓝 0] fun a => a ^ 3) :
    (fun a : ℝ => exp (1 * a) * √((1 - a / 5) / (1 + a / 5)) * (1 + a ^ 2 + ε a)
      - (1 + 4 / 5 * a + 33 / 25 * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  have hg : (fun a : ℝ => (1 + a ^ 2 + ε a) - (1 + a ^ 2)) =O[𝓝 0] fun a => a ^ 3 :=
    hε.congr_left fun a => by ring
  refine mul_expansion interface_characters.2.2 hg (by fun_prop) (by fun_prop) ?_
  exact bigO_cube_of_eq (c := fun a => 4 / 5 + 8 / 25 * a) (by fun_prop)
    (Eventually.of_forall fun a => by ring)

/-- Core weak-boson characters: `m_Z` and `m_W` dressings. -/
theorem zw_dressing :
    (fun a : ℝ => √(coreR a) - (1 + 1 / 5 * a - 71 / 50 * a ^ 2)) =O[𝓝 0] (fun a => a ^ 3) ∧
    (fun a : ℝ => √((coreR a)⁻¹) - (1 - 1 / 5 * a + 73 / 50 * a ^ 2)) =O[𝓝 0] (fun a => a ^ 3) :=
  ⟨FZ_series.congr_left fun a => by ring, FZinv_series.congr_left fun a => by ring⟩

/-- Core mixing angle: `(m_W/m_Z)² = (25/32) r⁻²` and its expansion. -/
theorem core_mixing_angle {a M : ℝ} (hM : 0 < M) (hr : 0 < coreR a) :
    ((5 / 8 * M * √((coreR a)⁻¹)) / ((1 / √2) * M * √(coreR a))) ^ 2 = 25 / 32 * (coreR a)⁻¹ ^ 2 := by
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : √(coreR a) ^ 2 = coreR a := Real.sq_sqrt hr.le
  have hsi : √((coreR a)⁻¹) ^ 2 = (coreR a)⁻¹ := Real.sq_sqrt (inv_pos.mpr hr).le
  have hpos : 0 < √(coreR a) := Real.sqrt_pos.mpr hr
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsi, hs]
  rw [show (1 / √2 : ℝ) ^ 2 = 1 / 2 by rw [div_pow, one_pow, h2]]
  field_simp; ring

theorem sw2_series :
    (fun a : ℝ => 1 - 25 / 32 * (coreR a)⁻¹ ^ 2 - (7 / 32 + 5 / 8 * a - 19 / 4 * a ^ 2)) =O[𝓝 0]
      fun a => a ^ 3 := by
  refine bigO_cube_of_eq (c := fun a => (136800 * a ^ 3 + 150720 * a ^ 2 + 52622 * a + 5715) /
      (8 * (5 * a + 1) ^ 2 * (12 * a + 5) ^ 2)) (by fun_prop (disch := norm_num)) ?_
  filter_upwards [ev_ne (f := fun a : ℝ => 5 * a + 1) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 12 * a + 5) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 1 + 3 * a) (by fun_prop) (by norm_num),
    ev_ne (f := fun a : ℝ => 1 + 4 * a) (by fun_prop) (by norm_num)] with a h5 h12 h3 h4
  have h5' : 1 + 5 * a ≠ 0 := by contrapose! h5; linarith
  have h12' : 5 + 12 * a ≠ 0 := by contrapose! h12; linarith
  unfold coreR
  rw [inv_div, div_pow]
  have := frac_identity (N := 25 / 32 * (5 * (1 + 3 * a) * (1 + 4 * a)) ^ 2)
    (D := ((1 + 5 * a) * (5 + 12 * a)) ^ 2) (Nc := -(136800 * a ^ 3 + 150720 * a ^ 2 + 52622 * a + 5715))
    (Dc := 8 * (5 * a + 1) ^ 2 * (12 * a + 5) ^ 2) (P := 1 - (7 / 32 + 5 / 8 * a - 19 / 4 * a ^ 2)) (a := a)
    (by simp [h5', h12']) (by simp [h5, h12]) (by ring)
  rw [neg_div, mul_neg] at this
  linear_combination -this

/-- Scalar-to-`Z` ratio and the trace character `h_c = F_Z/F_μ`. -/
theorem higgs_character :
    (fun a : ℝ => √(coreR a) * ((1 - a) / (1 + 3 * a)) - (1 - 19 / 5 * a + 489 / 50 * a ^ 2)) =O[𝓝 0]
      fun a => a ^ 3 := by
  have hq : (fun a : ℝ => (1 - a) / (1 + 3 * a) - (1 - 4 * a + 12 * a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
    refine bigO_cube_of_eq (c := fun a => -36 / (1 + 3 * a)) (by fun_prop (disch := norm_num)) ?_
    filter_upwards [ev_ne (f := fun a : ℝ => 1 + 3 * a) (by fun_prop) (by norm_num)] with a h
    exact frac_identity h h (by ring)
  refine mul_expansion FZ_series hq (by fun_prop) (by fun_prop) ?_
  exact bigO_cube_of_eq (c := fun a => -(1076 / 25) * 0 + (-71 / 50 * 12 - 4 * 0) * 0 +
      (12 / 5 + 284 / 50 - 0) + (-71 / 50 * 12) * a) (by fun_prop)
    (Eventually.of_forall fun a => by ring)

theorem higgs_ratio (a : ℝ) :
    √2 / ((1 + 3 * a) / (1 - a)) = √2 * ((1 - a) / (1 + 3 * a)) := by
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- Higher powers are smaller near `0`. -/
lemma pow_bigO {m n : ℕ} (h : m ≤ n) : (fun a : ℝ => a ^ n) =O[𝓝 0] fun a => a ^ m := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with a ha
  have : |a| < 1 := by simpa [Real.dist_eq] using ha
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, one_mul]
  exact pow_le_pow_of_le_one (abs_nonneg a) this.le h

/-- `log(1+u) = u - u²/2 + O(u³)`. -/
lemma log_expansion :
    (fun u : ℝ => Real.log (1 + u) - (u - u ^ 2 / 2)) =O[𝓝 0] fun u => u ^ 3 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1 / 2)] with u hu
  have hu' : |u| < 1 / 2 := by simpa [Real.dist_eq] using hu
  have h := Real.abs_log_sub_add_sum_range_le (show |-u| < 1 by rw [abs_neg]; linarith) 2
  simp [Finset.sum_range_succ, abs_neg] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have e : Real.log (1 + u) - (u - u ^ 2 / 2) = -u + u ^ 2 / (1 + 1) + Real.log (1 + u) := by ring
  rw [e]
  refine h.trans ?_
  have h3 := pow_nonneg (abs_nonneg u) 3
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - |u|) by linarith) h3]

/-- Composition: if `u = O(a)` then `log(1+u) - (u - u²/2) = O(a³)`. -/
lemma log_comp {u : ℝ → ℝ} (hu : u =O[𝓝 0] fun a => a) :
    (fun a => Real.log (1 + u a) - (u a - u a ^ 2 / 2)) =O[𝓝 0] fun a => a ^ 3 := by
  have hu0 : Tendsto u (𝓝 0) (𝓝 0) := hu.trans_tendsto tendsto_id
  exact (log_expansion.comp_tendsto hu0).trans (hu.pow 3)

/-- The scaled argument `c a` is `O(a)`. -/
lemma lin_bigO (c : ℝ) : (fun a : ℝ => c * a) =O[𝓝 0] fun a => a :=
  IsBigO.of_bound |c| (Eventually.of_forall fun a => by simp [abs_mul])

/-- Logarithmic form of the muon/electron ratio: `α − artanh(α/5) + log(1+α²+O(α³)) = 4α/5 + α² + O(α³)`. -/
theorem muon_log_series {ε : ℝ → ℝ} (hε : ε =O[𝓝 0] fun a => a ^ 3) :
    (fun a : ℝ => a - (1 / 2) * (Real.log (1 + (1 / 5) * a) - Real.log (1 + (-1 / 5) * a))
      + Real.log (1 + (a ^ 2 + ε a)) - (4 / 5 * a + a ^ 2)) =O[𝓝 0] fun a => a ^ 3 := by
  have hu2 : (fun a : ℝ => a ^ 2 + ε a) =O[𝓝 0] fun a => a ^ 2 :=
    (isBigO_refl _ _).add (hε.trans (pow_bigO (by norm_num)))
  have hu1 : (fun a : ℝ => a ^ 2 + ε a) =O[𝓝 0] fun a => a :=
    hu2.trans (by simpa using (pow_bigO (m := 1) (n := 2) (by norm_num)))
  have L1 := log_comp (lin_bigO (1 / 5))
  have L2 := log_comp (lin_bigO (-1 / 5))
  have L3 := log_comp hu1
  have hsq : (fun a : ℝ => (a ^ 2 + ε a) ^ 2) =O[𝓝 0] fun a => a ^ 3 := by
    have := hu2.pow 2
    exact this.trans (by simpa [← pow_mul] using (pow_bigO (m := 3) (n := 4) (by norm_num)))
  have key := ((L2.sub L1).const_mul_left (1 / 2)).add (L3.add (hε.sub (hsq.const_mul_left (1 / 2))))
  refine key.congr_left fun a => ?_
  ring

/-- Logarithmic form of the tau/electron ratio. -/
theorem tau_log_series {ε : ℝ → ℝ} (hε : ε =O[𝓝 0] fun a => a ^ 3) :
    (fun a : ℝ => 4 / 3 * a - Real.log (1 + (a / (18 * π) + a ^ 2 / (162 * π ^ 2) + ε a))
      - ((4 / 3 - 1 / (18 * π)) * a - a ^ 2 / (216 * π ^ 2))) =O[𝓝 0] fun a => a ^ 3 := by
  have hpi := pi_pos
  set d₁ := 1 / (18 * π); set d₂ := 1 / (162 * π ^ 2)
  have hv : (fun a : ℝ => a / (18 * π) + a ^ 2 / (162 * π ^ 2)) =O[𝓝 0] fun a => a := by
    have h2 : (fun a : ℝ => a ^ 2 / (162 * π ^ 2)) =O[𝓝 0] fun a => a :=
      ((pow_bigO (m := 1) (n := 2) (by norm_num)).const_mul_left (1 / (162 * π ^ 2))).congr
        (fun a => by ring) (fun a => by ring)
    exact ((lin_bigO (1 / (18 * π))).congr_left fun a => by ring).add h2
  have hε1 : ε =O[𝓝 0] fun a => a := hε.trans (by simpa using (pow_bigO (m := 1) (n := 3) (by norm_num)))
  have hu : (fun a : ℝ => a / (18 * π) + a ^ 2 / (162 * π ^ 2) + ε a) =O[𝓝 0] fun a => a := hv.add hε1
  have L := log_comp hu
  have hbounded : (fun a : ℝ => a / (18 * π) + a ^ 2 / (162 * π ^ 2) + ε a) =O[𝓝 0] fun _ => (1 : ℝ) :=
    hu.trans ((continuous_id.continuousAt (x := (0:ℝ))).isBigO_one ℝ)
  have hεv : (fun a : ℝ => (2 * (a / (18 * π) + a ^ 2 / (162 * π ^ 2)) + ε a) * ε a) =O[𝓝 0]
      fun a => a ^ 3 := by
    have hb : (fun a : ℝ => 2 * (a / (18 * π) + a ^ 2 / (162 * π ^ 2)) + ε a) =O[𝓝 0] fun _ => (1 : ℝ) :=
      ((hv.const_mul_left 2).add hε1).trans ((continuous_id.continuousAt (x := (0:ℝ))).isBigO_one ℝ)
    simpa using hb.mul hε
  have hpoly : (fun a : ℝ => a ^ 3 * (d₁ * d₂ + d₂ ^ 2 / 2 * a)) =O[𝓝 0] fun a => a ^ 3 :=
    bigO_cube_of_eq (c := fun a => d₁ * d₂ + d₂ ^ 2 / 2 * a) (by fun_prop)
      (Eventually.of_forall fun a => by ring)
  have key := (L.neg_left.add (hε.neg_left)).add ((hεv.const_mul_left (1 / 2)).add hpoly)
  refine key.congr_left fun a => ?_
  simp only [d₁, d₂]; field_simp; ring

end QEG.PaperIV
