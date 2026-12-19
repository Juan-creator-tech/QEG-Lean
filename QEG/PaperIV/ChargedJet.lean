module

public import Mathlib

/-!
# Paper IV: the charged jet of the stationary reduced energy

Lemma `lem:qegIVv46movingQuartic`, Theorem `thm:qegIVv46oneActionJet`, Lemma `hyp:chargedLorentz`,
Proposition `hyp:AHreduction`:

* `moving_quartic`: the stored energy `Q²/(2a)` along the stationary chart is `q₂²t⁴/(8a₀) + o(t⁴)`;
* `weight_intertwiner`: Schur's lemma for the weight-one charged coordinate (`H_yx = 0`);
* `even_reduced`: the `U(1)`-invariant reduced energy is even and independent of the unit direction;
* `feedback_sign`: the feedback term `-⅛⟨r, H_yy⁻¹r⟩` is nonpositive and vanishes iff `r = 0`;
* `common_cone`: a common principal part `Z_{ab}G^{μν}` gives `κ⁽⁰⁾ = κ_∥ = κ_Π`;
* `plane_storage`: the Riesz-storage part of the plane quartic is `c₄/4`.
-/

@[expose] public section

namespace QEG.PaperIV.ChargedJet
open Complex Filter Topology Matrix

/-- **Quartic coefficient of the moving stored energy** (Lemma `lem:qegIVv46movingQuartic`): if along
the stationary chart `Q(t) = ½q₂t² + t³R(t)` and `a(t) = a₀ + tS(t)` with `R, S` continuous and
`a₀ > 0`, then `Q²/(2a) = q₂²t⁴/(8a₀) + o(t⁴)`. -/
theorem moving_quartic {R S : ℝ → ℝ} (hR : Continuous R) (hS : Continuous S) (q₂ a₀ : ℝ)
    (ha : a₀ ≠ 0) :
    Tendsto (fun t => ((1 / 2 * q₂ * t ^ 2 + t ^ 3 * R t) ^ 2 / (2 * (a₀ + t * S t))) / t ^ 4)
      (𝓝[≠] 0) (𝓝 (q₂ ^ 2 / (8 * a₀))) := by
  have h1 : Tendsto (fun t => (1 / 2 * q₂ + t * R t) ^ 2 / (2 * (a₀ + t * S t))) (𝓝 0)
      (𝓝 (q₂ ^ 2 / (8 * a₀))) := by
    have hn : Continuous (fun t : ℝ => (1 / 2 * q₂ + t * R t) ^ 2) :=
      ((continuous_const.add (continuous_id.mul hR))).pow 2
    have hd : Continuous (fun t : ℝ => 2 * (a₀ + t * S t)) :=
      continuous_const.mul (continuous_const.add (continuous_id.mul hS))
    have hc : ContinuousAt (fun t => (1 / 2 * q₂ + t * R t) ^ 2 / (2 * (a₀ + t * S t))) 0 :=
      hn.continuousAt.div hd.continuousAt (by simpa using ha)
    have hv : (1 / 2 * q₂ + 0 * R 0) ^ 2 / (2 * (a₀ + 0 * S 0)) = q₂ ^ 2 / (8 * a₀) := by
      simp only [zero_mul, add_zero]; field_simp; ring
    rw [← hv]; exact hc.tendsto
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  rw [eq_div_iff (pow_ne_zero 4 ht)]
  have : (1 / 2 * q₂ * t ^ 2 + t ^ 3 * R t) ^ 2 = t ^ 4 * (1 / 2 * q₂ + t * R t) ^ 2 := by ring
  rw [this]; ring

/-- **Schur's lemma for the charged block** (Lemma `lem:qegIVv46movingQuartic`): a real-linear map
`L(x) = αx + βx̄` from the weight-one coordinate to a weight-`k` component, intertwining the
`U(1)` actions, `L(ux) = u^k L(x)` for unit `u`, vanishes unless `k = ±1`. Hence `H_yx = 0` when the
complement has no weight `±1`. -/
theorem weight_intertwiner {α β : ℂ} {k : ℤ} (hk1 : k ≠ 1) (hkm : k ≠ -1)
    (hL : ∀ u x : ℂ, ‖u‖ = 1 → α * (u * x) + β * (starRingEnd ℂ) (u * x) = u ^ k * (α * x + β * (starRingEnd ℂ) x)) :
    α = 0 ∧ β = 0 := by
  -- the two test vectors `x = 1, i` separate the weights `1` and `-1`
  have key : ∀ u : ℂ, ‖u‖ = 1 → α * u = u ^ k * α ∧ β * (starRingEnd ℂ) u = u ^ k * β := by
    intro u hu
    have e1 := hL u 1 hu
    have e2 := hL u I hu
    simp only [mul_one, map_one, map_mul, conj_I] at e1 e2
    constructor
    · linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) (1 / 2 : ℂ) * e1 + (-(1 / 2) * I : ℂ) * e2
    · linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) (1 / 2 : ℂ) * e1 + ((1 / 2) * I : ℂ) * e2
  -- a unit `u` with `u^m ≠ 1`, `m ≠ 0`
  have hexists : ∀ m : ℤ, m ≠ 0 → ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ m ≠ 1 := by
    intro m hm
    refine ⟨Complex.exp (↑(Real.pi / m) * I), by rw [Complex.norm_exp_ofReal_mul_I], ?_⟩
    rw [← Complex.exp_intCast_mul]
    have : (m : ℂ) * (↑(Real.pi / m) * I) = ↑Real.pi * I := by
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨u, hu, hu1⟩ := hexists (k - 1) (sub_ne_zero.mpr hk1)
  obtain ⟨w, hw, hw1⟩ := hexists (k + 1) (by intro h; apply hkm; linarith)
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw
  constructor
  · have h := (key u hu).1
    by_contra hα
    apply hu1
    have : u = u ^ k := by
      have h' : α * u = α * u ^ k := by rw [h, mul_comm]
      exact mul_left_cancel₀ hα h'
    rw [zpow_sub_one₀ hu0, ← this, mul_inv_cancel₀ hu0]
  · have h := (key w hw).2
    have hcw : (starRingEnd ℂ) w = w⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]; simp
    by_contra hβ
    apply hw1
    have : w⁻¹ = w ^ k := by
      rw [hcw] at h
      exact mul_left_cancel₀ hβ (by rw [mul_comm (w ^ k) β] at h; exact h)
    rw [zpow_add_one₀ hw0, ← this, inv_mul_cancel₀ hw0]

/-- **Even and direction-independent reduced energy** (Thm. `thm:qegIVv46oneActionJet`(i)): a function
invariant under the weight-one `U(1)` satisfies `f(te) = f(t)` for every unit `e` and is even. -/
theorem even_reduced {f : ℂ → ℝ} (hf : ∀ u x : ℂ, ‖u‖ = 1 → f (u * x) = f x) (t : ℝ) {e : ℂ}
    (he : ‖e‖ = 1) : f (t * e) = f t ∧ f (-t) = f t := by
  refine ⟨by rw [mul_comm]; exact hf e t he, ?_⟩
  have := hf (-1) t (by simp)
  simpa using this

/-- **Sign of the feedback term** (Thm. `thm:qegIVv46oneActionJet`(i)): for `H_yy` positive definite,
`-⅛⟨r, H_yy⁻¹r⟩ ≤ 0`, with equality exactly when `r = 0`. -/
theorem feedback_sign {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (r : m → ℝ) : -(1 / 8) * (r ⬝ᵥ (H⁻¹ *ᵥ r)) ≤ 0 ∧
      (-(1 / 8) * (r ⬝ᵥ (H⁻¹ *ᵥ r)) = 0 ↔ r = 0) := by
  have hI := hH.inv
  have pos : ∀ x : m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (H⁻¹ *ᵥ x) := fun x hx => by
    simpa using hI.dotProduct_mulVec_pos hx
  refine ⟨?_, ⟨fun h => ?_, fun h => by simp [h]⟩⟩
  · by_cases hr : r = 0
    · simp [hr]
    · nlinarith [pos r hr]
  · by_contra hr
    have := pos r hr
    linarith

/-- **Common cone** (Lemma `hyp:chargedLorentz`): if the principal part of every channel is
`Z_{ab}G^{μν}` with `G = diag(1,-1,-1,-1)` in the history chart, the kinetic, parallel and
transverse forms coincide, so `κ⁽⁰⁾ = κ_∥ = κ_Π = ⟨v_e, Zv_e⟩`. -/
theorem common_cone {m : Type*} [Fintype m] (Z M Gpar Gperp : Matrix m m ℝ)
    (hsymb : ∀ (ω p q : ℝ), ω ^ 2 • M - p ^ 2 • Gpar - q ^ 2 • Gperp = (ω ^ 2 - p ^ 2 - q ^ 2) • Z)
    (v : m → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Z *ᵥ v) ∧ v ⬝ᵥ (Gpar *ᵥ v) = v ⬝ᵥ (Z *ᵥ v) ∧
      v ⬝ᵥ (Gperp *ᵥ v) = v ⬝ᵥ (Z *ᵥ v) := by
  have hM : M = Z := by simpa using hsymb 1 0 0
  have hP : Gpar = Z := by have := hsymb 0 1 0; simp at this; rw [← neg_inj]; simpa using this
  have hQ : Gperp = Z := by have := hsymb 0 0 1; simp at this; rw [← neg_inj]; simpa using this
  exact ⟨by rw [hM], by rw [hP], by rw [hQ]⟩

/-- **Storage part of the plane quartic** (Prop. `hyp:AHreduction`): on `Π_t`,
`c₄Q_src² = c₄(½|Y|²)² = (c₄/4)𝔮²`. -/
theorem plane_storage (c₄ q : ℝ) : c₄ * (1 / 2 * q) ^ 2 = c₄ / 4 * q ^ 2 := by ring

end QEG.PaperIV.ChargedJet
