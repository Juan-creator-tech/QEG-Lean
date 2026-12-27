module

public import Mathlib

/-!
# Paper IV, Theorem 4.24: vacuum masses and the global Bogomolny completion

* `higgs_second`: the second derivative of `V̂((v+h)²)` at `h = 0` is `4v²V''(v²)` when `V̂'(v²) = 0`;
* `mass_gate`: `μ_h² = 4v²V''/κ`, `μ_b² = κv²/K`, ratio `4KV''/κ²`, equal masses iff `V'' = κ²/(4K)`;
* `bogomolny_full`, `gradient_minus`: the pointwise Bogomolny identity with its remainder, and the
  conjugate gradient identity;
* `remainder_zero_iff`, `takes_values`, `second_from_left`, `quartic_gate`: part (iii).
-/

@[expose] public section

namespace QEG.PaperIV.BogomolnyCompletion

open Filter Topology Set

theorem higgs_second {W : ℝ → ℝ} {v d2 : ℝ} (hW0 : W (v ^ 2) = 0)
    (hW : HasDerivAt W d2 (v ^ 2)) :
    HasDerivAt (fun h => W ((v + h) ^ 2) * (2 * (v + h))) (4 * v ^ 2 * d2) 0 := by
  have hs : HasDerivAt (fun h : ℝ => (v + h) ^ 2) (2 * v) 0 := by
    have := (hasDerivAt_pow 2 (v + 0)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).const_add v)
    convert this using 1
    · funext h; simp
    · simp
  have h1 : HasDerivAt (fun h : ℝ => W ((v + h) ^ 2)) (d2 * (2 * v)) 0 := by
    have hW' : HasDerivAt W d2 ((fun h : ℝ => (v + h) ^ 2) 0) := by simpa using hW
    exact hW'.comp (0:ℝ) hs
  have h2 : HasDerivAt (fun h : ℝ => 2 * (v + h)) 2 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_add v).const_mul (2:ℝ)
    convert this using 1 <;> simp
  convert h1.mul h2 using 1
  simp [hW0]; ring

theorem takes_values {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {l : Filter X} [l.NeBot]
    {q : X → ℝ} (hq : Continuous q) {x₀ : X} (h0 : q x₀ = 0) {v2 : ℝ} (hlim : Tendsto q l (𝓝 v2))
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < v2) :
    ∃ x, q x = c := by
  obtain ⟨y, hy⟩ := (hlim.eventually (lt_mem_nhds hc)).exists
  have := isPreconnected_univ.intermediate_value (mem_univ x₀) (mem_univ y) hq.continuousOn
  obtain ⟨x, -, hx⟩ := this ⟨by rw [h0]; exact hc0, hy.le⟩
  exact ⟨x, hx⟩

theorem second_from_left {f : ℝ → ℝ} {a b w k : ℝ} (hab : a < w) (hwb : w < b)
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ q ∈ Ioc (w - δ) w, f q = k * (q - w) ^ 2) :
    deriv (deriv f) w = 2 * k := by
  set c := max a (w - δ)
  have hcw : c < w := max_lt hab (by linarith)
  have hopen : IsOpen (Ioo a b) := isOpen_Ioo
  have hd : ContDiffOn ℝ 1 (deriv f) (Ioo a b) := by
    have := hf.derivWithin hopen.uniqueDiffOn (m := 1) (by norm_num)
    exact this.congr (fun x hx => (derivWithin_of_isOpen hopen hx).symm)
  have hdd : ContinuousOn (deriv (deriv f)) (Ioo a b) := by
    have := hd.continuousOn_derivWithin hopen.uniqueDiffOn (by norm_num)
    exact this.congr (fun x hx => (derivWithin_of_isOpen hopen hx).symm)
  have hval : ∀ x ∈ Ioo c w, deriv (deriv f) x = 2 * k := by
    intro x hx
    have hxn : Ioo c w ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
    have e : f =ᶠ[𝓝 x] fun q => k * (q - w) ^ 2 := by
      filter_upwards [hxn] with q hq
      exact heq q ⟨lt_of_le_of_lt (le_max_right _ _) hq.1, hq.2.le⟩
    have e2 : deriv f =ᶠ[𝓝 x] deriv fun q => k * (q - w) ^ 2 := by
      filter_upwards [hxn] with y hy
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_Ioo.mem_nhds hy] with q hq
      exact heq q ⟨lt_of_le_of_lt (le_max_right _ _) hq.1, hq.2.le⟩
    rw [e2.deriv_eq]
    have : deriv (fun q => k * (q - w) ^ 2) = fun q => 2 * k * (q - w) := by
      funext q; simp; ring
    rw [this]; simp
  have hcont : ContinuousAt (deriv (deriv f)) w := hdd.continuousAt (hopen.mem_nhds ⟨hab, hwb⟩)
  have h1 : Tendsto (deriv (deriv f)) (𝓝[Ioo c w] w) (𝓝 (deriv (deriv f) w)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Ioo c w] w).NeBot := right_nhdsWithin_Ioo_neBot hcw
  have h2 : Tendsto (deriv (deriv f)) (𝓝[Ioo c w] w) (𝓝 (2 * k)) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hval x hx).symm)
  exact tendsto_nhds_unique h1 h2

/-- **Vacuum masses** (Thm 4.24(i)): mass terms divided by the gradient and Maxwell coefficients. -/
theorem mass_gate {κ K v V2 : ℝ} (hκ : 0 < κ) (hK : 0 < K) (hv : 0 < v) :
    let μh2 := (4 * v ^ 2 * V2) / κ
    let μb2 := κ * v ^ 2 / K
    μh2 / μb2 = 4 * K * V2 / κ ^ 2 ∧ (μh2 = μb2 ↔ V2 = κ ^ 2 / (4 * K)) := by
  intro μh2 μb2
  have h1 : μh2 / μb2 = 4 * K * V2 / κ ^ 2 := by
    simp only [μh2, μb2]; field_simp
  refine ⟨h1, ?_⟩
  have hb : μb2 ≠ 0 := by simp only [μb2]; positivity
  constructor
  · intro h
    have : μh2 / μb2 = 1 := by rw [h, div_self hb]
    rw [h1] at this; field_simp at this; field_simp; linarith
  · intro h; simp only [μh2, μb2]; rw [h]; field_simp

/-- **Pointwise Bogomolny identity** (Thm 4.24(ii)): with `|DY|² = |D₊Y|² + curl j + Bq`
(`ChargedPlane.bogomolny_gradient`), the energy density splits into two squares, the topological term
`κv²B/2`, the potential remainder and the divergence `κ curl j/2`. -/
theorem bogomolny_full {κ K v q B Vh Dp curl : ℝ} (hK : K ≠ 0) :
    κ / 2 * (Dp + curl + B * q) + K / 2 * B ^ 2 + Vh
      = κ / 2 * Dp + K / 2 * (B - κ / (2 * K) * (v ^ 2 - q)) ^ 2 + κ * v ^ 2 / 2 * B
        + (Vh - κ ^ 2 / (8 * K) * (q - v ^ 2) ^ 2) + κ / 2 * curl := by
  field_simp; ring

/-- **Conjugate gradient identity** (Thm 4.24(ii), opposite orientation), same first-order
variables as `ChargedPlane.bogomolny_gradient`. -/
theorem gradient_minus (y₁ y₂ p₁₁ p₁₂ p₂₁ p₂₂ a₁ a₂ : ℝ) :
    let d₁r := p₁₁ + a₁ * y₂
    let d₁i := p₂₁ - a₁ * y₁
    let d₂r := p₁₂ + a₂ * y₂
    let d₂i := p₂₂ - a₂ * y₁
    let q₁ := 2 * (y₁ * p₁₁ + y₂ * p₂₁)
    let q₂ := 2 * (y₁ * p₁₂ + y₂ * p₂₂)
    (d₁r ^ 2 + d₁i ^ 2 + d₂r ^ 2 + d₂i ^ 2)
      = (d₁r + d₂i) ^ 2 + (d₁i - d₂r) ^ 2
        - (2 * (p₁₁ * p₂₂ - p₂₁ * p₁₂) - a₂ * q₁ + a₁ * q₂) := by
  intro d₁r d₁i d₂r d₂i q₁ q₂
  simp only [d₁r, d₁i, d₂r, d₂i, q₁, q₂]; ring

/-- **Global completion** (Thm 4.24(iii)): the remainder vanishes on `𝒬` iff `V̂` is the
Bogomolny quadratic there. -/
theorem remainder_zero_iff {Vh : ℝ → ℝ} {κ K v2 : ℝ} (Q : Set ℝ) :
    (∀ q ∈ Q, Vh q - κ ^ 2 / (8 * K) * (q - v2) ^ 2 = 0) ↔
      ∀ q ∈ Q, Vh q = κ ^ 2 / (8 * K) * (q - v2) ^ 2 := by
  simp only [sub_eq_zero]

/-- **Quartic potential** (Thm 4.24(iii)–(iv)): for `V̂ = c₄(q-v²)²`, `V'' = 2c₄`, and the global
condition `c₄ = κ²/(8K)` is equivalent to the mass equality `V'' = κ²/(4K)`. -/
theorem quartic_gate {c₄ κ K : ℝ} (hK : K ≠ 0) :
    c₄ = κ ^ 2 / (8 * K) ↔ 2 * c₄ = κ ^ 2 / (4 * K) := by
  constructor <;> intro h
  · rw [h]; field_simp; ring
  · field_simp at h ⊢; linarith

end QEG.PaperIV.BogomolnyCompletion
