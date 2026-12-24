module

public import QEG.Gravity.CoeffLemma

/-!
# The fast ground energy, the constant `G < 38` and the relative bound `η_b` (Lemma S-dressed)

The numerical hypotheses `E₀ < 37` and `G < 38` of `CoeffLemma` are derived from their sources.

* `frequency_le`: each fast frequency `√(s + e)`, `s ≤ 3`, `-10⁻⁹⁰ ≤ e ≤ 6·10⁻⁵⁰` (the shear mass is negative), is at most
  `√3 (1 + 10⁻⁵⁰)`.
* `storage_pointwise`: the quartic storage `(κ/4) Σ_c (ξ_cᵀ C ξ_c)²` with `0 ≤ ξᵀCξ ≤ 3|ξ|²` is at
  most `(9κ/4) (Σ_c |ξ_c|²)²`.
* `storage_expectation`: its expectation in a state whose fourth moment is at most `Y₂²`,
  `Y₂ ≤ 43/2`, with `0 ≤ κ ≤ (11/10)·5.228·10⁻⁹⁶`, is below `10⁻⁹⁰`.
* `ground_energy_derived`: by the variational bound with the Gaussian vacuum of the 42 fast
  frequencies, `E₀ < 36.4`.
* `form_ratio`: on the range of `Q`, `⟨H'x,x⟩ ≤ ((1 + E₀)/Δ_b) ⟨(H' - E₀)x, x⟩`; at the carrier
  point the ratio is below `38`.
* `eta_derived`: the form bound of the vertex relative to `H_f'` turns into `η_b < 10⁻¹⁹` relative to
  the gapped operator.
-/

@[expose] public section

namespace QEG.Gravity.EtaDerived

open Real MeasureTheory

/-- **A fast frequency is at most `√3 (1 + 10⁻⁵⁰)`.** -/
theorem frequency_le (s e : ℝ) (hs0 : 0 ≤ s) (hs : s ≤ 3) (he0 : -(1 / 10 ^ 90) ≤ e) (he : e ≤ 6e-50) :
    Real.sqrt (s + e) ≤ Real.sqrt 3 * (1 + 1 / 10 ^ 50) := by
  have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [show Real.sqrt 3 * (1 + 1 / 10 ^ 50) = Real.sqrt (3 * (1 + 1 / 10 ^ 50) ^ 2) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- `21 √3 (1 + 10⁻⁵⁰) + 10⁻⁹⁰ < 36.4`. -/
theorem ground_energy_numeric : 21 * Real.sqrt 3 * (1 + 1 / 10 ^ 50) + 1 / 10 ^ 90 < 36.4 := by
  have h3 : Real.sqrt 3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith

/-- **The quartic storage pointwise.** -/
theorem storage_pointwise {cells ι : Type*} [Fintype cells] [Fintype ι] (κ : ℝ) (hκ : 0 ≤ κ)
    (C : Matrix ι ι ℝ) (hC : ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ (C.mulVec v) ∧ v ⬝ᵥ (C.mulVec v) ≤ 3 * (v ⬝ᵥ v))
    (ξ : cells → ι → ℝ) :
    κ / 4 * ∑ c, (ξ c ⬝ᵥ (C.mulVec (ξ c))) ^ 2 ≤ 9 * κ / 4 * (∑ c, ξ c ⬝ᵥ ξ c) ^ 2 := by
  have hn : ∀ c, 0 ≤ ξ c ⬝ᵥ ξ c := fun c => by
    simpa [dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ c i)
  have h1 : ∑ c, (ξ c ⬝ᵥ (C.mulVec (ξ c))) ^ 2 ≤ ∑ c, 9 * (ξ c ⬝ᵥ ξ c) ^ 2 :=
    Finset.sum_le_sum fun c _ => by
      obtain ⟨h0, h3⟩ := hC (ξ c)
      nlinarith
  have h2 : ∑ c, (ξ c ⬝ᵥ ξ c) ^ 2 ≤ (∑ c, ξ c ⬝ᵥ ξ c) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    calc ∑ c, (ξ c ⬝ᵥ ξ c) ^ 2 = ∑ c, (ξ c ⬝ᵥ ξ c) * (ξ c ⬝ᵥ ξ c) := by simp [sq]
      _ ≤ ∑ c, ∑ d, (ξ c ⬝ᵥ ξ c) * (ξ d ⬝ᵥ ξ d) :=
          Finset.sum_le_sum fun c _ => Finset.single_le_sum
            (f := fun d => (ξ c ⬝ᵥ ξ c) * (ξ d ⬝ᵥ ξ d)) (fun d _ => mul_nonneg (hn c) (hn d))
            (Finset.mem_univ c)
  rw [← Finset.mul_sum] at h1
  calc κ / 4 * ∑ c, (ξ c ⬝ᵥ (C.mulVec (ξ c))) ^ 2 ≤ κ / 4 * (9 * ∑ c, (ξ c ⬝ᵥ ξ c) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ κ / 4 * (9 * (∑ c, ξ c ⬝ᵥ ξ c) ^ 2) := by gcongr
    _ = 9 * κ / 4 * (∑ c, ξ c ⬝ᵥ ξ c) ^ 2 := by ring

/-- **The storage expectation of the Gaussian vacuum is below `10⁻⁹⁰`.** -/
theorem storage_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (h4 : Ω → ℝ) (r2 : Ω → ℝ) (κ Y₂ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ ≤ 11 / 10 * 5.228e-96)
    (hY0 : 0 ≤ Y₂) (hY : Y₂ ≤ 43 / 2) (hpt : ∀ ω, h4 ω ≤ 9 * κ / 4 * r2 ω ^ 2)
    (hi4 : Integrable h4 μ) (hir : Integrable (fun ω => r2 ω ^ 2) μ)
    (hmom : ∫ ω, r2 ω ^ 2 ∂μ ≤ Y₂ ^ 2) :
    ∫ ω, h4 ω ∂μ < 1 / 10 ^ 90 := by
  have h1 : ∫ ω, h4 ω ∂μ ≤ ∫ ω, 9 * κ / 4 * r2 ω ^ 2 ∂μ :=
    integral_mono hi4 (hir.const_mul _) hpt
  rw [integral_const_mul] at h1
  have hY2 : Y₂ ^ 2 ≤ (43 / 2) ^ 2 := pow_le_pow_left₀ hY0 hY 2
  have hk : 0 ≤ 9 * κ / 4 := by positivity
  calc ∫ ω, h4 ω ∂μ ≤ 9 * κ / 4 * ∫ ω, r2 ω ^ 2 ∂μ := h1
    _ ≤ 9 * κ / 4 * (43 / 2) ^ 2 := mul_le_mul_of_nonneg_left (hmom.trans hY2) hk
    _ ≤ 9 * (11 / 10 * 5.228e-96) / 4 * (43 / 2) ^ 2 := by gcongr
    _ < 1 / 10 ^ 90 := by norm_num

/-- **The fast ground energy** (Lemma S-dressed): the variational bound with the Gaussian vacuum,
`E₀ ≤ ½ Σ_j ω_j + ⟨Ω_f, H₄⁽⁰⁾ Ω_f⟩`, over the `42` fast frequencies `ω_j = √(s_j + e_j)`,
`s_j ≤ 3`, `-10⁻⁹⁰ ≤ e_j ≤ 6·10⁻⁵⁰`, gives `E₀ < 36.4`. -/
theorem ground_energy_derived (E₀ s4 : ℝ) (s e : Fin 42 → ℝ) (hs0 : ∀ j, 0 ≤ s j)
    (hs : ∀ j, s j ≤ 3) (he0 : ∀ j, -(1 / 10 ^ 90) ≤ e j) (he : ∀ j, e j ≤ 6e-50) (hs4 : s4 < 1 / 10 ^ 90)
    (hvar : E₀ ≤ (1 / 2) * ∑ j, Real.sqrt (s j + e j) + s4) : E₀ < 36.4 := by
  have hsum : ∑ j, Real.sqrt (s j + e j) ≤ ∑ _j : Fin 42, Real.sqrt 3 * (1 + 1 / 10 ^ 50) :=
    Finset.sum_le_sum fun j _ => frequency_le _ _ (hs0 j) (hs j) (he0 j) (he j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have := ground_energy_numeric
  nlinarith

/-- **The form ratio on the range of `Q`.** With `⟨H'x,x⟩ = ⟨Tx,x⟩ + E₀|x|²`, `T = Q(H' - E₀)Q`
gapped by `Δ ∈ (0, 1]` and `E₀ ≥ 0`, `⟨H'x,x⟩ ≤ ((1 + E₀)/Δ) ⟨Tx,x⟩`. -/
theorem form_ratio (h t n E₀ Δ : ℝ) (hE0 : 0 ≤ E₀) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hn : 0 ≤ n) (hgap : Δ * n ≤ t) (hh : h = t + E₀ * n) : h ≤ (1 + E₀) / Δ * t := by
  have ht : 0 ≤ t := le_trans (mul_nonneg hΔ0.le hn) hgap
  have hn' : n ≤ t / Δ := by rw [le_div_iff₀ hΔ0]; linarith
  rw [hh, div_mul_eq_mul_div, le_div_iff₀ hΔ0]
  have : t * Δ ≤ t := by nlinarith
  nlinarith

/-- **At the carrier point the form ratio is below `38`.** -/
theorem form_ratio_carrier (E₀ Δ : ℝ) (hE0 : 0 ≤ E₀) (hE : E₀ < 36.4)
    (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) : (1 + E₀) / Δ < 38 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  rw [div_lt_iff₀ hΔ0]
  nlinarith

/-- **The relative bound of the vertex** (Lemma S-dressed (e) and the window): if the vertex `V`
obeys `|⟨Vx,x⟩| ≤ a ⟨H'x,x⟩` with `a` the sum of the degree-one and degree-two contributions, and
`⟨H'x,x⟩ = ⟨Tx,x⟩ + E₀|x|²` on the range of `Q` with the gap `Δ ≥ 1 - 10⁻²⁰`, then
`|⟨Vx,x⟩| ≤ η_b ⟨Tx,x⟩` with `η_b < 10⁻¹⁹`. -/
theorem eta_derived (α U κp E₀ Δ v h t n : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 5.4e-48) (hU0 : 0 ≤ U)
    (hU : U < 5e48) (hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * 5.228e-96) (hE0 : 0 ≤ E₀)
    (hE : E₀ < 36.4) (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (hΔ1 : Δ ≤ 1) (hn : 0 ≤ n) (hgap : Δ * n ≤ t)
    (hh : h = t + E₀ * n)
    (hv : |v| ≤ (6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp)) * h) :
    ∃ η, η < 1 / 10 ^ 19 ∧ |v| ≤ η * t := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  set a := 6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp)
  have ha0 : 0 ≤ a := by positivity
  have ht : 0 ≤ t := le_trans (mul_nonneg hΔ0.le hn) hgap
  have hG := form_ratio_carrier E₀ Δ hE0 hE hΔ
  have hfr := form_ratio h t n E₀ Δ hE0 hΔ0 hΔ1 hn hgap hh
  obtain ⟨-, -, heta⟩ := CoeffLemma.eta_carrier α U κp ((1 + E₀) / Δ) hα0 hα hU0 hU hκp0 hκp
    (by positivity) hG
  refine ⟨(1 + E₀) / Δ * a, heta, ?_⟩
  calc |v| ≤ a * h := hv
    _ ≤ a * ((1 + E₀) / Δ * t) := mul_le_mul_of_nonneg_left hfr ha0
    _ = (1 + E₀) / Δ * a * t := by ring

end QEG.Gravity.EtaDerived
