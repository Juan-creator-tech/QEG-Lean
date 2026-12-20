module

public import Mathlib

/-!
# Paper V: completion of partially formalized statements (tenth batch)

* Energy transfer to the two-TT continuum (Thm. `thm:qegsuppTTspectralIRclosure`): `ttDensity`,
  `energy_transfer_pos`, `continuum_share`, `pair_threshold`.
-/

@[expose] public section

open MeasureTheory Set

namespace QEG.PaperV.Partials

/-! ## Energy transfer to the two-TT continuum (Thm. `thm:qegsuppTTspectralIRclosure`) -/

/-- The two-TT absorptive density `ρ'(ω) = ω⁴/(576π² c_T³)`. -/
noncomputable def ttDensity (cT ω : ℝ) : ℝ := ω ^ 4 / (576 * Real.pi ^ 2 * cT ^ 3)

/-- **Positive energy transfer**: above the pair threshold `ω_pair ≥ 0` the integrand
`ω |χ_M|² ρ'(ω) |Ĵ|²` is nonnegative, and it is positive wherever `χ_M Ĵ ≠ 0`; if the source has
spectral weight above the threshold (a set of positive measure where `χ_M Ĵ ≠ 0`), then
`E_TT = ∫_{ω_pair}^∞ ω |χ_M|² ρ' |Ĵ|² dω > 0`. -/
theorem energy_transfer_pos (cT ωp : ℝ) (hc : 0 < cT) (hωp : 0 ≤ ωp) (g : ℝ → ℝ)
    (hg : ∀ ω, 0 ≤ g ω)
    (hint : IntegrableOn (fun ω => ω * ttDensity cT ω * g ω) (Ioi ωp))
    (hw : 0 < volume (Ioi ωp ∩ {ω | g ω ≠ 0})) :
    0 < ∫ ω in Ioi ωp, ω * ttDensity cT ω * g ω := by
  have hπ := Real.pi_pos
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi ωp)] fun ω => ω * ttDensity cT ω * g ω := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
    have : 0 < ω := lt_of_le_of_lt hωp hω
    unfold ttDensity
    exact mul_nonneg (mul_nonneg this.le (by positivity)) (hg ω)
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint]
  rw [Measure.restrict_apply' measurableSet_Ioi]
  refine lt_of_lt_of_le hw (measure_mono ?_)
  rintro ω ⟨hω, hgω⟩
  refine ⟨?_, hω⟩
  simp only [Function.mem_support]
  have : 0 < ω := lt_of_le_of_lt hωp hω
  unfold ttDensity
  have : 0 < ω ^ 4 / (576 * Real.pi ^ 2 * cT ^ 3) := by positivity
  exact mul_ne_zero (mul_ne_zero (by linarith) this.ne') hgω

/-- **Share of the continuum**: with `ρ_sh ≤ (𝒳_bg/6) ρ_m` and `𝒳_bg ≤ λ` (`passive_le_linear`),
`ρ_sh/ρ_m ≤ 𝒳_bg/6 ≤ λ/6`. -/
theorem continuum_share (ρsh ρm X L : ℝ) (hm : 0 < ρm) (h1 : ρsh ≤ X / 6 * ρm) (h2 : X ≤ L) :
    ρsh / ρm ≤ X / 6 ∧ X / 6 ≤ L / 6 := by
  refine ⟨(div_le_iff₀ hm).2 h1, by linarith⟩

/-- **No absorptive support below the pair threshold**: a pair of massless TT quanta of total
momentum `k` has energy at least `c_T k` (triangle inequality `|q| + |k − q| ≥ |k|`). -/
theorem pair_threshold (cT : ℝ) (hc : 0 ≤ cT) {E : Type*} [NormedAddCommGroup E] (k q : E) :
    cT * ‖k‖ ≤ cT * ‖q‖ + cT * ‖k - q‖ := by
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa using norm_add_le q (k - q)) hc

end QEG.PaperV.Partials
