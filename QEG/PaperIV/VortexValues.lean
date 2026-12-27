module

public import QEG.PaperIV.CriticalVortex
public import QEG.PaperIV.BogomolnyCompletion

/-!
# Paper IV, Theorem 4.24(iii): the critical vortex takes every amplitude in `[0, v²)`

`vortex_takes_values`: the physical critical vortex has a zero (cited `JaffeTaubesZero`) and
`|Y|² → v²` at infinity (cited `JaffeTaubesDecay`, via `vortex_decay`), so by
`BogomolnyCompletion.takes_values` it takes every value in `[0, v²)`.
-/

@[expose] public section

namespace QEG.PaperIV.VortexValues

open Filter Topology MeasureTheory QEG.Cited QEG.PaperIV.Vortex

/-- **Amplitudes of the critical vortex** (Thm 4.24(iii)). -/
theorem vortex_takes_values (hJD : JaffeTaubesDecay) (hZ : JaffeTaubesZero) (P : CriticalData)
    {G : AHField} (hG : G.Smooth) (hE : Integrable (P.density G)) (hB : P.BogomolnyPlus G)
    (hflux : G.flux ≠ 0) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < P.v ^ 2) : ∃ x, G.q x = c := by
  set F := P.unscale G
  have hFs : F.Smooth := P.smooth_unscale hG
  have hFr := hFs.regular
  have hGF : scale P.c P.v F = G := P.scale_unscale G
  have hFE : F.FiniteEnergy := (P.integrable_scale_iff hFr).mp (by rw [hGF]; exact hE)
  have hFB : F.BogomolnyPlus := (P.bogomolny_scale hFr).mp (by rw [hGF]; exact hB)
  have hFf : F.flux ≠ 0 := by rw [← P.flux_scale hFr, hGF]; exact hflux
  obtain ⟨x₀, hx₀⟩ := hZ F hFs hFE hFB hFf
  have hq : ∀ x, G.q x = P.v ^ 2 * F.q (P.c • x) := by
    intro x; have := (scale_parts P.c P.v F hFr x).2.2.2.2.2; rw [hGF] at this; exact this
  have hzero : G.q (P.c⁻¹ • x₀) = 0 := by
    rw [hq, smul_smul, mul_inv_cancel₀ P.hc.ne', one_smul, hx₀, mul_zero]
  have hcont : Continuous G.q := (AHField.continuous_parts G hG.regular).2.2.2.2.2
  obtain ⟨C, hC⟩ := P.vortex_decay hJD hG hE hB (ε := 1 / 2) (by norm_num) (by norm_num)
  have hlim : Tendsto G.q (cocompact _) (𝓝 (P.v ^ 2)) := by
    have hn := tendsto_norm_cocompact_atTop (E := E2)
    have hexp : Tendsto (fun x : E2 => P.v ^ 2 * C * Real.exp (-(1 - 1 / 2) * P.c * ‖x‖))
        (cocompact _) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => Real.exp (-(1 - 1 / 2) * P.c * t)) atTop (𝓝 0) := by
        have ha : 0 < (1 - 1 / 2) * P.c := by have := P.hc; positivity
        refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)).congr
          (fun t => ?_)
        simp only [Function.comp, id]; congr 1; ring
      simpa using (this.comp hn).const_mul (P.v ^ 2 * C)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hexp
    rw [Real.norm_eq_abs, abs_sub_comm]; exact (hC x).1
  exact QEG.PaperIV.BogomolnyCompletion.takes_values hcont hzero hlim hc0 hc

end QEG.PaperIV.VortexValues
