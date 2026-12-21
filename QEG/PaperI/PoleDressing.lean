module

public import QEG.PaperI.Symbol

/-!
# Paper I, Theorem «Carrier-determined primitive tensor pole», pole-preserving dressing

A dressing `𝕂_E(k) = z_E q F_E(q)`, `q = q_G(k)`, with `z_E ≠ 0` and `F_E` continuous with
`F_E(0) ≠ 0`, keeps the primitive pole: near `q = 0` its only zero is `q = 0`, and the zero is
simple, with slope `z_E F_E(0)` (`dressing_keeps_pole`).
-/

@[expose] public section

namespace QEG.PaperI

/-- **A pole-preserving dressing keeps the primitive pole and its multiplicity.** -/
theorem dressing_keeps_pole (z : ℝ) (hz : z ≠ 0) (F : ℝ → ℝ) (hF : ContinuousAt F 0)
    (hF0 : F 0 ≠ 0) :
    (∀ᶠ q in nhds (0 : ℝ), z * q * F q = 0 ↔ q = 0) ∧
      HasDerivAt (fun q => z * q * F q) (z * F 0) 0 := by
  refine ⟨?_, ?_⟩
  · have hne : ∀ᶠ q in nhds (0 : ℝ), F q ≠ 0 := hF.eventually_ne hF0
    filter_upwards [hne] with q hq
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · exact absurd h2 hz
        · exact h2
      · exact absurd h1 hq
    · intro h; rw [h]; ring
  · -- `z q F(q) = z F(0) q + z q (F q − F 0)`, and the second term is `o(q)`
    rw [hasDerivAt_iff_tendsto_slope]
    have e : ∀ q, q ≠ 0 → slope (fun q => z * q * F q) 0 q = z * F q := by
      intro q hq
      rw [slope_def_field]; simp; field_simp
    have ht : Filter.Tendsto (fun q => z * F q) (nhdsWithin 0 {0}ᶜ) (nhds (z * F 0)) :=
      ((hF.const_mul z).tendsto).mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (e q hq).symm

end QEG.PaperI
