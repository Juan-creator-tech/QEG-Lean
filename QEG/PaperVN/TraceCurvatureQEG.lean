module

public import Mathlib
public import QEG.PaperVN.MemoryVolN
public import QEG.PaperVN.FastPoleCitedN
public import QEG.PaperV.Certified

/-!
# Paper V, Supplement Cor. S1.49 at the QEG values

`trace_curvature_digits` takes the window of `1/4 − μ_{τ,0}/(3ν)` and the value of `16πGc` as
hypotheses. Here they are supplied: the window by the coupled pole orbit of Prop S1.30
(`pole_coupled`, with its cited fast-block inputs) and `16πGc` by CODATA (`b_lambda_value`), with
`c = 299792458`, `L_ref = 1` (metre chart), `ν = ν_QEG`.
-/

@[expose] public section
namespace QEG.PaperVN.TraceCurvatureQEG
open QEG.PaperVN.FastPoleCited QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastCell
  QEG.PaperVN.FastVariational QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet

lemma nu_chart : QEG.N.Principle.nuQEG =
    (1 / (2 * Real.pi * 299792458 * 1 ^ 2)) * (1 / 299792458 ^ 2) ^ 3 / (299792458 * (1 / 299792458 ^ 2)) := by
  unfold QEG.N.Principle.nuQEG QEG.N.Gravity.CarrierInputs.nu
  push_cast; field_simp

/-- **Trace–curvature identity at the QEG values** (Cor. S1.49): the coupled pole orbit has
`0.994268 < (2/3)μ_{τ,0}/(ΛL_ref²) < 0.994270`, with `Λ = 8πGρ_vac/c⁴`. -/
theorem trace_curvature_qeg (hPR : PoleRealization QEG.N.Principle.gammaQEG)
    (hONB : ∀ μτ μS, HermiteONB μτ μS) (hχ : ChiSq6) (hW : QEG.PaperVN.FastWick.StdWick)
    (hSQ : ∀ μτ μS (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (u : Fin 3 → ℝ) (μτ μS : ℝ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS)
      (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS),
      QEG.PaperVN.FastResolvent.FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * QEG.N.Principle.gammaQEG))
    (hFP : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S QEG.N.Principle.gammaQEG)))
      (hb0 : b 0 = vacOne m0τ (m0S QEG.N.Principle.gammaQEG)) (hr : Rec b),
      FeshbachFamilyP b hb0 hr (UP QEG.N.Principle.gammaQEG) (1e7 * QEG.N.Principle.gammaQEG)) :
    ∃ μτ0 : ℝ, 1.5853635e-43 < 1 / 4 - μτ0 / (3 * QEG.N.Principle.nuQEG) ∧
      let c : ℝ := 299792458
      let G : ℝ := 6.67430e-11
      let ρ := 1 / (2 * Real.pi * c * 1 ^ 2)
      let Λ := 8 * Real.pi * G * ρ / c ^ 4
      0.994268 < 2 / 3 * μτ0 / (Λ * 1 ^ 2) ∧ 2 / 3 * μτ0 / (Λ * 1 ^ 2) < 0.994270 := by
  have key : ∀ m : ℝ, 1.5853635e-43 < 1 / 4 - m / (3 * QEG.N.Principle.nuQEG) →
      1 / 4 - m / (3 * QEG.N.Principle.nuQEG) < 1.5853645e-43 →
      let c : ℝ := 299792458
      let G : ℝ := 6.67430e-11
      let ρ := 1 / (2 * Real.pi * c * 1 ^ 2)
      let Λ := 8 * Real.pi * G * ρ / c ^ 4
      0.994268 < 2 / 3 * m / (Λ * 1 ^ 2) ∧ 2 / 3 * m / (Λ * 1 ^ 2) < 0.994270 := by
    intro m h1 h2
    rw [nu_chart] at h1 h2
    obtain ⟨b1, b2, -, -⟩ := QEG.PaperV.b_lambda_value
    exact (QEG.PaperVN.MemoryVolN.trace_curvature_digits (c := 299792458) (L := 1) (G := 6.67430e-11)
      (by norm_num) one_pos (by norm_num) h1 h2).2.2 b1 b2
  obtain ⟨hrW, hν, hγ0, hγ1, Blk, -, x, -, h⟩ := pole_coupled hPR hONB hχ hW hSQ hF hFP
  obtain ⟨-, -, -, ⟨-, -, hT1, hT2⟩, -⟩ := h
  exact ⟨_, hT1, key _ hT1 hT2⟩
end QEG.PaperVN.TraceCurvatureQEG
