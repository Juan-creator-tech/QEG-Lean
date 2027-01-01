module

public import QEG.PaperVN.QuarticStep

/-!
# The second-order quartic block beta in the chart (Paper V, Supplement, Prop. S1.41)

With the shell factors `𝒥_ab` (`shellJ`, normalization `1/32` after the retoque of Def. S1.40: Haar overlap `1/64`,
two-propagator factor `1/4`, engineering factor `8` of the block-level quartic), the second-order zero-point shift of
the fast modes is the quartic form of `δΛ = −(S + S' + S'')` (`block_beta_second_order`), and its chart components
are (`dLam_chart`)

  `δΛ_ττττ/6 = −18𝒥_ττu_ττ² − (5/2)𝒥_SSu_τS²`,
  `δΛ_ττii = −2u_τS(3𝒥_ττu_ττ + 2𝒥_τSu_τS + 7𝒥_SSu_SS)`,
  `δΛ_iiii/6 = −½𝒥_ττu_τS² − 26𝒥_SSu_SS²`.

`quartic_beta_step` gives the quartic part of one block step in the chart, and `quartic_beta_decreasing` the sign:
every displayed quadratic beta coefficient decreases a positive coupling.
-/

@[expose] public section

namespace QEG.PaperVN.QuarticBeta

open QEG.N.Gravity.QuarticBeta QEG.PaperVN.BlockBeta QEG.PaperVN.QuarticStep

/-- **The chart components of `δΛ`** for shell factors `Jp j_ττ j_τS j_SS` (`beta_trace`, `beta_mixed`,
`beta_shear`). -/
theorem dLam_chart (utt uts uss jtt jts jss : ℝ) :
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 0 0 / 6 = -18 * jtt * utt ^ 2 - 5 / 2 * jss * uts ^ 2 ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 0 0 1 1 = -2 * uts * (3 * jtt * utt + 2 * jts * uts + 7 * jss * uss) ∧
    dLam (Lam utt uts uss) (Jp jtt jts jss) 1 1 1 1 / 6 = -1 / 2 * jtt * uts ^ 2 - 26 * jss * uss ^ 2 := by
  exact ⟨beta_trace _ _ _ _ _ _, beta_mixed _ _ _ _ _ _, by rw [beta_shear]; ring⟩

/-- **Prop. S1.41**: if one block step changes the effective quartic potential `(1/24)Q(Λ)` by the second-order
zero-point shift of the fast modes plus a remainder in the chart (the terms with three or more quartic insertions),
then the quartic coordinates obey the displayed second-order beta. -/
theorem quartic_beta_step (u0 u1 u2 v0 v1 v2 r0 r1 r2 μτ μS : ℝ)
    (h : ∀ X, 1 / 24 * Qf (Lam v0 v1 v2) X =
      1 / 24 * Qf (Lam u0 u1 u2) X + zp u0 u1 u2 μτ μS X + 1 / 24 * Qf (Lam r0 r1 r2) X) :
    let Jtt := QEG.N.Gravity.Shell.shell μτ μτ
    let Jts := QEG.N.Gravity.Shell.shell μτ μS
    let Jss := QEG.N.Gravity.Shell.shell μS μS
    v0 = u0 - 18 * Jtt * u0 ^ 2 - 5 / 2 * Jss * u1 ^ 2 + r0 ∧
    v1 = u1 - 2 * u1 * (3 * Jtt * u0 + 2 * Jts * u1 + 7 * Jss * u2) + r1 ∧
    v2 = u2 - 1 / 2 * Jtt * u1 ^ 2 - 26 * Jss * u2 ^ 2 + r2 := by
  intro Jtt Jts Jss
  obtain ⟨a, b, c⟩ := step_from_zero_point u0 u1 u2 v0 v1 v2 r0 r1 r2 μτ μS h
  obtain ⟨d0, d1, d2⟩ := dLam_chart u0 u1 u2 Jtt Jts Jss
  have hJ : shellJ μτ μS = Jp Jtt Jts Jss := rfl
  rw [hJ] at a b c
  refine ⟨by rw [a, d0]; ring, by rw [b, d1]; ring, by rw [c, d2]; ring⟩

/-- **Marginal irrelevance**: for nonnegative quartics and shell factors every displayed quadratic beta
coefficient decreases the coupling. -/
theorem quartic_beta_decreasing {u0 u1 u2 jtt jts jss : ℝ} (h0 : 0 ≤ u0) (h1 : 0 ≤ u1) (h2 : 0 ≤ u2)
    (j0 : 0 ≤ jtt) (j1 : 0 ≤ jts) (j2 : 0 ≤ jss) :
    -18 * jtt * u0 ^ 2 - 5 / 2 * jss * u1 ^ 2 ≤ 0 ∧
      -2 * u1 * (3 * jtt * u0 + 2 * jts * u1 + 7 * jss * u2) ≤ 0 ∧
      -1 / 2 * jtt * u1 ^ 2 - 26 * jss * u2 ^ 2 ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_nonneg j0 (sq_nonneg u0), mul_nonneg j2 (sq_nonneg u1)]
  · have : 0 ≤ 3 * jtt * u0 + 2 * jts * u1 + 7 * jss * u2 := by positivity
    nlinarith [mul_nonneg h1 this]
  · nlinarith [mul_nonneg j0 (sq_nonneg u1), mul_nonneg j2 (sq_nonneg u2)]

end QEG.PaperVN.QuarticBeta
