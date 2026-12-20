module

public import Mathlib
public import QEG.PaperV.CouplingMapDerivation
public import QEG.Gravity.Master
public import QEG.Gravity.QuarticBeta
public import QEG.Gravity.ShellFactors

/-!
# Paper V: the renormalization-group closure with the trace flow and the quartic drift derived

Supp. Cor. fixed-topology RG closure (`master_flow_v3`).

* `shell_nonneg`, `shellJ`, `quartic_step_derived`: the quartic drift `hustep` from the
  second-order block beta (`beta_signs`, `beta_relative`) and the shell majorant `7/512`, with
  the higher-order remainder bounded relatively by `η`.
* `master_flow_blocked`: `master_flow_v3` with the trace flow `hflow` and the tadpole sign `ht`
  derived from the Gaussian blocking (`massCoeff_blocked`, `vfast_bounds`).
* `master_flow_full`: both together.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QEG.Gravity.QuarticBeta

theorem shell_nonneg (μa μb : ℝ) : 0 ≤ QEG.Gravity.Shell.shell μa μb := by
  unfold QEG.Gravity.Shell.shell QEG.Gravity.Shell.term
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => ?_)
  unfold QEG.Gravity.Shell.freq
  positivity

/-- The shell factors of the block at masses `(μ_τ, μ_S)`. -/
noncomputable def shellJ (μτ μS : ℝ) : Fin 6 → Fin 6 → ℝ :=
  Jp (QEG.Gravity.Shell.shell μτ μτ) (QEG.Gravity.Shell.shell μτ μS)
    (QEG.Gravity.Shell.shell μS μS)

/-- **The quartic drift, derived** (`hustep` of `master_flow_v3`): if the quartic coordinates
`(u_ττ, u_τS, u_SS)` follow the second-order block beta `u' = u + δΛ` (in the chart
`Λ_0000 = 6u_ττ`, `Λ_0011 = u_τS`, `Λ_1111 = 6u_SS`, with the shell factors of the two masses
`μ ≥ 0`) plus a higher-order remainder bounded by `η u`, then within the window
`u_i(0)/2 ≤ u_i ≤ 2u_i(0)` every quartic changes by at most `δ + η` downwards and `η` upwards,
with `δ = 27 R U (7/512)`, `U = 2 max u_i(0)`, `R = 4 max u_i(0)/min u_i(0)`
(`beta_signs`, `beta_relative`, the shell majorant `7/512`). -/
theorem quartic_step_derived (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ) (η : ℝ)
    (hu0 : ∀ i, 0 < u i 0) (hm : ∀ n, 0 ≤ μτ n ∧ 0 ≤ μS n)
    (hρ : ∀ n i, |ρ i n| ≤ η * u i n)
    (hstep : ∀ n,
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n) :
    let M := max (max (u 0 0) (u 1 0)) (u 2 0)
    let m := min (min (u 0 0) (u 1 0)) (u 2 0)
    let δ := 27 * (4 * M / m) * (2 * M) * (7 / 512)
    ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η) := by
  intro M m δ n hw i
  have hm0 : 0 < m := lt_min (lt_min (hu0 0) (hu0 1)) (hu0 2)
  have hmle : ∀ j, m ≤ u j 0 := fun j => by
    fin_cases j
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  have hMge : ∀ j, u j 0 ≤ M := fun j => by
    fin_cases j
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact le_max_right _ _
  have hpos : ∀ j, 0 < u j n := fun j => by linarith [(hw j).1, hu0 j]
  have hU : ∀ j, u j n ≤ 2 * M := fun j => by linarith [(hw j).2, hMge j]
  have hR : ∀ j, 2 * M ≤ (4 * M / m) * u j n := fun j => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
    have h1 := (hw j).1; have h2 := hmle j
    have hM0 : 0 ≤ M := le_trans (hu0 0).le (hMge 0)
    nlinarith
  have hR1 : 1 ≤ 4 * M / m := by
    rw [le_div_iff₀ hm0]; linarith [hmle 0, hMge 0]
  obtain ⟨τ0, τ1⟩ := hm n
  have j1 := shell_nonneg (μτ n) (μτ n); have j2 := shell_nonneg (μτ n) (μS n)
  have j3 := shell_nonneg (μS n) (μS n)
  have k1 := QEG.Gravity.Shell.shell_le_majorant τ0 τ0
  have k2 := QEG.Gravity.Shell.shell_le_majorant τ0 τ1
  have k3 := QEG.Gravity.Shell.shell_le_majorant τ1 τ1
  have hb := beta_relative (u 0 n) (u 1 n) (u 2 n) _ _ _ (2 * M) (4 * M / m) (7 / 512)
    (hpos 0) (hpos 1) (hpos 2) (hU 0) (hU 1) (hU 2) (hR 0) (hR 1) (hR 2) hR1 j1 j2 j3 k1 k2 k3
  have hs := beta_signs (u 0 n) (u 1 n) (u 2 n) _ _ _ (hpos 0).le (hpos 1).le (hpos 2).le j1 j2 j3
  obtain ⟨s0, s1, s2⟩ := hstep n
  have hρi := hρ n i
  rw [abs_le] at hρi
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue] at hρi ⊢
    rw [s0]; unfold shellJ at *; simp only [δ]
    constructor <;> nlinarith [hb.1, hs.1]
  · simp only [Fin.mk_one, Fin.isValue] at hρi ⊢
    rw [s1]; unfold shellJ at *; simp only [δ]
    constructor <;> nlinarith [hb.2.1, hs.2.1]
  · simp only [Fin.reduceFinMk, Fin.isValue] at hρi ⊢
    rw [s2]; unfold shellJ at *; simp only [δ]
    constructor <;> nlinarith [hb.2.2, hs.2.2]

end QEG.Gravity.QuarticBeta

namespace QEG.PaperV.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **The renormalization-group closure with the trace flow derived from the blocking** (Supp. Cor.
fixed-topology RG closure): `master_flow_v3` with its trace-flow hypotheses `hflow` and `ht`
discharged. The trace mass of step `n+1` is the engineering factor times the mass coefficient of
the first-order blocked potential plus the Schur correction `4 s_n`; the fast fields have the
Gaussian moments of covariance `diag(𝔳(μ_τ), 𝔳(μ_S), …)` (Wick, cited); then the tadpole
`t_n = γ₄(3Θ + 18v_τ)` is derived and nonnegative on the window, and the closure follows. -/
theorem master_flow_blocked
    (u : Fin 3 → ℕ → ℝ) (δ η ζ : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (hustep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η))
    (N : ℕ) (hN : (N + 1 : ℕ) * (δ + η) ≤ 1 / 2) (hζη : (1 + η) ^ (N + 1) ≤ ζ)
    (hζ2 : ζ ≤ 11 / 10)
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀)
    (κ : ℝ) (hκ : 0 ≤ κ) (μ μS s : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.Principle.vfast (μ n)) (QEG.Principle.vfast (μS n)))))
    (hwin : ∀ n, -(1 / 2) ≤ μ n ∧ -(1 / 2) ≤ μS n)
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.Gravity.Master.gUp u g₀ n) (QEG.Gravity.Master.gLo u g₀ n) ^ 2)
    (h5 : 10 * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.Gravity.Master.gUp u g₀ n) (QEG.Gravity.Master.gLo u g₀ n) ^ 2) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0) ∧
    (∀ n ≤ N + 1, QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN (QEG.Gravity.Master.gUp u g₀ n)
      (QEG.Gravity.Master.gLo u g₀ n) ≤ 2 * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
      QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  set t : ℕ → ℝ := fun n => QEG.Principle.gammaQEG * QEG.Principle.tadTrace κ (μ n) (μS n)
  have hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n) := fun n => by
    have := hP n
    rw [hflowB n, engineering_mass, massCoeff_blocked (Y n) (hsum n) _ _ _ _ _ _ (hW n)]
    simp only [t, QEG.Principle.tadTrace]; ring
  have ht : ∀ n, 0 ≤ t n := fun n => by
    have h1 := (QEG.Principle.vfast_bounds (hwin n).1).1
    have h2 := (QEG.Principle.vfast_bounds (hwin n).2).1
    have hγ := QEG.Principle.gammaQEG_pos
    simp only [t, QEG.Principle.tadTrace]; positivity
  exact QEG.Gravity.Master.master_flow_v3 u δ η ζ hδ hη hu hustep N hN hζη hζ2 Kp Y2 Y3 Y4 c nN g₀
    hKp hY2 hY3 hY4 hc hnN hg₀ μ t s K hK hflow ht hs h5 hsmall hμ0 R J hJ G hR C hC hG

/-- **The renormalization-group closure with the trace flow and the quartic drift derived**:
`master_flow_v3` with `hflow`, `ht` (from the Gaussian blocking, `master_flow_blocked`) and
`hustep` (from the second-order block beta and the shell majorant, `quartic_step_derived`)
discharged. The quartic drift is `δ = 27 (4M/m)(2M)(7/512)` with `M`, `m` the largest and the
smallest initial quartic; the higher-order quartic remainder enters through its relative bound
`η`, and the Schur corrections through their bounds by `B_N`. -/
theorem master_flow_full
    (u ρ : Fin 3 → ℕ → ℝ) (η ζ : ℝ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (κ : ℝ) (hκ : 0 ≤ κ) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (hρ : ∀ n i, |ρ i n| ≤ η * u i n)
    (hqstep : ∀ n,
      u 0 (n + 1) = u 0 n + QEG.Gravity.QuarticBeta.dLam (QEG.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 0 0 / 6 + ρ 0 n ∧
      u 1 (n + 1) = u 1 n + QEG.Gravity.QuarticBeta.dLam (QEG.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 1 1 + ρ 1 n ∧
      u 2 (n + 1) = u 2 n + QEG.Gravity.QuarticBeta.dLam (QEG.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 1 1 1 1 / 6 + ρ 2 n)
    (N : ℕ)
    (hN : (N + 1 : ℕ) * (27 * (4 * max (max (u 0 0) (u 1 0)) (u 2 0) /
      min (min (u 0 0) (u 1 0)) (u 2 0)) * (2 * max (max (u 0 0) (u 1 0)) (u 2 0)) * (7 / 512) + η)
        ≤ 1 / 2)
    (hζη : (1 + η) ^ (N + 1) ≤ ζ) (hζ2 : ζ ≤ 11 / 10)
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀) (K : ℝ) (hK : 0 ≤ K)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.Principle.vfast (μ n)) (QEG.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.Gravity.Master.gUp u g₀ n) (QEG.Gravity.Master.gLo u g₀ n) ^ 2)
    (h5 : 10 * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.Gravity.Master.gUp u g₀ n) (QEG.Gravity.Master.gLo u g₀ n) ^ 2) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0) ∧
    (∀ n ≤ N + 1, QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN (QEG.Gravity.Master.gUp u g₀ n)
      (QEG.Gravity.Master.gLo u g₀ n) ≤ 2 * QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
      QEG.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  have hustep := QEG.Gravity.QuarticBeta.quartic_step_derived u ρ μ μS η hu hm hρ hqstep
  have hm0 : 0 < min (min (u 0 0) (u 1 0)) (u 2 0) := lt_min (lt_min (hu 0) (hu 1)) (hu 2)
  have hM0 : 0 < max (max (u 0 0) (u 1 0)) (u 2 0) :=
    lt_of_lt_of_le (hu 0) ((le_max_left _ _).trans (le_max_left _ _))
  have hδ : 0 ≤ 27 * (4 * max (max (u 0 0) (u 1 0)) (u 2 0) /
      min (min (u 0 0) (u 1 0)) (u 2 0)) * (2 * max (max (u 0 0) (u 1 0)) (u 2 0)) * (7 / 512) := by
    positivity
  have hwin : ∀ n, -(1 / 2) ≤ μ n ∧ -(1 / 2) ≤ μS n := fun n =>
    ⟨by linarith [(hm n).1], by linarith [(hm n).2]⟩
  exact master_flow_blocked u _ η ζ hδ hη hu hustep N hN hζη hζ2 Kp Y2 Y3 Y4 c nN g₀ hKp hY2 hY3
    hY4 hc hnN hg₀ κ hκ μ μS s K hK Pn hP Y hsum hW hwin hflowB hs h5 hsmall (hm 0).1 R J hJ G hR C
    hC hG

end QEG.PaperV.Blocking
