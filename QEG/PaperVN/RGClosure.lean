module

public import Mathlib
public import QEG.PaperVN.CouplingMapDerivation
public import QEG.N.Gravity.Master
public import QEG.N.Gravity.QuarticBeta
public import QEG.N.Gravity.ShellFactors
public import QEG.N.Gravity.Remainder
public import QEG.N.Principle.Flow
public import QEG.PaperVN.WindowMargin

/-!
# Paper V: the renormalization-group closure with the trace flow and the quartic drift derived

Supp. Cor. fixed-topology RG closure (`master_flow_v3`).

* `shell_nonneg`, `shellJ`, `quartic_step_derived`: the quartic drift `hustep` from the
  second-order block beta (`beta_signs`, `beta_relative`) and the shell majorant `7/512`, with
  the higher-order remainder bounded relatively by `η`.
* `master_flow_blocked`: `master_flow_v3` with the trace flow `hflow` and the tadpole sign `ht`
  derived from the Gaussian blocking (`massCoeff_blocked`, `vfast_bounds`).
* `master_flow_full`: both together.
* `master_flow_carrier`: at the carrier point, with the initial ray `(9γ₄, 6γ₄, γ₄)` and `η ≤ 10⁻¹²⁰`,
  the window holds over at least `143` steps (`carrier_window`) and the irrelevant contraction
  `|J_k| ≤ 1/4` follows from the engineering factor.
* `BNrun`, `BNrun_carrier`, `master_flow_carrier_point`: with the concrete constants of `B_N`, the
  small-cell conditions `10B₀ < 1` and `4𝔎B₀² < (1-B₀)μ₀` follow from the window margin
  `B₀ ≤ 6.64·10⁻⁴⁶` for `𝔎 ≤ 10³⁰`, `μ₀ ≥ 6.5·10⁻⁵²`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QEG.N.Gravity.QuarticBeta

theorem shell_nonneg (μa μb : ℝ) : 0 ≤ QEG.N.Gravity.Shell.shell μa μb := by
  unfold QEG.N.Gravity.Shell.shell QEG.N.Gravity.Shell.term
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => ?_)
  unfold QEG.N.Gravity.Shell.freq
  positivity

/-- The shell factors of the block at masses `(μ_τ, μ_S)`. -/
noncomputable def shellJ (μτ μS : ℝ) : Fin 6 → Fin 6 → ℝ :=
  Jp (QEG.N.Gravity.Shell.shell μτ μτ) (QEG.N.Gravity.Shell.shell μτ μS)
    (QEG.N.Gravity.Shell.shell μS μS)

/-- **The quartic drift, derived** (`hustep` of `master_flow_v3`): if the quartic coordinates
`(u_ττ, u_τS, u_SS)` follow the second-order block beta `u' = u + δΛ` (in the chart
`Λ_0000 = 6u_ττ`, `Λ_0011 = u_τS`, `Λ_1111 = 6u_SS`, with the shell factors of the two masses
`μ ≥ 0`) plus a higher-order remainder bounded by `η u` inside the window, then within the window
`u_i(0)/2 ≤ u_i ≤ 2u_i(0)` every quartic changes by at most `δ + η` downwards and `η` upwards,
with `δ = 27 R U (7/512)`, `U = 2 max u_i(0)`, `R = 4 max u_i(0)/min u_i(0)`
(`beta_signs`, `beta_relative`, the shell majorant `7/512`). -/
theorem quartic_step_derived (u ρ : Fin 3 → ℕ → ℝ) (μτ μS : ℕ → ℝ) (η : ℝ)
    (hu0 : ∀ i, 0 < u i 0) (hm : ∀ n, 0 ≤ μτ n ∧ 0 ≤ μS n)
    (hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) → ∀ i, |ρ i n| ≤ η * u i n)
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
  have k1 := QEG.N.Gravity.Shell.shell_le_majorant τ0 τ0
  have k2 := QEG.N.Gravity.Shell.shell_le_majorant τ0 τ1
  have k3 := QEG.N.Gravity.Shell.shell_le_majorant τ1 τ1
  have hb := beta_relative (u 0 n) (u 1 n) (u 2 n) _ _ _ (2 * M) (4 * M / m) (7 / 512)
    (hpos 0) (hpos 1) (hpos 2) (hU 0) (hU 1) (hU 2) (hR 0) (hR 1) (hR 2) hR1 j1 j2 j3 k1 k2 k3
  have hs := beta_signs (u 0 n) (u 1 n) (u 2 n) _ _ _ (hpos 0).le (hpos 1).le (hpos 2).le j1 j2 j3
  obtain ⟨s0, s1, s2⟩ := hstep n
  have hρi := hρ n hw i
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

end QEG.N.Gravity.QuarticBeta

namespace QEG.PaperVN.Blocking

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
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hwin : ∀ n, -(1 / 2) ≤ μ n ∧ -(1 / 2) ≤ μS n)
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.N.Gravity.Master.gUp u g₀ n) (QEG.N.Gravity.Master.gLo u g₀ n) ^ 2)
    (h5 : 10 * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.N.Gravity.Master.gUp u g₀ n) (QEG.N.Gravity.Master.gLo u g₀ n) ^ 2) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0) ∧
    (∀ n ≤ N + 1, QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN (QEG.N.Gravity.Master.gUp u g₀ n)
      (QEG.N.Gravity.Master.gLo u g₀ n) ≤ 2 * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
      QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  set t : ℕ → ℝ := fun n => QEG.N.Principle.gammaQEG * QEG.N.Principle.tadTrace κ (μ n) (μS n)
  have hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n) := fun n => by
    have := hP n
    rw [hflowB n, engineering_mass, massCoeff_blocked (Y n) (hsum n) _ _ _ _ _ _ (hW n)]
    simp only [t, QEG.N.Principle.tadTrace]; ring
  have ht : ∀ n, 0 ≤ t n := fun n => by
    have h1 := (QEG.N.Principle.vfast_bounds (hwin n).1).1
    have h2 := (QEG.N.Principle.vfast_bounds (hwin n).2).1
    have hγ := QEG.N.Principle.gammaQEG_pos
    simp only [t, QEG.N.Principle.tadTrace]; positivity
  exact QEG.N.Gravity.Master.master_flow_v3 u δ η ζ hδ hη hu hustep N hN hζη hζ2 Kp Y2 Y3 Y4 c nN g₀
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
    (hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) → ∀ i, |ρ i n| ≤ η * u i n)
    (hqstep : ∀ n,
      u 0 (n + 1) = u 0 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 0 0 / 6 + ρ 0 n ∧
      u 1 (n + 1) = u 1 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 1 1 + ρ 1 n ∧
      u 2 (n + 1) = u 2 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 1 1 1 1 / 6 + ρ 2 n)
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
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.N.Gravity.Master.gUp u g₀ n) (QEG.N.Gravity.Master.gLo u g₀ n) ^ 2)
    (h5 : 10 * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.N.Gravity.Master.gUp u g₀ n) (QEG.N.Gravity.Master.gLo u g₀ n) ^ 2) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0) ∧
    (∀ n ≤ N + 1, QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN (QEG.N.Gravity.Master.gUp u g₀ n)
      (QEG.N.Gravity.Master.gLo u g₀ n) ≤ 2 * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
      QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  have hustep := QEG.N.Gravity.QuarticBeta.quartic_step_derived u ρ μ μS η hu hm hρ hqstep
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

/-- **The RG closure at the carrier point** (Supp. Cor. fixed-topology RG closure): at
`γ₄ = gammaQEG`, with the initial quartic ray `(9γ₄, 6γ₄, γ₄)`, a relative higher-order remainder
`η ≤ 10⁻¹²⁰` and the irrelevant couplings of engineering degree `2r ≥ 6`, the window of
`master_flow_full` holds over at least `143` block steps (`carrier_window`, reservoir
`U₀ = 9γ₄ ∈ [4.7, 5]·10⁻⁹⁵`), so the numerical window conditions `hN`, `hζη`, `hζ2` and the
contraction `|J_k| ≤ 1/4` (`engineering_factor`) are no longer hypotheses. -/
theorem master_flow_carrier
    (u ρ : Fin 3 → ℕ → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1e-120)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) → ∀ i, |ρ i n| ≤ η * u i n)
    (hqstep : ∀ n,
      u 0 (n + 1) = u 0 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 0 0 / 6 + ρ 0 n ∧
      u 1 (n + 1) = u 1 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 1 1 + ρ 1 n ∧
      u 2 (n + 1) = u 2 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 1 1 1 1 / 6 + ρ 2 n)
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀) (K : ℝ) (hK : 0 ≤ K)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.N.Gravity.Master.gUp u g₀ n) (QEG.N.Gravity.Master.gLo u g₀ n) ^ 2)
    (h5 : 10 * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN
      (QEG.N.Gravity.Master.gUp u g₀ n) (QEG.N.Gravity.Master.gLo u g₀ n) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN (QEG.N.Gravity.Master.gUp u g₀ n)
        (QEG.N.Gravity.Master.gLo u g₀ n) ≤ 2 * QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
        QEG.N.Gravity.Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hγ : 0 < γ := QEG.N.Principle.gammaQEG_pos
  obtain ⟨-, -, -, -, ⟨hUlo, hUhi⟩, -⟩ := QEG.N.Principle.qeg_window_margin 0 le_rfl (by norm_num)
  obtain ⟨M, hM, hMw, hMz⟩ := QEG.N.Gravity.Remainder.carrier_window (9 * γ) η hUlo hUhi hη0 hη
  have hu : ∀ i, 0 < u i 0 := fun i => by
    fin_cases i
    · simp [hu0]; positivity
    · simp [hu1]; positivity
    · simp [hu2, hγ]
  have hmax : max (max (u 0 0) (u 1 0)) (u 2 0) = 9 * γ := by
    rw [hu0, hu1, hu2, show max (9 * γ) (6 * γ) = 9 * γ from max_eq_left (by linarith),
      show max (9 * γ) γ = 9 * γ from max_eq_left (by linarith)]
  have hmin : min (min (u 0 0) (u 1 0)) (u 2 0) = γ := by
    rw [hu0, hu1, hu2, show min (9 * γ) (6 * γ) = 6 * γ from min_eq_right (by linarith),
      show min (6 * γ) γ = γ from min_eq_right (by linarith)]
  have hJ : ∀ k, |J k| ≤ 1 / 4 := fun k => by
    rw [hJdef k, abs_of_nonneg (by positivity)]
    exact QEG.N.Gravity.Shell.engineering_factor (rk k) (hrk k)
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hN : ((N + 1 : ℕ) : ℝ) * (27 * (4 * max (max (u 0 0) (u 1 0)) (u 2 0) /
      min (min (u 0 0) (u 1 0)) (u 2 0)) * (2 * max (max (u 0 0) (u 1 0)) (u 2 0)) * (7 / 512) + η)
        ≤ 1 / 2 := by
    rw [hmax, hmin]
    refine le_trans ?_ hMw
    have hd : 27 * (4 * (9 * γ) / γ) * (2 * (9 * γ)) * (7 / 512) ≤ 54 * 9 ^ 2 * (9 * γ) * (7 / 512) := by
      rw [show 4 * (9 * γ) / γ = 36 by rw [div_eq_iff hγ.ne']; ring]; linarith only [hγ]
    exact mul_le_mul_of_nonneg_left (by linarith only [hd]) (by positivity)
  have h := master_flow_full u ρ η (11 / 10) hη0 hu κ hκ μ μS s hm hρ hqstep N hN hMz le_rfl Kp Y2 Y3
    Y4 c nN g₀ hKp hY2 hY3 hY4 hc hnN hg₀ K hK Pn hP Y hsum hW hflowB hs h5 hsmall R J hJ G hR C hC
    hG
  exact ⟨N + 1, hM, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The retained–fast bound at the carrier point with the concrete constants of eq. `qeguvBN`
(`c_* = 1`, `n = 8`, `D = 42`, first window), at running quartic envelopes. -/
noncomputable def BNrun (Kp gup glo : ℝ) : ℝ :=
  QEG.N.Gravity.Mixing.BN Kp ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
    ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 gup glo

theorem BNrun_carrier (Kp : ℝ) :
    BNrun Kp QEG.N.Principle.gammaQEG QEG.N.Principle.gammaQEG =
      QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0 := by
  unfold BNrun QEG.PaperVN.WindowMargin.BNcar; norm_num

/-- **The RG closure at the carrier point with the small-cell condition derived**: with the
concrete constants of `B_N` (prefactor `C_*² ≤ 9.0001`), an extraction norm `𝔎 ≤ 10³⁰` and an
initial trace mass `μ₀ ≥ 6.5·10⁻⁵²`, the conditions `10 B₀ < 1` and `4𝔎B₀² < (1 - B₀)μ₀` follow from
the window margin `B₀ ≤ 6.64·10⁻⁴⁶` at `γ₄ = gammaQEG` (`window_margin`). -/
theorem master_flow_carrier_point
    (u ρ : Fin 3 → ℕ → ℝ) (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1e-120)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (hμ0 : 6.5e-52 ≤ μ 0)
    (hρ : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) → ∀ i, |ρ i n| ≤ η * u i n)
    (hqstep : ∀ n,
      u 0 (n + 1) = u 0 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 0 0 / 6 + ρ 0 n ∧
      u 1 (n + 1) = u 1 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 0 0 1 1 + ρ 1 n ∧
      u 2 (n + 1) = u 2 n + QEG.N.Gravity.QuarticBeta.dLam (QEG.N.Gravity.QuarticBeta.Lam (u 0 n) (u 1 n)
        (u 2 n)) (QEG.N.Gravity.QuarticBeta.shellJ (μ n) (μS n)) 1 1 1 1 / 6 + ρ 2 n)
    (Kp : ℝ) (hKp0 : 0 ≤ Kp) (hKp : Kp ≤ 9.0001) (K : ℝ) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    (hs : ∀ n, |s n| ≤ K * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
      (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ^ 2) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun Kp (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C *
        QEG.PaperVN.WindowMargin.BNcar Kp QEG.N.Principle.gammaQEG 0 ^ 2) := by
  set γ := QEG.N.Principle.gammaQEG
  have hBNc : QEG.N.Gravity.Mixing.BN Kp ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
      ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ γ = QEG.PaperVN.WindowMargin.BNcar Kp γ 0 :=
    BNrun_carrier Kp
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  have hB0 := (QEG.PaperVN.WindowMargin.window_margin γ Kp g1 g2 hKp0 hKp).1
  set B0 := QEG.PaperVN.WindowMargin.BNcar Kp γ 0 with hB0def
  have hγ : 0 < γ := QEG.N.Principle.gammaQEG_pos
  have hBnn : 0 ≤ B0 := by
    simp only [hB0def, QEG.PaperVN.WindowMargin.BNcar, QEG.N.Gravity.Mixing.BN, QEG.N.Gravity.Mixing.U2]
    positivity
  have h5 : 10 * B0 < 1 := by linarith only [hB0]
  have hsmall : 4 * K * B0 ^ 2 < (1 - B0) * μ 0 := by
    have h1 : 4 * K * B0 ^ 2 ≤ 4 * 1e30 * (6.64e-46) ^ 2 := by
      have := pow_le_pow_left₀ hBnn hB0 2
      have := mul_le_mul hK this (by positivity) (by norm_num)
      nlinarith only [this]
    have h2 : (1 - 6.64e-46) * 6.5e-52 ≤ (1 - B0) * μ 0 :=
      mul_le_mul (by linarith only [hB0]) hμ0 (by norm_num) (by linarith only [hB0])
    have h3 : (4 : ℝ) * 1e30 * (6.64e-46) ^ 2 < (1 - 6.64e-46) * 6.5e-52 := by norm_num
    linarith only [h1, h2, h3]
  have hc := master_flow_carrier u ρ η hη0 hη hu0 hu1 hu2 κ hκ μ μS s hm hρ hqstep Kp
    ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
    ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 γ hKp0 (by positivity) (by positivity)
    (by positivity) one_pos (by norm_num) hγ K hK0 Pn hP Y hsum hW hflowB hs
    (by rw [hBNc]; exact h5) (by rw [hBNc]; exact hsmall)
    R J rk hrk hJdef G hR C hC hG
  obtain ⟨M, hM, a, b, c', d⟩ := hc
  refine ⟨M, hM, a, fun n hn => ?_, c', fun n hn => ?_⟩
  · have := b n hn; rw [hBNc] at this; exact this
  · have := d n hn; rw [hBNc] at this; exact this

end QEG.PaperVN.Blocking
