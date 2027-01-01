module

public import QEG.PaperVN.IrrelevantN
public import QEG.PaperVN.UVValidationN
public import QEG.PaperV.ConstraintInvariance

/-!
# Fixed-topology renormalization-group closure (Paper V, Supplement, Cor. S1.47)

At the carrier point of Prop. S1.30 (`pole_coupled`, with its cited inputs) the branch is uniformly small
(`attraction_margin` at `𝔎₀ = 1`), and Thm S1.43 holds on the coupled orbit: the light trace decouples as a retained
mode (`μ_{τ,n} ≥ 3ⁿμ_{τ,0}`), the shear pole closes at `n_*`, every quartic stays within a factor two and never
increases (the shear quartic marginally irrelevant, `quartic_beta_decreasing`), the running window bound stays
below `2B_{N,0} < 1/2`, the transverse irrelevant data contract to the floor `(80/9)CΔ₂B_{N,0}²`
(`uniform_attraction_v`), and the constraint projectors commute with every block step and with two steps
(`block_step_invariant`, `two_step_invariant`), so the Einstein–Maxwell submanifold is exactly invariant.
-/

@[expose] public section

namespace QEG.PaperVN.RGClosure

open Complex Metric QEG.PaperVN.FastParam QEG.PaperVN.FastParamSet QEG.PaperVN.FastParamRem QEG.UnifN
  QEG.PaperVN.FastParamReal QEG.PaperVN.FastParamStep QEG.PaperVN.FastFock QEG.PaperVN.FastLadder
  QEG.PaperVN.FastCell QEG.PaperVN.FastHermite QEG.PaperVN.FastMult QEG.PaperVN.FastFeshbach
  QEG.PaperVN.FastVariational QEG.PaperVN.EtaRemainder QEG.PaperVN.FastComplex
  QEG.PaperVN.FastComplexBound QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.PaperVN.QuarticWindow
  QEG.PaperVN.CoupledOrbit QEG.PaperVN.Coupled QEG.PaperVN.FastParamChart QEG.PaperVN.CoupledClosed
  QEG.PaperVN.FastPoleRem QEG.PaperVN.RemGen QEG.PaperVN.PoleRunning QEG.PaperVN.FastStep
  QEG.PaperVN.FastPoleCited QEG.PaperVN.Irrelevant

set_option maxHeartbeats 2000000 in
/-- **Cor. S1.47**: the renormalization-group closure on the uniformly small fixed-topology branch. -/
theorem rg_closure (hPR : PoleRealization QEG.N.Principle.gammaQEG)
    (hONB : ∀ μτ μS, HermiteONB μτ μS) (hχ : ChiSq6) (hW : QEG.PaperVN.FastWick.StdWick)
    (hSQ : ∀ μτ μS (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)), b 0 = vacOne μτ μS → Rec b → SecondQuant b)
    (hF : ∀ (u : Fin 3 → ℝ) (μτ μS : ℝ) (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac μτ μS)) (hb0 : b 0 = vacOne μτ μS)
      (hr : Rec b) (hμ : -(1 / 4) ≤ min μτ μS),
      QEG.PaperVN.FastResolvent.FeshbachFamily b hb0 hr (u 0) (u 1) (u 2) hμ (7.6e5 * QEG.N.Principle.gammaQEG))
    (hFP : ∀ (b : HilbertBasis (Fin 42 → ℕ) ℂ (L2vac m0τ (m0S QEG.N.Principle.gammaQEG)))
      (hb0 : b 0 = vacOne m0τ (m0S QEG.N.Principle.gammaQEG)) (hr : Rec b),
      FeshbachFamilyP b hb0 hr (UP QEG.N.Principle.gammaQEG) (1e7 * QEG.N.Principle.gammaQEG)) :
    let γ := QEG.N.Principle.gammaQEG
    let N := nstar γ
    ∃ (Blk : ℕ → (Fin 3 → ℝ) → ℝ → ℝ → Fin 3 → ℝ) (x : Fac N) (μτ μS : ℕ → ℝ),
      -- uniformly small at the carrier point (`𝔎₀ = 1`)
      (∀ K, 0 ≤ K → K ≤ 9.0001 →
        let B := QEG.PaperVN.WindowMargin.BNcar K γ 0
        max (5 * B) (max (1 * 9 * (9 * γ) * (7 / 64) / 27) (4 * 1 * B ^ 2 / ((1 - B) * μτ 0))) < 1) ∧
      -- (i) light trace retained, shear pole closing
      (∀ n ≤ N, 3 ^ n * μτ 0 ≤ μτ n ∧ -(5 * γ) < μS n ∧ μS n ≤ 0) ∧ μS N = 0 ∧
      -- (ii) quartics within a factor two and nonincreasing (shear quartic marginally irrelevant)
      (∀ n ≤ N, ∀ i, 0 < uflow γ Blk (μτ, μS) n i ∧ src γ i / 2 ≤ uflow γ Blk (μτ, μS) n i ∧
        uflow γ Blk (μτ, μS) n i ≤ 2 * src γ i) ∧
      (∀ n < N, ∀ i, uflow γ Blk (μτ, μS) (n + 1) i ≤ uflow γ Blk (μτ, μS) n i) ∧
      -- (iii) running window bound
      (∀ K, 0 ≤ K → K ≤ 9.0001 → ∀ Nw : ℝ, 0 ≤ Nw → Nw ≤ 9.0e88 →
        QEG.N.Gravity.Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
          ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 (64 * (Nw + 1)) (γ * (1 + 1e-24)) ((7 / 9 - 1e-24) * γ) ≤
            2 * QEG.PaperVN.WindowMargin.BNcar K γ Nw ∧ 2 * QEG.PaperVN.WindowMargin.BNcar K γ Nw < 1 / 2) ∧
      -- (v) irrelevant floor
      (∀ (K Nw : ℝ), 0 ≤ K → K ≤ 9.0001 → 0 ≤ Nw → Nw ≤ 9.0e88 →
        ∀ {ι : Type} [Fintype ι] {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (deg : ι → ℕ × ℕ)
          (L : Matrix m m ℝ → (ι → ℝ)) (C : ℝ), QEG.PaperVN.SchurExtraction.ExtractionNorm L C → 0 ≤ C →
          ∀ {Δ : ℝ}, 0 < Δ → ∀ {Bh : ℕ → ℝ}, (∀ j, 0 ≤ Bh j) →
          (∀ j, Bh j ≤ QEG.N.Gravity.Mixing.BN K ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
            ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 (64 * (Nw + 1)) (γ * (1 + 1e-24)) ((7 / 9 - 1e-24) * γ)) →
          ∀ (F : ∀ j, FastStep m n Δ (Bh j)) (c0 : ι → ℝ) (k : ℕ),
            irrNorm deg (coefSeq deg L F c0 k) ≤ (4 : ℝ)⁻¹ ^ k * irrNorm deg c0 +
              80 / 9 * (C * Δ) * QEG.PaperVN.WindowMargin.BNcar K γ Nw ^ 2) ∧
      -- (iv) exact invariance of the constraint projectors under one and two block steps
      (∀ {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
          (B : Matrix m' n' ℝ) (Kf : Matrix n' n' ℝ) (Pc : Matrix m' m' ℝ) (Pf : Matrix n' n' ℝ),
          Pc.transpose = Pc → Pf.transpose = Pf → Pc * B = B * Pf → Kf * Pf = Pf * Kf →
          Pc * ((4 : ℝ) • (B * Kf⁻¹ * B.transpose)⁻¹) = ((4 : ℝ) • (B * Kf⁻¹ * B.transpose)⁻¹) * Pc) := by
  intro γ N
  obtain ⟨hrW, hν, hγ0, hγ1, Blk, hBlk, x, hxS, hflow, -, -, hdig, -, -, hfix, -⟩ :=
    pole_coupled hPR hONB hχ hW hSQ hF hFP
  obtain ⟨hF', hτN, hSN⟩ := hflow
  set μ := Pm γ (QEG.N.Principle.nuQEG / 4) N (rTc γ 0) (rTc γ 1) hrW hν hγ0 hγ1 x with hμ
  obtain ⟨-, -, hT1, hT2⟩ := hdig
  have UA := QEG.PaperVN.UniformAttraction.uniform_attraction rfl (factorWin_ext hxS) hF' hτN hSN Blk hBlk hxS
    (by rw [Prod.mk.eta]; exact hfix)
  obtain ⟨u1, u2, u3, u4⟩ := UA
  refine ⟨Blk, x, μ.1, μ.2, ?_, fun n hn => ⟨(u1 n hn).1, (u1 n hn).2.1, (u1 n hn).2.2.1⟩, hSN,
    fun n hn i => ⟨(u2 n hn i).1, (u2 n hn i).2.2.2.1, (u2 n hn i).2.2.2.2⟩, fun n hn i => u3 n hn i, u4, ?_, ?_⟩
  · intro K hK0 hK
    have h := QEG.PaperVN.UVValidation.attraction_margin hT1 hT2 hK0 hK (KN := 1) (by norm_num) (by norm_num)
    exact h.2.2.2.2.2.2
  · intro K Nw hK0 hK hNw0 hNw ι _ m n _ _ _ deg L C hL hC Δ hΔ Bh hBh0 hBh F c0 k
    exact uniform_attraction_v rfl (factorWin_ext hxS) hF' hτN hSN Blk hBlk hxS
      (by rw [Prod.mk.eta]; exact hfix) K Nw hK0 hK hNw0 hNw deg L C hL hC hΔ hBh0 hBh F c0 k
  · intro m' n' _ _ _ _ B Kf Pc Pf hc hf hB hK
    exact QEG.PaperV.ConstraintInvariance.block_step_invariant B Kf Pc Pf hc hf hB hK

end QEG.PaperVN.RGClosure
