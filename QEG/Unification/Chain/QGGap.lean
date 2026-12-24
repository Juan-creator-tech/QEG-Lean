module

public import QEG.Unification.Chain.QGFastBlock
public import QEG.Gravity.FastGapBL
public import QEG.PaperV.UnitWeights
public import QEG.Principle.EtaWindowChain

/-!
# The fast gap of the carrier block (CJP Eq. `gap`, Supplement Lemma S-dressed (b))

**Starting points**: the fast block of the cell (`QGFastBlock`: squared frequencies `|σ| + m` on the 42 spatial
nonzero-character coordinates, `m` the trace mass on the trace component and the shear mass on the five shear
components); the carrier weights of the vacuum cell (`PaperV.UnitWeights.carrier_weights`: the forced on-site term
`c₂I₁²` gives every traceless strain the weight `0`); the Poincaré inequality from Brascamp–Lieb
(`Gravity.FastGapBL.fast_gap`, with the log-concavity of the dressed vacuum and the Brascamp–Lieb inequality cited,
`CITED.md`).

* `fastM`, `fastFreq`: the masses and the frequencies of the 42 fast coordinates.
* `freq_floor`: with nonnegative trace and shear masses every fast frequency is at least `1`; the least frequency is
  `(1 + ν min{0, b})^{1/2} = 1` (CJP Supplement, Section S-iteration: `Δ_f = 1`).
* `carrier_shear_weight`: on the carrier the shear weight of the on-site term is `0`.
* `carrier_gap`: the dressed fast operator of the carrier block has gap at least `Δ_f = 1` on the complement of its
  ground state.
* `carrier_gap_window`: the same at every step `n` of the scale window, with the log-concavity of the dressed vacuum
  obtained from the convexity of the fast quartic of that step (`Principle.H4_convex_window`) through Feynman–Kac and
  Prékopa (cited).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Matrix MeasureTheory

/-- the masses of the 42 fast coordinates: the trace mass on the trace component, the shear mass on the others -/
noncomputable def fastM (mτ mS : ℝ) (j : Fin 42) : ℝ := if (fastIndex j).2 = 0 then mτ else mS

theorem fastE_eq (ν a b : ℝ) : fastE ν a b = fastM (3 * ν * a) (ν * b) := by
  funext j; unfold fastE fastM; rfl

/-- the fast frequencies -/
noncomputable def fastFreq (mτ mS : ℝ) (j : Fin 42) : ℝ := Real.sqrt (fastS j + fastM mτ mS j)

/-- **The frequency floor** `Δ_f = 1`: with nonnegative trace and shear masses every fast frequency is at least `1`,
since every nonzero character has `|σ| ≥ 1`. -/
theorem freq_floor {mτ mS : ℝ} (hτ : 0 ≤ mτ) (hS : 0 ≤ mS) (j : Fin 42) : 1 ≤ fastFreq mτ mS j := by
  have hs := (fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)).1
  have hm : 0 ≤ fastM mτ mS j := by unfold fastM; split_ifs <;> assumption
  unfold fastFreq fastS at *
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- **The carrier shear weight is `0`** (Paper V, Proposition `prop:v132unitweights`, from the forced on-site term
`c₂I₁²`, `onsite_forced`): every traceless strain, the five shear coordinates, gets no on-site weight. -/
theorem carrier_shear_weight (c₂ : ℝ) (S : PaperIV.LiteralCarrier.Sym3) (hS : S.1.trace = 0) :
    (PaperIV.LiteralCarrier.volForm c₂).q S = 0 :=
  (PaperV.UnitWeights.carrier_weights c₂ 0 S hS).2

/-- **The gap of the dressed fast operator of the carrier block** (CJP Eq. `gap`, Supplement Lemma S-dressed (b)).
The shear mass is `νb` with `b ≥ 0` (on the carrier `b = 0`, `carrier_shear_weight`; the record weight is `b = 1`) and
the trace mass is nonnegative, so `W ≥ Δ_f = 1` (`freq_floor`). In the ground-state representation of the dressed
fast Hamiltonian `H_f'`, `ψ₀ = e^{-φ}` with `φ = ½ yᵀWy + v`, `v` convex (log-concavity of `ψ₀/Ω_f`: Feynman–Kac and
Prékopa, cited); the Brascamp–Lieb inequality (cited) gives `⟨y, H_f' y⟩ − E₀|y|² ≥ |y|²` on the complement of
`ψ₀`. -/
theorem carrier_gap {ν mτ b : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ mτ) (hb : 0 ≤ b)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Hp Nf : LinearMap.BilinForm ℝ E) (R : Set E) (E₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : E → Ω → Fin 42 → ℝ)
    (Hv : Ω → Matrix (Fin 42) (Fin 42) ℝ) (hHv : ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ y ∈ R, Hp y y - E₀ * Nf y y = 1 / 2 * ∫ ω, g y ω ⬝ᵥ g y ω ∂μ)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ ω, g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ (ν * b)) + Hv ω))⁻¹ *ᵥ g y ω) ∂μ)
    (hi1 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ (ν * b)) + Hv ω))⁻¹ *ᵥ g y ω)) μ)
    (hi2 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ g y ω) μ) :
    ∀ y ∈ R, 1 * Nf y y ≤ Hp y y - E₀ * Nf y y :=
  Gravity.FastGapBL.fast_gap Hp Nf R E₀ (by norm_num) μ g (Matrix.diagonal (fastFreq mτ (ν * b)))
    (Gravity.FastGapBL.diag_lower _ (freq_floor hτ (mul_nonneg hν hb))) Hv hHv hdir hBL hi1 hi2

/-- **The gap at every step of the scale window** (CJP Supplement, Lemma S-dressed (a), (b)). The couplings of step `n`
lie in the scale window of the iteration (`carrier_iteration_generated`, conclusion (i)) around the initial quartics `(9, 6, 1)γ₄`, so the fast quartic `H₄` of that step is convex
(`Principle.H4_convex_window`); by Feynman–Kac and Prékopa (cited, `hFKP`: a convex fast quartic makes `ψ₀/Ω_f`
log-concave, that is `∇²v ≥ 0`; the quadratic part enters as the Gaussian reference, the stationary Ornstein–Uhlenbeck
process of `H_f`, whose frequencies are positive by `freq_floor`, so only the convexity of `H₄` is needed, as in the
text, Supplement l. 166) the Hessian of `v` is nonnegative, and `carrier_gap` gives the gap `Δ_f = 1`. -/
theorem carrier_gap_window (lam : Fin 3 → ℕ → ℝ) (hl0 : lam 0 0 = 9 * Principle.gammaQEG)
    (hl1 : lam 1 0 = 6 * Principle.gammaQEG) (hl2 : lam 2 0 = Principle.gammaQEG) (n : ℕ)
    (hwin : ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)
    {ν mτ b : ℝ} (hν : 0 ≤ ν) (hτ : 0 ≤ mτ) (hb : 0 ≤ b)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (Hp Nf : LinearMap.BilinForm ℝ E) (R : Set E) (E₀ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : E → Ω → Fin 42 → ℝ)
    (Hv : Ω → Matrix (Fin 42) (Fin 42) ℝ)
    (hFKP : ConvexOn ℝ Set.univ (Gravity.FastPotential.H4V (fun i => lam i n)) → ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ y ∈ R, Hp y y - E₀ * Nf y y = 1 / 2 * ∫ ω, g y ω ⬝ᵥ g y ω ∂μ)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ ω, g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ (ν * b)) + Hv ω))⁻¹ *ᵥ g y ω) ∂μ)
    (hi1 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (fastFreq mτ (ν * b)) + Hv ω))⁻¹ *ᵥ g y ω)) μ)
    (hi2 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ g y ω) μ) :
    ∀ y ∈ R, 1 * Nf y y ≤ Hp y y - E₀ * Nf y y :=
  carrier_gap hν hτ hb Hp Nf R E₀ μ g Hv (hFKP (Principle.H4_convex_window lam hl0 hl1 hl2 n hwin))
    hdir hBL hi1 hi2

/-- The gap hypothesis `Δ_n ≥ 1 − 10⁻²⁰` of the flow chain holds with `Δ_n = Δ_f = 1`. -/
theorem gap_window : (1 : ℝ) - 1 / 10 ^ 20 ≤ 1 := by norm_num

end QEG.Unification.Chain
