module

public import QEG.Principle.GravityChainsDerived
public import QEG.Unification.Chain.QGFastEmbed

/-!
# The uniform iteration at the carrier point with the gap derived at every step of the window

`carrier_iteration_window`: the iteration with the gap asked only on the scale window. `carrier_iteration_gap`: the
gap of each step is derived from `carrier_gap_window` (frequency floor `Δ_f = 1`, convex fast quartic of the window,
Feynman–Kac–Prékopa, Brascamp–Lieb and the ground-state representation, cited), with `L_n` the shifted fast operator
on the complement of the dressed vacuum (realization identities `hL`, `hN`), so the gap hypothesis
`Δ_n ≥ 1 − 10⁻²⁰` of the iteration is discharged with `Δ_n = 1`.
-/

@[expose] public section

namespace QEG.Principle

open QEG.Gravity MeasureTheory Matrix

/-- **The uniform iteration with the gap required only on the scale window** (`carrier_iteration_generated` with the
gap hypotheses `hΔ`, `hgap` asked only at the steps whose couplings lie in the scale window, which is all the proof
uses: the generated coefficients are bounded under the window). This removes the circularity between the gap of
step `n` (which needs the window at step `n`, `carrier_gap_window`) and the window (conclusion (i)). -/
theorem carrier_iteration_window
    (lam : Fin 3 → ℕ → ℝ)
    -- the initial storage is the closed return `γ₄ (3τ² + |S|²)²`
    (hray : ∀ τ s : ℝ, lam 0 0 * τ ^ 4 + lam 1 0 * τ ^ 2 * s + lam 2 0 * s ^ 2 =
      gammaQEG * (3 * τ ^ 2 + s) ^ 2) (N : ℕ) (hN : N ≤ 10 ^ 85)
    (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8))
    -- the dressed fast vacuum of each step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : ℕ → E →L[ℝ] E) (Δ E₀ : ℕ → ℝ)
    (hΔ : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → 1 - 1 / 10 ^ 20 ≤ Δ n)
    (hgap : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      ∀ x, Δ n * ‖x‖ ^ 2 ≤ inner ℝ (L n x) x) (hLR : ∀ n y, L n (R n y) = y)
    (hE0 : ∀ n, 0 ≤ E₀ n)
    -- the fast ground energy: variational bound with the Gaussian vacuum of the 42 fast
    -- frequencies `√(s_j + e_j)` and the storage expectation `s4 n` of the quartic storage of scale
    -- at most `κ_n⁺`, pointwise at most `(9κ_n⁺/4)|y|⁴`, in a vacuum of fourth moment at most `Y₂²`
    (sf ef : Fin 42 → ℝ) (hsf0 : ∀ j, 1 ≤ sf j) (hsf : ∀ j, sf j ≤ 3) (hef0 : ∀ j, -(1 / 10 ^ 90) ≤ ef j)
    (hef : ∀ j, ef j ≤ 6e-50) {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    (h4 : ℕ → Ωf → ℝ) (r2 : Ωf → ℝ) (Y₂ : ℝ) (hY0 : 0 ≤ Y₂) (hY : Y₂ ≤ 43 / 2)
    (hpt : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → ∀ ω, h4 n ω ≤ 9 * κp n / 4 * r2 ω ^ 2)
    (hi4 : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → Integrable (h4 n) μf)
    (hir : Integrable (fun ω => r2 ω ^ 2) μf) (hmom : ∫ ω, r2 ω ^ 2 ∂μf ≤ Y₂ ^ 2)
    (hvar : ∀ n, E₀ n ≤ (1 / 2) * ∑ j, Real.sqrt (sf j + ef j) + ∫ ω, h4 n ω ∂μf)
    -- the generated coefficients
    (gq : Fin 3 → (n : ℕ) → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (cq : Fin 3 → ℕ → ℝ) (hcq : ∀ i n (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), cq i n = (gq i n h).value)
    (hlam : ∀ i n, lam i (n + 1) = lam i n + cq i n)
    (μ t s cs : ℕ → ℝ) (a₀ : ℝ) (ha₀ : 1 - 1e-40 ≤ a₀) (hμ0 : μ 0 = 3 * nuQEG * a₀)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n))
    {Ω : Type*} [MeasurableSpace Ω] (ρ : ℕ → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (κt : ℕ → ℝ) (hκt : ∀ n, 0 ≤ κt n) (iτ : Fin 6)
    (ht : ∀ n, t n = κt n * ∫ ω, CoeffDerived.Fuu iτ (yω ω) ∂(ρ n))
    (gs : (n : ℕ) → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (hscs : ∀ n, s n = 2 * cs n) (hcs : ∀ n (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), cs n = (gs n h).value)
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hJ : ‖J‖ ≤ 1 / 4)
    (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (gg : (n : ℕ) → ι → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (hgg : ∀ n k (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), g n k = (gg n k h).value) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
        ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 (κp n) (κm n) ≤ 2 * BzeroQEG ∧
      2 * BzeroQEG ≤ 1.4e-45 ∧ β n ≤ 11 / 10 * betaQEG) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 6.1e-183) := by
  obtain ⟨hl0, hl1, hl2⟩ := initial_quartics gammaQEG _ _ _ hray
  have hbound : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      ∀ g : CoeffDerived.GenCoeff (R n) (β n)
        (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1),
      |g.value| ≤ 385 * β n ^ 2 := by
    intro n hwin g
    obtain ⟨hκ0, hκ, hκm', hβ0, hβ2⟩ :=
      window_params lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin
    have hκ' : κp n ≤ 11 / 10 * 5.228e-96 := le_trans hκ (by linarith [gammaQEG_window.2])
    have hs4 := EtaDerived.storage_expectation μf (h4 n) r2 (κp n) Y₂ hκ0 hκ' hY0 hY (hpt n hwin)
      (hi4 n hwin) hir hmom
    have hE := EtaDerived.ground_energy_derived (E₀ n) _ sf ef (fun j => by linarith [hsf0 j]) hsf hef0 hef hs4 (hvar n)
    exact CoeffDerived.GenCoeff.bound (L n) (R n) (hΔ n hwin) (hgap n hwin) (hLR n) hβ0 hβ2
      gammaQEG_window.1 gammaQEG_window.2 hκ0 hκ hκm' (hE0 n) hE g
  refine carrier_iteration_coeff lam hl0 hl1 hl2 N hN κp κm β hκp hκm hβ cq hlam
    (fun n hwin i => by rw [hcq i n hwin]; exact hbound n hwin _) μ t s cs a₀ ha₀ hμ0 hflow
    (fun n _ _ => by rw [ht n]; exact CoeffDerived.tadpole_nonneg (ρ n) yω (κt n) (hκt n) iτ)
    hscs (fun n _ hwin => by rw [hcs n hwin]; exact hbound n hwin _) r g J hJ hr
    (fun n _ hwin k => by rw [hgg n k hwin]; exact hbound n hwin _)

set_option maxHeartbeats 1000000 in
/-- **The uniform iteration at the carrier point with the gap derived at every step** (CJP Section 5, rows 369–509):
`carrier_iteration_window` with `Δ_n = 1`, the gap of each step in the window given by `carrier_gap_window`. -/
theorem carrier_iteration_gap
    (lam : Fin 3 → ℕ → ℝ)
    -- the initial storage is the closed return `γ₄ (3τ² + |S|²)²`
    (hray : ∀ τ s : ℝ, lam 0 0 * τ ^ 4 + lam 1 0 * τ ^ 2 * s + lam 2 0 * s ^ 2 =
      gammaQEG * (3 * τ ^ 2 + s) ^ 2) (N : ℕ) (hN : N ≤ 10 ^ 85)
    (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8))
    -- the dressed fast vacuum of each step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : ℕ → E →L[ℝ] E) (E₀ : ℕ → ℝ)
    -- the gap of each step: `L_n` is the shifted fast operator on the complement of the dressed vacuum (realization
    -- identities `hL`, `hNn`), with the ground-state representation, Feynman–Kac–Prékopa and Brascamp–Lieb (cited)
    {ν b : ℝ} (hν : 0 ≤ ν) (hb : 0 ≤ b) (mτ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ mτ n)
    (Hp Nn : ℕ → LinearMap.BilinForm ℝ E) (hL : ∀ n x, inner ℝ (L n x) x = Hp n x x - E₀ n * Nn n x x)
    (hNn : ∀ n x, Nn n x x = ‖x‖ ^ 2)
    {Ωs : Type*} [MeasurableSpace Ωs] (μs : ℕ → Measure Ωs) (gs' : ℕ → E → Ωs → Fin 42 → ℝ)
    (Hv : ℕ → Ωs → Matrix (Fin 42) (Fin 42) ℝ)
    (hFKP : ∀ n, ConvexOn ℝ Set.univ (Gravity.FastPotential.H4V (fun i => lam i n)) →
      ∀ ω v, 0 ≤ v ⬝ᵥ (Hv n ω *ᵥ v))
    (hdir : ∀ n y, Hp n y y - E₀ n * Nn n y y = 1 / 2 * ∫ ω, gs' n y ω ⬝ᵥ gs' n y ω ∂(μs n))
    (hBL : ∀ n y, Nn n y y ≤ ∫ ω, gs' n y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (QEG.Unification.Chain.fastFreq (mτ n) (ν * b)) + Hv n ω))⁻¹ *ᵥ gs' n y ω) ∂(μs n))
    (hi1 : ∀ n y, Integrable (fun ω => gs' n y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (QEG.Unification.Chain.fastFreq (mτ n) (ν * b)) + Hv n ω))⁻¹ *ᵥ gs' n y ω)) (μs n))
    (hi2 : ∀ n y, Integrable (fun ω => gs' n y ω ⬝ᵥ gs' n y ω) (μs n)) (hLR : ∀ n y, L n (R n y) = y)
    (hE0 : ∀ n, 0 ≤ E₀ n)
    -- the fast ground energy: variational bound with the Gaussian vacuum of the 42 fast
    -- frequencies `√(s_j + e_j)` and the storage expectation `s4 n` of the quartic storage of scale
    -- at most `κ_n⁺`, pointwise at most `(9κ_n⁺/4)|y|⁴`, in a vacuum of fourth moment at most `Y₂²`
    (sf ef : Fin 42 → ℝ) (hsf0 : ∀ j, 1 ≤ sf j) (hsf : ∀ j, sf j ≤ 3) (hef0 : ∀ j, -(1 / 10 ^ 90) ≤ ef j)
    (hef : ∀ j, ef j ≤ 6e-50) {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    (h4 : ℕ → Ωf → ℝ) (r2 : Ωf → ℝ) (Y₂ : ℝ) (hY0 : 0 ≤ Y₂) (hY : Y₂ ≤ 43 / 2)
    (hpt : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → ∀ ω, h4 n ω ≤ 9 * κp n / 4 * r2 ω ^ 2)
    (hi4 : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → Integrable (h4 n) μf)
    (hir : Integrable (fun ω => r2 ω ^ 2) μf) (hmom : ∫ ω, r2 ω ^ 2 ∂μf ≤ Y₂ ^ 2)
    (hvar : ∀ n, E₀ n ≤ (1 / 2) * ∑ j, Real.sqrt (sf j + ef j) + ∫ ω, h4 n ω ∂μf)
    -- the generated coefficients
    (gq : Fin 3 → (n : ℕ) → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (cq : Fin 3 → ℕ → ℝ) (hcq : ∀ i n (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), cq i n = (gq i n h).value)
    (hlam : ∀ i n, lam i (n + 1) = lam i n + cq i n)
    (μ t s cs : ℕ → ℝ) (a₀ : ℝ) (ha₀ : 1 - 1e-40 ≤ a₀) (hμ0 : μ 0 = 3 * nuQEG * a₀)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n))
    {Ω : Type*} [MeasurableSpace Ω] (ρ : ℕ → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (κt : ℕ → ℝ) (hκt : ∀ n, 0 ≤ κt n) (iτ : Fin 6)
    (ht : ∀ n, t n = κt n * ∫ ω, CoeffDerived.Fuu iτ (yω ω) ∂(ρ n))
    (gs : (n : ℕ) → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (hscs : ∀ n, s n = 2 * cs n) (hcs : ∀ n (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), cs n = (gs n h).value)
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (J : (ι → ℝ) →L[ℝ] (ι → ℝ)) (hJ : ‖J‖ ≤ 1 / 4)
    (hr : ∀ n, r (n + 1) = J (r n) + g n)
    (gg : (n : ℕ) → ι → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (hgg : ∀ n k (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), g n k = (gg n k h).value) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
        ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 (κp n) (κm n) ≤ 2 * BzeroQEG ∧
      2 * BzeroQEG ≤ 1.4e-45 ∧ β n ≤ 11 / 10 * betaQEG) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 6.1e-183) := by
  obtain ⟨hl0, hl1, hl2⟩ := initial_quartics gammaQEG _ _ _ hray
  have hgap : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      ∀ x, (fun _ : ℕ => (1 : ℝ)) n * ‖x‖ ^ 2 ≤ inner ℝ (L n x) x := by
    intro n hwin x
    have h := QEG.Unification.Chain.carrier_gap_window lam hl0 hl1 hl2 n hwin hν (hτ n) hb (Hp n) (Nn n) Set.univ
      (E₀ n) (μs n) (gs' n) (Hv n) (hFKP n) (fun y _ => hdir n y) (fun y _ => hBL n y) (hi1 n) (hi2 n) x trivial
    rw [hNn] at h
    rw [hL, hNn]
    simpa using h
  exact carrier_iteration_window lam hray N hN κp κm β hκp hκm hβ L R (fun _ => 1) E₀
    (fun n _ => QEG.Unification.Chain.gap_window) hgap hLR hE0 sf ef hsf0 hsf hef0 hef μf h4 r2 Y₂ hY0 hY hpt hi4
    hir hmom hvar gq cq hcq hlam μ t s cs a₀ ha₀ hμ0 hflow ρ yω κt hκt iτ ht gs hscs hcs r g J hJ hr gg hgg

set_option maxHeartbeats 1000000 in
/-- **The uniform iteration at the carrier point with its Paper V inputs derived** (CJP rows 369–509): the gap of every
step (`carrier_iteration_gap`), the fast data `1 ≤ s_j ≤ 3`, `−10⁻⁹⁰ ≤ e_j ≤ 6·10⁻⁵⁰` (`fast_data`, carrier shear
weight `0`) and the vacuum moment `Y₂ ≤ 43/2` (`fast_moment_vacuum`, Isserlis–Wick cited) are discharged; the fast frequencies are those of the carrier; the storage of each
step is `stepStorage` with its pointwise bound derived; Rayleigh–Ritz gives the ground-energy bound; the irrelevant
couplings contract by the engineering factors (`engJ`, `‖J‖ ≤ 1/4`); the cell value
`a₀` enters through `|a₀ − 1| ≤ 10⁻⁴⁰`, the conclusion of `cell_values` (row V-pole (ii)), and the initial storage
through `hray`, the conclusion of `hray_of_storage` (row 495b). -/
theorem carrier_iteration_derived
    {a₀ : ℝ} (ha₀ : |a₀ - 1| ≤ 1 / 10 ^ 40)
    (lam : Fin 3 → ℕ → ℝ)
    -- the initial storage is the closed return `γ₄ (3τ² + |S|²)²`
    (hray : ∀ τ s : ℝ, lam 0 0 * τ ^ 4 + lam 1 0 * τ ^ 2 * s + lam 2 0 * s ^ 2 =
      gammaQEG * (3 * τ ^ 2 + s) ^ 2) (N : ℕ) (hN : N ≤ 10 ^ 85)
    (κp κm β : ℕ → ℝ)
    (hκp : ∀ n, κp n = gammaQEG *
      max (max (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hκm : ∀ n, κm n = gammaQEG *
      min (min (lam 0 n / lam 0 0) (lam 1 n / lam 1 0)) (lam 2 n / lam 2 0))
    (hβ : ∀ n, β n = 9 * κp n * (Real.sqrt (42 * 44 * 46 / 8) / Real.sqrt 8))
    -- the dressed fast vacuum of each step
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : ℕ → E →L[ℝ] E) (E₀ : ℕ → ℝ)
    -- the gap of each step: `L_n` is the shifted fast operator on the complement of the dressed vacuum (realization
    -- identities `hL`, `hNn`), with the ground-state representation, Feynman–Kac–Prékopa and Brascamp–Lieb (cited);
    -- the fast frequencies are those of the carrier, `√(|σ| + νm_j)` with trace mass `3νa₀` and shear weight `0`
    -- (CJP Supplement, l. 130: only the storage runs with the step)
    (Hp Nn : ℕ → LinearMap.BilinForm ℝ E) (hL : ∀ n x, inner ℝ (L n x) x = Hp n x x - E₀ n * Nn n x x)
    (hNn : ∀ n x, Nn n x x = ‖x‖ ^ 2)
    {Ωs : Type*} [MeasurableSpace Ωs] (μs : ℕ → Measure Ωs) (gs' : ℕ → E → Ωs → Fin 42 → ℝ)
    (Hv : ℕ → Ωs → Matrix (Fin 42) (Fin 42) ℝ)
    (hFKP : ∀ n, ConvexOn ℝ Set.univ (Gravity.FastPotential.H4V (fun i => lam i n)) →
      ∀ ω v, 0 ≤ v ⬝ᵥ (Hv n ω *ᵥ v))
    (hdir : ∀ n y, Hp n y y - E₀ n * Nn n y y = 1 / 2 * ∫ ω, gs' n y ω ⬝ᵥ gs' n y ω ∂(μs n))
    (hBL : ∀ n y, Nn n y y ≤ ∫ ω, gs' n y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0)) + Hv n ω))⁻¹ *ᵥ gs' n y ω) ∂(μs n))
    (hi1 : ∀ n y, Integrable (fun ω => gs' n y ω ⬝ᵥ
      ((2 • (Matrix.diagonal (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0)) + Hv n ω))⁻¹ *ᵥ gs' n y ω)) (μs n))
    (hi2 : ∀ n y, Integrable (fun ω => gs' n y ω ⬝ᵥ gs' n y ω) (μs n)) (hLR : ∀ n y, L n (R n y) = y)
    (hE0 : ∀ n, 0 ≤ E₀ n)
    -- the fast ground energy: variational bound with the Gaussian vacuum of the 42 fast
    -- frequencies `√(s_j + e_j)` and the storage expectation `s4 n` of the quartic storage of scale
    -- at most `κ_n⁺`, pointwise at most `(9κ_n⁺/4)|y|⁴`, in a vacuum of fourth moment at most `Y₂²`
    -- the fast data: character weights and masses of the carrier (`fast_data`, with the cell value `a₀`), and the
    -- Gaussian vacuum of the carrier block with its fourth moment (Isserlis–Wick, cited)
    -- the storage of step `n` on the fast modes (`stepStorage`); its pointwise bound on the window is derived
    (hi4 : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      Integrable (QEG.Unification.Chain.stepStorage (fun i => lam i n))
        (QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0))
    (hir : Integrable (fun y => QEG.Unification.Chain.normSq42 y ^ 2)
      (QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0))
    (hW : ∫ y, QEG.Unification.Chain.normSq42 y ^ 2 ∂QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0 =
      (∑ j, QEG.Unification.Chain.oscVar (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j)) ^ 2 +
      2 * ∑ j, QEG.Unification.Chain.oscVar (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j) ^ 2)
    -- Rayleigh–Ritz (cited): `E₀ n` is the least value of the fast operator `Hf n` of step `n` on unit states, and the
    -- Gaussian vacuum `Ωf` of the carrier has energy `½Σω_j` plus the storage expectation (oscillator zero point and
    -- the storage as a multiplication under the vacuum law)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (Hf : ℕ → F →ₗ[ℝ] F) (Ωf : F) (hΩf : ‖Ωf‖ = 1)
    (hRR : ∀ n ψ, ‖ψ‖ = 1 → E₀ n ≤ inner ℝ ψ (Hf n ψ))
    (hΩfH : ∀ n, inner ℝ Ωf (Hf n Ωf) = (1 / 2) * ∑ j, Real.sqrt (QEG.Unification.Chain.fastS j +
      QEG.Unification.Chain.fastE nuQEG a₀ 0 j) +
      ∫ y, QEG.Unification.Chain.stepStorage (fun i => lam i n) y
        ∂QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0)
    -- the generated coefficients
    (gq : Fin 3 → (n : ℕ) → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (cq : Fin 3 → ℕ → ℝ) (hcq : ∀ i n (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), cq i n = (gq i n h).value)
    (hlam : ∀ i n, lam i (n + 1) = lam i n + cq i n)
    (μ t s cs : ℕ → ℝ) (hμ0 : μ 0 = 3 * nuQEG * a₀)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n))
    {Ω : Type*} [MeasurableSpace Ω] (ρ : ℕ → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (κt : ℕ → ℝ) (hκt : ∀ n, 0 ≤ κt n) (iτ : Fin 6)
    (ht : ∀ n, t n = κt n * ∫ ω, CoeffDerived.Fuu iτ (yω ω) ∂(ρ n))
    (gs : (n : ℕ) → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (hscs : ∀ n, s n = 2 * cs n) (hcs : ∀ n (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), cs n = (gs n h).value)
    -- the irrelevant couplings: the linearized blocking is the engineering contraction of scaling degrees `≥ 3`
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hr : ∀ n, r (n + 1) = QEG.Unification.Chain.engJ rk (r n) + g n)
    (gg : (n : ℕ) → ι → (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → CoeffDerived.GenCoeff (R n) (β n)
      (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1))
    (hgg : ∀ n k (h : (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0)), g n k = (gg n k h).value) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
        ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 (κp n) (κm n) ≤ 2 * BzeroQEG ∧
      2 * BzeroQEG ≤ 1.4e-45 ∧ β n ≤ 11 / 10 * betaQEG) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 6.1e-183) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha₀
  have hfd := fun j => QEG.Unification.Chain.fast_data nuQEG_pos (by linarith [nuQEG_window.2])
    (a := a₀) (b := 0) (by linarith [(by norm_num : (1 : ℝ) / 10 ^ 40 ≤ 1)]) (by linarith [(by norm_num : (1 : ℝ) / 10 ^ 40 ≤ 1)])
    (by norm_num) le_rfl j
  have ha0 : (0 : ℝ) ≤ 3 * nuQEG * a₀ := by
    have : (0 : ℝ) ≤ a₀ := by linarith [(by norm_num : (1 : ℝ) / 10 ^ 40 ≤ 1)]
    have := nuQEG_pos; positivity
  obtain ⟨hmom, hY0, hY⟩ := QEG.Unification.Chain.fast_moment_vacuum nuQEG_pos.le ha0 le_rfl hW
  obtain ⟨hl0, hl1, hl2⟩ := initial_quartics gammaQEG _ _ _ hray
  have hγ := gammaQEG_pos
  -- the pointwise bound of the storage on the window
  have hpt : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → ∀ y,
      QEG.Unification.Chain.stepStorage (fun i => lam i n) y ≤
        9 * κp n / 4 * QEG.Unification.Chain.normSq42 y ^ 2 := by
    intro n hwin y
    have h0 : ∀ i, 0 < lam i 0 := by intro i; fin_cases i <;> simp [hl0, hl1, hl2] <;> linarith
    have hpos : ∀ i, 0 ≤ lam i n := fun i => le_trans (by linarith [h0 i]) (hwin i).1
    have hrat : ∀ i, lam i n ≤ κp n / gammaQEG * lam i 0 := fun i => by
      have hm : lam i n / lam i 0 ≤ κp n / gammaQEG := by
        rw [hκp n, mul_div_cancel_left₀ _ hγ.ne']
        fin_cases i
        · exact (le_max_left _ _).trans (le_max_left _ _)
        · exact (le_max_right _ _).trans (le_max_left _ _)
        · exact le_max_right _ _
      rw [div_le_iff₀ (h0 i)] at hm; linarith
    exact QEG.Unification.Chain.stepStorage_le gammaQEG (κp n) hγ (fun i => lam i n) (hpos 0) (hpos 1) (hpos 2)
      (by have := hrat 0; rwa [hl0] at this) (by have := hrat 1; rwa [hl1] at this)
      (by have := hrat 2; rwa [hl2] at this) y
  -- Rayleigh–Ritz with the Gaussian vacuum
  have hvar : ∀ n, E₀ n ≤ (1 / 2) * ∑ j, Real.sqrt (QEG.Unification.Chain.fastS j +
      QEG.Unification.Chain.fastE nuQEG a₀ 0 j) +
      ∫ y, QEG.Unification.Chain.stepStorage (fun i => lam i n) y
        ∂QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0 := fun n => by
    rw [← hΩfH n]; exact hRR n Ωf hΩf
  exact carrier_iteration_gap lam hray N hN κp κm β hκp hκm hβ L R E₀ nuQEG_pos.le le_rfl
    (fun _ => 3 * nuQEG * a₀) (fun _ => ha0) Hp Nn hL hNn μs gs' Hv hFKP hdir
    hBL hi1 hi2 hLR hE0 QEG.Unification.Chain.fastS (QEG.Unification.Chain.fastE nuQEG a₀ 0)
    (fun j => (hfd j).1) (fun j => (hfd j).2.1) (fun j => (hfd j).2.2.1) (fun j => (hfd j).2.2.2)
    (QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0)
    (fun n => QEG.Unification.Chain.stepStorage (fun i => lam i n)) QEG.Unification.Chain.normSq42
    ((1 / 2) * Real.sqrt (42 * 44)) hY0 hY hpt hi4 hir hmom hvar gq cq hcq hlam μ t s cs a₀
    (by linarith [(by norm_num : (1 : ℝ) / 10 ^ 40 = 1e-40)]) hμ0 hflow ρ yω κt hκt iτ ht gs hscs hcs r g
    (QEG.Unification.Chain.engJ rk) (QEG.Unification.Chain.engJ_norm rk hrk) hr gg hgg

end QEG.Principle
