module

public import QEG.Unification.Chain.QGIteration
public import QEG.Unification.Chain.QGStepChains

/-!
# The uniform iteration with the generated coefficients built from the step (CJP rows 449–509)

`carrier_iteration_derived` took the generated coefficients of each step as members of `CoeffDerived.GenCoeff`, with
the bounds of their ends and interior factors. Here they are built from the realization of each step (`StepReal`:
the subtracted factors `κ_aF̃_aψ₀`, the compressed multiplications, the Schrödinger form of `L_n`, the square root of the
reduced resolvent) and the combinatorial skeleton of the cumulant expansion (`StepSkeleton`, linked-cluster, cited);
the bounds are derived in the scale window: the ends from Hargé's comparison and the Gaussian moments (Lemma S-dressed
(c), (d)), the interior factors from the form bound (Lemma S-dressed (e)) and the gap (Lemma S-dressed (b)), and the
value of each coefficient is the text's (`StepReal.toGen_value`).
-/

@[expose] public section

namespace QEG.Principle

open QEG.Gravity MeasureTheory Matrix

set_option maxHeartbeats 2000000 in
/-- **The uniform iteration at the carrier point with the generated coefficients of each step derived** (CJP rows
449–509, Lemmas S-coeff and S-dressed). -/
theorem carrier_iteration_chains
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
    (L : ℕ → E →L[ℝ] E) (E₀ : ℕ → ℝ)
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
    (hi2 : ∀ n y, Integrable (fun ω => gs' n y ω ⬝ᵥ gs' n y ω) (μs n))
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
    -- the realization of each step on the complement of its dressed vacuum (`StepReal`): compressed multiplications,
    -- Schrödinger form of `L_n`, the subtracted factors `κ_aF̃_aψ₀`, the square root `S_n` of the reduced resolvent; the
    -- scale of each term is `γ₄` times the relative change of the quartic coupling `ia a` that carries it (CJP
    -- Supplement: the scale of each term lies between `κ_n⁻` and `κ_n⁺`, derived below)
    (TR : (n : ℕ) → QEG.Unification.Chain.StepReal E (L n) (E₀ n)
      (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0))
      (QEG.Unification.Chain.stepStorage (fun i => lam i n)))
    (ia : QEG.Unification.Chain.Fac → Fin 3)
    (hκadef : ∀ n a, (TR n).κa a = gammaQEG * (lam (ia a) n / lam (ia a) 0))
    -- the dressed law of each step has density `e^{−W}/Z` relative to the Gaussian vacuum, `W` convex and even, when
    -- the storage of the step is convex (Feynman–Kac and Prékopa, cited); Hargé's comparison for the Gaussian vacuum
    -- (cited); the sixth moment of the Gaussian vacuum (Isserlis–Wick, cited)
    (harge : QEG.Unification.Chain.HargeComparison (QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0))
    (hFKPlaw : ∀ n, ConvexOn ℝ Set.univ (Gravity.FastPotential.H4V (fun i => lam i n)) →
      ∃ Wd : (Fin 42 → ℝ) → ℝ, ConvexOn ℝ Set.univ Wd ∧ (∀ z, Wd (-z) = Wd z) ∧
        ∃ Z : ℝ, 0 < Z ∧ (TR n).law = (QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0).withDensity (fun z => ENNReal.ofReal (Real.exp (-Wd z) / Z)))
    (hW6 : ∫ z, QEG.Unification.Chain.normSq42 z ^ 3 ∂QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0 =
      (∑ j, QEG.Unification.Chain.oscVar (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j)) ^ 3 +
      6 * (∑ j, QEG.Unification.Chain.oscVar (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j)) *
        ∑ j, QEG.Unification.Chain.oscVar (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j) ^ 2 +
      8 * ∑ j, QEG.Unification.Chain.oscVar (QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j) ^ 3)
    (hiP6 : Integrable (fun z => QEG.Unification.Chain.normSq42 z ^ 3) (QEG.Unification.Chain.fastVacuum nuQEG (3 * nuQEG * a₀) 0))
    (hiQ4 : ∀ n, Integrable (fun z => QEG.Unification.Chain.normSq42 z ^ 2) (TR n).law)
    (hiQ6 : ∀ n, Integrable (fun z => QEG.Unification.Chain.normSq42 z ^ 3) (TR n).law)
    (hiF : ∀ n a, Integrable (fun z => (TR n).facM a z ^ 2) (TR n).law)
    -- the generated coefficients: the skeleton of each (linked-cluster expansion, cited) on the objects of the step
    (Kq : Fin 3 → ℕ → QEG.Unification.Chain.StepSkeleton)
    (cq : Fin 3 → ℕ → ℝ) (hcq : ∀ i n, cq i n = (TR n).value (Kq i n))
    (hlam : ∀ i n, lam i (n + 1) = lam i n + cq i n)
    (μ t s cs : ℕ → ℝ) (hμ0 : μ 0 = 3 * nuQEG * a₀)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n))
    {Ω : Type*} [MeasurableSpace Ω] (ρ : ℕ → Measure Ω) (yω : Ω → Fin 8 → Fin 6 → ℝ)
    (κt : ℕ → ℝ) (hκt : ∀ n, 0 ≤ κt n) (iτ : Fin 6)
    (ht : ∀ n, t n = κt n * ∫ ω, CoeffDerived.Fuu iτ (yω ω) ∂(ρ n))
    (Ks : ℕ → QEG.Unification.Chain.StepSkeleton)
    (hscs : ∀ n, s n = 2 * cs n) (hcs : ∀ n, cs n = (TR n).value (Ks n))
    -- the irrelevant couplings: the linearized blocking is the engineering contraction of scaling degrees `≥ 3`
    {ι : Type*} [Fintype ι] (r g : ℕ → ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hr : ∀ n, r (n + 1) = QEG.Unification.Chain.engJ rk (r n) + g n)
    (Kg : ℕ → ι → QEG.Unification.Chain.StepSkeleton)
    (hgg : ∀ n k, g n k = (TR n).value (Kg n k)) :
    (∀ n ≤ N + 1, ∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN 9 ((1 / 2) * Real.sqrt (42 * 44)) (Real.sqrt (42 * 44 * 46 / 8))
        ((1 / 4) * Real.sqrt (42 * 44 * 46 * 48)) 1 64 (κp n) (κm n) ≤ 2 * BzeroQEG ∧
      2 * BzeroQEG ≤ 1.4e-45 ∧ β n ≤ 11 / 10 * betaQEG) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖r n‖ ≤ ‖r 0‖ / 4 ^ n + 6.1e-183) := by
  obtain ⟨h1, h2⟩ := abs_le.1 ha₀
  have ha0 : (0 : ℝ) ≤ 3 * nuQEG * a₀ := by
    have : (0 : ℝ) ≤ a₀ := by linarith [(by norm_num : (1 : ℝ) / 10 ^ 40 ≤ 1)]
    have := nuQEG_pos; positivity
  obtain ⟨hmom, hY0, hY⟩ := QEG.Unification.Chain.fast_moment_vacuum nuQEG_pos.le ha0 le_rfl hW
  have hm6P := QEG.Unification.Chain.fast_moment6_vacuum nuQEG_pos.le ha0 le_rfl hW6
  obtain ⟨hl0, hl1, hl2⟩ := initial_quartics gammaQEG _ _ _ hray
  have hγ := gammaQEG_pos
  have hω : ∀ j, 1 ≤ QEG.Unification.Chain.fastFreq (3 * nuQEG * a₀) (nuQEG * 0) j :=
    QEG.Unification.Chain.freq_floor ha0 (by simp)
  -- the gap `1` of every step in the window
  have hgapW : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → ∀ y, 1 * ‖y‖ ^ 2 ≤ inner ℝ (L n y) y := by
    intro n hwin y
    have h := QEG.Unification.Chain.carrier_gap_window lam hl0 hl1 hl2 n hwin nuQEG_pos.le ha0 le_rfl (Hp n)
      (Nn n) Set.univ (E₀ n) (μs n) (gs' n) (Hv n) (hFKP n) (fun y _ => hdir n y) (fun y _ => hBL n y) (hi1 n)
      (hi2 n) y trivial
    rw [hNn] at h; rw [hL, hNn]; exact h
  -- the bounds of the step in the window
  have hstep : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) →
      (∀ a, ‖(TR n).fe a‖ ≤ β n) ∧
      (∀ a x, ‖QEG.Unification.Chain.interiorLin (TR n).S ((TR n).mul ((TR n).facM a)) ((TR n).mean a) x‖ ≤
        (3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1) * ‖x‖) := by
    intro n hwin
    obtain ⟨hκ0, hκ, hκm', hβ0, hβ2⟩ := window_params lam hl0 hl1 hl2 κp κm β hκp hκm hβ n hwin
    have hκm0 : 0 < κm n := by linarith
    have hκm1 : κm n ≤ 1 / 10 := by
      have : κm n ≤ κp n := by
        rw [hκm n, hκp n]
        exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ((min_le_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))) hγ.le
      linarith [gammaQEG_window.2]
    -- the storage is at least `κ⁻F₀`
    have h0 : ∀ i, 0 < lam i 0 := by intro i; fin_cases i <;> simp [hl0, hl1, hl2] <;> linarith
    have hrat : ∀ i, κm n / gammaQEG * lam i 0 ≤ lam i n := fun i => by
      have hm : κm n / gammaQEG ≤ lam i n / lam i 0 := by
        rw [hκm n, mul_div_cancel_left₀ _ hγ.ne']
        fin_cases i
        · exact (min_le_left _ _).trans (min_le_left _ _)
        · exact (min_le_left _ _).trans (min_le_right _ _)
        · exact min_le_right _ _
      rw [le_div_iff₀ (h0 i)] at hm; linarith
    -- the scale of each term lies between `κ_n⁻` and `κ_n⁺`
    have hκa : ∀ a, 0 ≤ (TR n).κa a ∧ (TR n).κa a ≤ κp n := fun a => by
      rw [hκadef n a]
      refine ⟨mul_nonneg hγ.le (div_nonneg (le_trans (by linarith [h0 (ia a)]) (hwin (ia a)).1) (h0 (ia a)).le), ?_⟩
      rw [hκp n]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      generalize ia a = i
      fin_cases i
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
    have hκa' : ∀ a, κm n ≤ (TR n).κa a := fun a => by
      rw [hκadef n a, hκm n]
      refine mul_le_mul_of_nonneg_left ?_ hγ.le
      generalize ia a = i
      fin_cases i
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    have hH4 : ∀ z, κm n * QEG.Gravity.CoeffDerived.F0 (QEG.Unification.Chain.fastEmb z) ≤
        QEG.Unification.Chain.stepStorage (fun i => lam i n) z := fun z =>
      QEG.Gravity.FastPotential.H4V_lower gammaQEG (κm n) hγ hκm0.le (fun i => lam i n)
        (by have := hrat 0; rwa [hl0] at this) (by have := hrat 1; rwa [hl1] at this)
        (by have := hrat 2; rwa [hl2] at this) _
    -- the moments of the dressed law (Hargé)
    obtain ⟨Wd, hWd, hWde, hlaw⟩ := hFKPlaw n (Principle.H4_convex_window lam hl0 hl1 hl2 n hwin)
    have hm4 := (QEG.Unification.Chain.dressed_moment harge Wd hWd hWde hlaw 2 (hiQ4 n) hir).trans hmom
    have hm6 := (QEG.Unification.Chain.dressed_moment harge Wd hWd hWde hlaw 3 (hiQ6 n) hiP6).trans hm6P
    have hend : ∀ a, Real.sqrt (∫ z, (TR n).facM a z ^ 2 ∂(TR n).law) ≤ β n := fun a => by
      rw [hβ n]
      exact (TR n).end_sq a (hκa a).1 (hκa a).2 hY0 hY (hiF n a) (hiQ4 n) (hiQ6 n) hm4 hm6
    have hfe : ∀ a, ‖(TR n).fe a‖ ≤ β n := fun a => by
      have e := (TR n).hfe a
      have hsq : ‖(TR n).fe a‖ ^ 2 ≤ ∫ z, (TR n).facM a z ^ 2 ∂(TR n).law := by
        unfold QEG.Unification.Chain.StepReal.facM; nlinarith [sq_nonneg (∫ z, (TR n).κa a *
          QEG.Unification.Chain.facF a (QEG.Unification.Chain.fastEmb z) ∂(TR n).law)]
      calc ‖(TR n).fe a‖ = Real.sqrt (‖(TR n).fe a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (∫ z, (TR n).facM a z ^ 2 ∂(TR n).law) := Real.sqrt_le_sqrt hsq
        _ ≤ β n := hend a
    have hmean : ∀ a, |(TR n).mean a| ≤ β n := fun a => by
      have h := (TR n).mean_sq_le a
      calc |(TR n).mean a| = Real.sqrt ((TR n).mean a ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (∫ z, (TR n).facM a z ^ 2 ∂(TR n).law) := Real.sqrt_le_sqrt h
        _ ≤ β n := hend a
    refine ⟨hfe, fun a x => ?_⟩
    have hint := QEG.Unification.Chain.interior_lin (TR n).S ((TR n).mul ((TR n).facM a)) (L n).toLinearMap
      ((TR n).mean a) (3 * κp n / (2 * Real.sqrt (κm n))) (β n) (E₀ n) 1 (by positivity) (hE0 n) one_pos
      (hmean a) (TR n).hS (fun x y => (TR n).mul_symm _ x y)
      (fun x => (TR n).factor_form a (hκa a).1 (hκa a).2 hκm0 hκm1 hω hH4 x) (TR n).hLS
      (fun x => hgapW n hwin _) x
    simpa only [mul_one, div_one] using hint
  have hε0 : ∀ n, (∀ i, lam i 0 / 2 ≤ lam i n ∧ lam i n ≤ 11 / 10 * lam i 0) → 0 ≤ 3 * κp n / (2 * Real.sqrt (κm n) * 1) * (1 + E₀ n / 1) + β n / 1 := fun n h => by
    obtain ⟨hκ0, -, hκm', hβ0, -⟩ := window_params lam hl0 hl1 hl2 κp κm β hκp hκm hβ n h
    have := hE0 n; positivity
  exact carrier_iteration_derived ha₀ lam hray N hN κp κm β hκp hκm hβ L (fun n => (TR n).R) E₀ Hp Nn hL hNn μs gs'
    Hv hFKP hdir hBL hi1 hi2 (fun n y => (TR n).hLR y) hE0 hi4 hir hW Hf Ωf hΩf hRR hΩfH
    (fun i n h => (TR n).toGen (Kq i n) (hgapW n h) (hε0 n h) (hstep n h).2 (hstep n h).1) cq
    (fun i n h => by rw [QEG.Unification.Chain.StepReal.toGen_value]; exact hcq i n) hlam μ t s cs hμ0 hflow ρ yω κt
    hκt iτ ht (fun n h => (TR n).toGen (Ks n) (hgapW n h) (hε0 n h) (hstep n h).2 (hstep n h).1) hscs
    (fun n h => by rw [QEG.Unification.Chain.StepReal.toGen_value]; exact hcs n) r g rk hrk hr
    (fun n k h => (TR n).toGen (Kg n k) (hgapW n h) (hε0 n h) (hstep n h).2 (hstep n h).1)
    (fun n k h => by rw [QEG.Unification.Chain.StepReal.toGen_value]; exact hgg n k)

end QEG.Principle
