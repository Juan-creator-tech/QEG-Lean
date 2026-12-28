module

public import QEG.N.Gravity.UniformIteration
public import QEG.N.Gravity.CarrierPoint
public import QEG.N.Gravity.CanonicalStep
public import QEG.N.Gravity.QuarticBeta
public import QEG.N.Gravity.ShellFactors
public import QEG.N.Gravity.SchurSandwich
public import QEG.N.Gravity.Consequences
public import QEG.N.Gravity.Derivations
public import QEG.N.Gravity.GaussianBlocking
public import QEG.N.Gravity.SymplecticCurrent

/-!
# Quantum gravity: master theorem of the flow to the Einstein class (version 1)

One statement chains the uniform iteration of the fixed-connectivity carrier from its derived
one-step data. Every hypothesis is tagged by its status:

* **[derived]** the hypothesis is the conclusion of a theorem of this formalization, quoted
  in brackets;
* **[Paper V, to derive]** the hypothesis is a result of the fixed-connectivity analysis that is
  still being formalized (see the roadmap in the repository);
* **[input]** a computed value at the carrier point, used only through its certified range.

Version 1 covers the flow sector. The kinematic sector (one phase space, one action unit,
unitarity, locality, Gaussian blocking, Λ as vacuum channel, `c_T = c`) is added in version 2.
-/

@[expose] public section

namespace QEG.N.Gravity.Master

open QEG.N.Gravity

/-- **Master theorem, flow sector (v1).** -/
theorem master_flow
    -- trace flow: `μ_{n+1} = 4 (μ_n + t_n + s_n)` [derived: `CanonicalStep.canonical_scaling`]
    (μ t s B : ℕ → ℝ) (K B₀ : ℝ) (hK : 0 ≤ K)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n))
    -- nonnegative tadpoles [derived: `CanonicalStep.tadpole_nonneg`, masses above `−1`]
    (ht : ∀ n, 0 ≤ t n)
    -- Schur correction bound `|s_n| ≤ 𝔎 B_n²/(1-B_n)` [Paper V, to derive: Schur sandwich]
    (hs : ∀ n, |s n| ≤ K * B n ^ 2 / (1 - B n))
    -- retained–fast mixing `0 ≤ B_n ≤ √2 B₀` [Paper V, to derive: quartic window ⇒ moments]
    (hB0 : B 0 = B₀) (hBnn : ∀ n, 0 ≤ B n) (hB : ∀ n, B n ≤ Real.sqrt 2 * B₀)
    -- small-cell condition [derived at the carrier point: `small_cell_margin`]
    (h5 : 5 * B₀ < 1) (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    -- quartics: one-step window form [derived: `QuarticBeta.beta_relative`, `drift_constant`]
    (u : Fin 3 → ℕ → ℝ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (hustep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η))
    (N : ℕ) (hN : N * (δ + η) ≤ 1 / 2) (hNη : (1 + η) ^ N ≤ 2)
    -- irrelevant coordinates: affine step [Paper V, to derive: Jacobian `≤ 1/4`]
    (r : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ n, r (n + 1) ≤ r n / 4 + C * (B n ^ 2 / (1 - B n))) :
    (∀ n, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) ∧
    (∀ n, B n ≤ 2 * B₀ ∧ 2 * B₀ < 1 / 2) ∧
    (∀ n, r n ≤ r 0 / 4 ^ n + 80 / 9 * C * B₀ ^ 2) := by
  have hB₀ : 0 ≤ B₀ := hB0 ▸ hBnn 0
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hBle : ∀ n, B n ≤ 2 * B₀ := fun n => (hB n).trans (by nlinarith)
  have hBsq : ∀ n, B n ^ 2 ≤ 2 * B₀ ^ 2 := by
    intro n
    have h := hB n
    have : B n ^ 2 ≤ (Real.sqrt 2 * B₀) ^ 2 := pow_le_pow_left₀ (hBnn n) h 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact mass_growth_small_cell μ (fun n => K * B n ^ 2 / (1 - B n)) B K B₀ hK h5 hsmall hμ0
      hB0 hBle hBsq (CanonicalStep.trace_mass_relation μ t s B K hflow ht hs) (fun _ => le_rfl)
  · intro n hn i
    obtain ⟨lo, hi⟩ := QuarticBeta.quartic_window u δ η hδ hη hu hustep N hN hNη n hn i
    have hd : δ + η ≤ 1 / 2 ∨ N = 0 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · exact Or.inr h
      · left; have : (1 : ℝ) ≤ N := by exact_mod_cast h
        nlinarith
    rcases hd with hd | hN0
    · have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
      have b1 : 1 + (n : ℝ) * (-(δ + η)) ≤ (1 + -(δ + η)) ^ n :=
        one_add_mul_le_pow (by linarith) n
      have b2 : (1 + η) ^ n ≤ (1 + η) ^ N := pow_le_pow_right₀ (by linarith) hn
      have hp := hu i
      constructor
      · have : (1 : ℝ) / 2 ≤ (1 - (δ + η)) ^ n := by
          have : (n : ℝ) * (δ + η) ≤ 1 / 2 := by nlinarith
          rw [sub_eq_add_neg]; nlinarith
        nlinarith
      · nlinarith
    · subst hN0
      have : n = 0 := by omega
      subst this
      have := hu i
      constructor <;> linarith
  · intro n; exact ⟨hBle n, mixing_below_half B₀ h5⟩
  · intro n
    exact irrelevant_floor r B C B₀ hC hB₀ h5 hBnn hBle hr n

/-- **Master theorem at the carrier point (v1).** With the certified ranges of the computed
inputs [input], the small-cell condition holds for every extraction norm `𝔎 ≤ 10³⁰`, the
majorant `𝔍₁ = 7/512` and the ratio `R₀ = 9` are derived, and the scale range exceeds the
`143` pair-blocks between the cell and the Hubble length. -/
theorem master_carrier_point (B μ U K γ : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ 7e-46)
    (hμ : 6.5e-52 ≤ μ) (hU0 : 0 < U) (hU : U ≤ 5e-95) (hK0 : 0 ≤ K) (hK : K ≤ 1e30)
    (hγ : 0 < γ) :
    (5 * B < 1 ∧ K * 9 * U * (7 / 512) / 27 < 1 ∧ 4 * K * B ^ 2 / ((1 - B) * μ) < 1) ∧
    (∀ μa μb : ℝ, 0 ≤ μa → 0 ≤ μb → Shell.shell μa μb ≤ 7 / 512) ∧
    (max (9 * γ) (max (6 * γ) γ) / min (9 * γ) (min (6 * γ) γ) = 9) ∧
    143 ≤ ⌊1 / (108 * 9 ^ 2 * U * (7 / 512))⌋₊ :=
  ⟨small_cell_margin B μ U K hB0 hB hμ hU0.le hU hK0 hK,
   fun _ _ ha hb => Shell.shell_le_majorant ha hb,
   (Shell.source_ratio γ hγ).1,
   scale_range_margin U hU0 hU⟩

/-! ## Version 2 -/

open Finset in
/-- Mass growth through the scale range, with the mixing bounds available only up to `N`. -/
theorem mass_growth_upto (μ c B : ℕ → ℝ) (K B₀ : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (h5 : 5 * B₀ < 1) (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    (hB0 : B 0 = B₀) (hB : ∀ n ≤ N, B n ≤ 2 * B₀) (hB2 : ∀ n ≤ N, B n ^ 2 ≤ 2 * B₀ ^ 2)
    (hstep : ∀ n ≤ N, 4 * (μ n - c n) ≤ μ (n + 1))
    (hc : ∀ n ≤ N, c n ≤ K * B n ^ 2 / (1 - B n)) :
    ∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hq : c n ≤ μ n / 4 := by
      refine (hc n (by omega)).trans ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [hB0]
        have hden : 0 < 1 - B₀ := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      · have h3 : (3 : ℝ) ≤ 3 ^ n := by
          calc (3 : ℝ) = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) h
        have hμn : 3 * μ 0 ≤ μ n := le_trans (by nlinarith) ih'
        exact schur_quarter K B₀ (μ 0) (B n) (μ n) hK h5 hsmall (hB n (by omega))
          (hB2 n (by omega)) hμn
    have h1 := hstep n (by omega)
    calc 3 ^ (n + 1) * μ 0 = 3 * (3 ^ n * μ 0) := by ring
      _ ≤ 3 * μ n := by linarith
      _ ≤ μ (n + 1) := by linarith

open Finset in
/-- The irrelevant floor through the scale range. -/
theorem irrelevant_floor_upto (r B : ℕ → ℝ) (C B₀ : ℝ) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀) (N : ℕ)
    (h5 : 5 * B₀ < 1) (hBnn : ∀ n ≤ N, 0 ≤ B n) (hB : ∀ n ≤ N, B n ≤ 2 * B₀)
    (hstep : ∀ n, r (n + 1) ≤ r n / 4 + C * (B n ^ 2 / (1 - B n))) :
    ∀ n ≤ N + 1, r n ≤ r 0 / 4 ^ n + 80 / 9 * C * B₀ ^ 2 := by
  intro n hn
  have hit := irrelevant_iterate r (fun n => B n ^ 2 / (1 - B n)) C hstep n
  have hs : ∀ j ∈ range n, B j ^ 2 / (1 - B j) ≤ 20 / 3 * B₀ ^ 2 := by
    intro j hj
    have hjN : j ≤ N := by have := mem_range.1 hj; omega
    have hden : (3 : ℝ) / 5 ≤ 1 - B j := by linarith [hB j hjN]
    rw [div_le_iff₀ (by linarith)]
    have : B j ^ 2 ≤ 4 * B₀ ^ 2 := by nlinarith [hB j hjN, hBnn j hjN]
    nlinarith [sq_nonneg B₀]
  have hsum : ∑ j ∈ range n, B j ^ 2 / (1 - B j) / 4 ^ (n - 1 - j) ≤ 80 / 9 * B₀ ^ 2 := by
    calc ∑ j ∈ range n, B j ^ 2 / (1 - B j) / 4 ^ (n - 1 - j)
        ≤ ∑ j ∈ range n, 20 / 3 * B₀ ^ 2 * (1 / 4 ^ (n - 1 - j)) := by
          refine sum_le_sum fun j hj => ?_
          rw [div_eq_mul_one_div]
          gcongr
          exact hs j hj
      _ = 20 / 3 * B₀ ^ 2 * ∑ j ∈ range n, (1 : ℝ) / 4 ^ (n - 1 - j) := by rw [mul_sum]
      _ ≤ 20 / 3 * B₀ ^ 2 * (4 / 3) := by gcongr; exact geom_quarter_le n
      _ = 80 / 9 * B₀ ^ 2 := by ring
  calc r n ≤ r 0 / 4 ^ n + C * ∑ j ∈ range n, B j ^ 2 / (1 - B j) / 4 ^ (n - 1 - j) := hit
    _ ≤ r 0 / 4 ^ n + C * (80 / 9 * B₀ ^ 2) := by gcongr
    _ = r 0 / 4 ^ n + 80 / 9 * C * B₀ ^ 2 := by ring

/-- The running quartic ratios. -/
noncomputable def ratio (u : Fin 3 → ℕ → ℝ) (i : Fin 3) (n : ℕ) : ℝ := u i n / u i 0

/-- Upper envelope of the running quartic form, in units of its initial scale `g₀`. -/
noncomputable def gUp (u : Fin 3 → ℕ → ℝ) (g₀ : ℝ) (n : ℕ) : ℝ :=
  g₀ * max (max (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n)

/-- Lower envelope of the running quartic form. -/
noncomputable def gLo (u : Fin 3 → ℕ → ℝ) (g₀ : ℝ) (n : ℕ) : ℝ :=
  g₀ * min (min (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n)

/-- **Master theorem, flow sector (v2).** The mixing bound and the Schur bound are now derived:
the retained–fast bound is the explicit `B_N` of Paper V evaluated on the envelopes of the
running quartic form, and the quartic window is derived from the beta map. -/
theorem master_flow_v2
    -- quartics: one-step window form [derived: `QuarticBeta.beta_relative`, `drift_constant`];
    -- upper side monotone [Paper V: the higher-order remainder is dominated by the quadratic
    -- decrease; with a symmetric remainder the bound is `U₀(1+η)ⁿ`, see `quartic_window`]
    (u : Fin 3 → ℕ → ℝ) (δ η : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (hustep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n)
    (N : ℕ) (hN : (N + 1 : ℕ) * (δ + η) ≤ 1 / 2)
    -- the explicit retained–fast bound `B_N` [definition: Paper V eq. BN]
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀)
    -- trace flow [derived: `CanonicalStep.canonical_scaling`, `tadpole_nonneg`]
    (μ t s : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n, 0 ≤ t n)
    -- Schur correction [derived: `Sandwich.schur_sandwich`; `𝔎` is the extraction norm]
    (hs : ∀ n, |s n| ≤ K * Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2)
    -- small-cell condition [derived at the carrier point: `master_carrier_point`]
    (h5 : 5 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    -- irrelevant coordinates: affine step [derived structure: `Irrelevant.irrelevant_lipschitz`;
    -- source bound: Paper V]
    (r : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ n, r (n + 1) ≤ r n / 4 +
      C * (Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2 /
        (1 - Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n)))) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ u i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ≤
      Real.sqrt 2 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, r n ≤ r 0 / 4 ^ n + 80 / 9 * C * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  set B : ℕ → ℝ := fun n => Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) with hBdef
  set B₀ := Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ with hB₀def
  -- (a) the quartic window, with the monotone upper side
  have hNr : ((N : ℝ) + 1) * (δ + η) ≤ 1 / 2 := by exact_mod_cast hN
  have hd : δ + η ≤ 1 / 2 := by nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hpow : ∀ n ≤ N + 1, (1 : ℝ) / 2 ≤ (1 - (δ + η)) ^ n := by
    intro n hn
    have hnr : (n : ℝ) ≤ N + 1 := by exact_mod_cast hn
    have b1 : 1 + (n : ℝ) * (-(δ + η)) ≤ (1 + -(δ + η)) ^ n := one_add_mul_le_pow (by linarith) n
    have : (n : ℝ) * (δ + η) ≤ 1 / 2 := by nlinarith
    rw [sub_eq_add_neg]; nlinarith
  have hP : ∀ n ≤ N + 1, ∀ i, u i 0 * (1 - (δ + η)) ^ n ≤ u i n ∧ u i n ≤ u i 0 := by
    intro n
    induction n with
    | zero => intro _ i; simp
    | succ n ih =>
      intro hn i
      have IH := ih (by omega)
      have hw : ∀ j, u j 0 / 2 ≤ u j n ∧ u j n ≤ 2 * u j 0 := by
        intro j
        have hp := hu j
        have h12 := hpow n (by omega)
        exact ⟨by nlinarith [(IH j).1], by linarith [(IH j).2]⟩
      obtain ⟨s1, s2⟩ := hustep n hw i
      have h1d : 0 ≤ 1 - (δ + η) := by linarith
      refine ⟨?_, s2.trans (IH i).2⟩
      calc u i 0 * (1 - (δ + η)) ^ (n + 1) = (u i 0 * (1 - (δ + η)) ^ n) * (1 - (δ + η)) := by
            ring
        _ ≤ u i n * (1 - (δ + η)) := by gcongr; exact (IH i).1
        _ ≤ u i (n + 1) := s1
  have hwin : ∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ u i 0 := by
    intro n hn i
    have := hP n hn i
    have hp := hu i
    have h12 := hpow n hn
    exact ⟨by nlinarith [this.1], this.2⟩
  -- (b) the envelopes of the running quartic form
  have hrat : ∀ n ≤ N + 1, ∀ i, 1 / 2 ≤ ratio u i n ∧ ratio u i n ≤ 1 := by
    intro n hn i
    have hp := hu i
    obtain ⟨lo, hi⟩ := hwin n hn i
    unfold ratio
    constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_one hp]; exact hi
  have henv : ∀ n ≤ N + 1, 0 ≤ gUp u g₀ n ∧ gUp u g₀ n ≤ g₀ ∧ g₀ / 2 ≤ gLo u g₀ n := by
    intro n hn
    have r0 := hrat n hn 0
    have r1 := hrat n hn 1
    have r2 := hrat n hn 2
    unfold gUp gLo
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ max (max (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n) :=
        le_trans (by linarith [r0.1]) (le_max_of_le_left (le_max_left _ _))
      positivity
    · have : max (max (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n) ≤ 1 :=
        max_le (max_le r0.2 r1.2) r2.2
      nlinarith
    · have : 1 / 2 ≤ min (min (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n) :=
        le_min (le_min r0.1 r1.1) r2.1
      nlinarith
  -- (c) the mixing bound
  have hBN : ∀ n ≤ N + 1, B n ≤ Real.sqrt 2 * B₀ := by
    intro n hn
    obtain ⟨e0, e1, e2⟩ := henv n hn
    exact Mixing.BN_window hKp hY2 hY3 hY4 hc hnN hg₀ e0 e1 e2
  have hBnn : ∀ n ≤ N + 1, 0 ≤ B n := by
    intro n hn
    obtain ⟨e0, -, -⟩ := henv n hn
    simp only [hBdef, Mixing.BN, Mixing.U2]
    positivity
  have hB₀nn : 0 ≤ B₀ := by simp only [hB₀def, Mixing.BN, Mixing.U2]; positivity
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hB2 : ∀ n ≤ N + 1, B n ≤ 2 * B₀ := fun n hn => (hBN n hn).trans (by nlinarith)
  have hBsq : ∀ n ≤ N + 1, B n ^ 2 ≤ 2 * B₀ ^ 2 := by
    intro n hn
    have : B n ^ 2 ≤ (Real.sqrt 2 * B₀) ^ 2 := pow_le_pow_left₀ (hBnn n hn) (hBN n hn) 2
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at this
  -- (d) mass growth
  have hmass : ∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n := by
    refine mass_growth_upto μ (fun n => K * B n ^ 2 / (1 - B n)) B K B₀ hK N h5 hsmall hμ0
      ?_ (fun n hn => hB2 n (by omega)) (fun n hn => hBsq n (by omega)) ?_ (fun _ _ => le_rfl)
    · simp only [hBdef, hB₀def]
      have e : gUp u g₀ 0 = g₀ ∧ gLo u g₀ 0 = g₀ := by
        have h : ∀ i, ratio u i 0 = 1 := fun i => div_self (hu i).ne'
        simp [gUp, gLo, h]
      rw [e.1, e.2]
    · intro n hn
      have hB1 : 0 < 1 - B n := by linarith [hB2 n (by omega)]
      have hle1 : 1 - B n ≤ 1 := by linarith [hBnn n (by omega)]
      have hsn : |s n| ≤ K * B n ^ 2 / (1 - B n) := by
        refine (hs n).trans ?_
        rw [le_div_iff₀ hB1]
        nlinarith [mul_nonneg hK (sq_nonneg (B n))]
      exact CanonicalStep.trace_mass_step (μ n) (μ (n + 1)) (t n) (s n) K (B n) (hflow n) (ht n) hsn
  -- (e) the irrelevant floor
  have hirr := irrelevant_floor_upto r B C B₀ hC hB₀nn N h5
    (fun n hn => hBnn n (by omega)) (fun n hn => hB2 n (by omega)) hr
  exact ⟨hwin, hBN, hmass, hirr⟩

open Matrix QEG.PaperII in
/-- **Master theorem, kinematic sector (v2).** One phase space, one action unit, unitary and
gapped-pole-preserving finite-resolution dynamics, the invariant quantum-gravitational area, the
cosmological term as the vacuum channel of the trace, and the tensor speed. Each clause is
proved in this formalization with no hypothesis beyond the definitions of its objects. -/
theorem master_kinematic :
    -- one phase space: the symplectic current of every quadratic action with symmetric
    -- coefficients (the Fierz–Pauli action included, `cfp_symm`) is conserved
    (∀ (C : Fin 4 × Fin 4 → Fin 4 → Fin 4 × Fin 4 → Fin 4 → ℝ),
      (∀ a ρ b σ, C a ρ b σ = C b σ a ρ) →
      ∀ (u v : Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ), (∀ a, ContDiff ℝ 2 (u a)) →
      (∀ a, ContDiff ℝ 2 (v a)) → (∀ a x, EL C u a x = 0) → (∀ a x, EL C v a x = 0) →
      ∀ x, ∑ ρ, dd (omega C u v ρ) ρ x = 0) ∧
    -- one action unit: two sectors with the same phase law have the same `ħ`
    (∀ ħ ħ' : ℝ, 0 < ħ → 0 < ħ' →
      (∀ A : ℝ, Complex.exp (Complex.I * ((A / ħ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((A / ħ' : ℝ) : ℂ))) → ħ' = ħ) ∧
    -- the invariant quantum-gravitational area `ħ/(16πζ) = ħG/c³`
    (∀ ħ ζ c : ℝ, 0 < ζ → 0 < c →
      Consequences.qgArea ħ ζ = ħ * Consequences.newtonOf ζ c / c ^ 3) ∧
    -- finite resolution: the evolution of a real symmetric Hessian is unitary
    (∀ (k : ℕ) (K : Matrix (Fin k) (Fin k) ℝ), Kᵀ = K → ∀ t : ℝ,
      (evol (K.map (fun r : ℝ => (r : ℂ))) t)ᴴ * evol (K.map (fun r : ℝ => (r : ℂ))) t = 1) ∧
    -- Gaussian blocking keeps the pole
    (∀ (p q : ℕ) (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin q) ℝ)
      (C : Matrix (Fin q) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ), IsUnit D.det →
      ((Matrix.fromBlocks A B C D).det = 0 ↔ (blocked A B C D).det = 0)) ∧
    -- only the trace channel is rotation invariant
    (∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (∀ R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ, R * M * Rᵀ = M) →
      M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    -- the cosmological term is the vacuum channel
    (∀ G c ρ Λ : ℝ, 0 < G → 0 < c →
      ((c ^ 3 / (16 * Real.pi * G)) * (-2 * Λ) = -ρ / c ↔ Λ = 8 * Real.pi * G * ρ / c ^ 4)) ∧
    -- the tensor speed is `c`
    (∀ (ω c : ℝ) (k : Fin 3 → ℝ), 0 < c → 0 ≤ ω →
      (Consequences.ksq ![ω / c, k 0, k 1, k 2] = 0 ↔
        ω = c * Real.sqrt (∑ i, k i ^ 2))) :=
  ⟨fun C hC _ _ hu hv hEu hEv x => symplectic_conserved C hC hu hv hEu hEv x,
   fun ħ ħ' h h' hh => sector_hbar_eq ħ ħ' h h' hh,
   fun ħ ζ c hζ hc => Consequences.qgArea_eq ħ ζ c hζ hc,
   fun _ K hK t => (real_evolution_unitary K hK t).1,
   fun _ _ A B C D hD => blocking_pole_iff A B C D hD,
   Consequences.rotation_invariant_scalar,
   Consequences.vacuum_channel,
   fun ω c k hc hω => Consequences.tensor_speed ω c k hc hω⟩

end QEG.N.Gravity.Master

/-! ## Version 3: no domination hypothesis, vector form of the irrelevant step -/

namespace QEG.N.Gravity.Master

open QEG.N.Gravity

/-- The Schur correction stays below a quarter of the running trace mass when the mixing bound
carries an extra factor `ζ` with `2ζ²(1-B₀) ≤ 3(1-2B₀)`. -/
theorem schur_quarter_zeta (K B₀ μ₀ Bn μn ζ : ℝ) (hK : 0 ≤ K) (h5 : 5 * B₀ < 1) (_hB0 : 0 ≤ B₀)
    (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ₀) (hBn : Bn ≤ 2 * B₀)
    (hBn2 : Bn ^ 2 ≤ 2 * ζ ^ 2 * B₀ ^ 2) (hζ : 2 * ζ ^ 2 * (1 - B₀) ≤ 3 * (1 - 2 * B₀))
    (hμ : 3 * μ₀ ≤ μn) :
    K * Bn ^ 2 / (1 - Bn) ≤ μn / 4 := by
  have hden : 0 < 1 - Bn := by linarith
  rw [div_le_iff₀ hden]
  have hμ₀ : 0 ≤ μ₀ := by nlinarith
  have e1 : K * Bn ^ 2 ≤ 2 * ζ ^ 2 * K * B₀ ^ 2 := by nlinarith
  have e2 : 2 * ζ ^ 2 * K * B₀ ^ 2 ≤ ζ ^ 2 * ((1 - B₀) * μ₀) / 2 := by
    nlinarith [sq_nonneg ζ]
  have e3 : ζ ^ 2 * ((1 - B₀) * μ₀) / 2 ≤ 3 / 4 * (1 - 2 * B₀) * μ₀ := by nlinarith
  have e4 : 3 / 4 * (1 - 2 * B₀) * μ₀ ≤ μn / 4 * (1 - Bn) := by nlinarith
  linarith

open Finset in
/-- Mass growth through the scale range with the `ζ`-corrected mixing bound. -/
theorem mass_growth_upto_zeta (μ c B : ℕ → ℝ) (K B₀ ζ : ℝ) (hK : 0 ≤ K) (N : ℕ)
    (h5 : 5 * B₀ < 1) (hB0nn : 0 ≤ B₀) (hsmall : 4 * K * B₀ ^ 2 < (1 - B₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    (hζ : 2 * ζ ^ 2 * (1 - B₀) ≤ 3 * (1 - 2 * B₀))
    (hB0 : B 0 = B₀) (hB : ∀ n ≤ N, B n ≤ 2 * B₀) (hB2 : ∀ n ≤ N, B n ^ 2 ≤ 2 * ζ ^ 2 * B₀ ^ 2)
    (hstep : ∀ n ≤ N, 4 * (μ n - c n) ≤ μ (n + 1))
    (hc : ∀ n ≤ N, c n ≤ K * B n ^ 2 / (1 - B n)) :
    ∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hq : c n ≤ μ n / 4 := by
      refine (hc n (by omega)).trans ?_
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        rw [hB0]
        have hden : 0 < 1 - B₀ := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
      · have h3 : (3 : ℝ) ≤ 3 ^ n := by
          calc (3 : ℝ) = 3 ^ 1 := by norm_num
            _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) h
        have hμn : 3 * μ 0 ≤ μ n := le_trans (by nlinarith) ih'
        exact schur_quarter_zeta K B₀ (μ 0) (B n) (μ n) ζ hK h5 hB0nn hsmall (hB n (by omega))
          (hB2 n (by omega)) hζ hμn
    have h1 := hstep n (by omega)
    calc 3 ^ (n + 1) * μ 0 = 3 * (3 ^ n * μ 0) := by ring
      _ ≤ 3 * μ n := by linarith
      _ ≤ μ (n + 1) := by linarith

/-- The mixing bound with an upper envelope `g_up ≤ ζ g₀`. -/
theorem BN_window_zeta {K Y2 Y3 Y4 c nN g₀ g_up g_lo ζ : ℝ} (hK : 0 ≤ K) (hY2 : 0 ≤ Y2)
    (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4) (hc : 0 < c) (hn : 0 ≤ nN) (hg₀ : 0 < g₀) (hζ : 1 ≤ ζ)
    (hup0 : 0 ≤ g_up) (hup : g_up ≤ ζ * g₀) (hlo : g₀ / 2 ≤ g_lo) :
    Mixing.BN K Y2 Y3 Y4 c nN g_up g_lo ≤ ζ * (Real.sqrt 2 * Mixing.BN K Y2 Y3 Y4 c nN g₀ g₀) := by
  have hg : g_up / ζ ≤ g₀ := by rw [div_le_iff₀ (by linarith)]; linarith
  have hw := Mixing.BN_window (g_up := g_up / ζ) hK hY2 hY3 hY4 hc hn hg₀
    (div_nonneg hup0 (by linarith)) hg hlo
  have e : Mixing.BN K Y2 Y3 Y4 c nN g_up g_lo = ζ * Mixing.BN K Y2 Y3 Y4 c nN (g_up / ζ) g_lo := by
    unfold Mixing.BN; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hw (by linarith)

/-- **Master theorem, flow sector (v3).** No domination hypothesis on the quartic remainder: the
remainder is bounded by a relative `η` in both directions and its accumulated effect enters
through `ζ ≥ (1+η)^{N+1}`. The irrelevant step is derived from the vector form of the block map
(diagonal linear part `≤ 1/4`, generated source bounded by the Schur remainder). -/
theorem master_flow_v3
    -- quartics [derived: `QuarticBeta.beta_relative`, `drift_constant`; the relative bound `η`
    -- of the degree-three remainder is Paper V, eq. `qegalphaeta3`]
    (u : Fin 3 → ℕ → ℝ) (δ η ζ : ℝ) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : ∀ i, 0 < u i 0)
    (hustep : ∀ n, (∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0) →
      ∀ i, u i n * (1 - (δ + η)) ≤ u i (n + 1) ∧ u i (n + 1) ≤ u i n * (1 + η))
    (N : ℕ) (hN : (N + 1 : ℕ) * (δ + η) ≤ 1 / 2) (hζη : (1 + η) ^ (N + 1) ≤ ζ)
    (hζ2 : ζ ≤ 11 / 10)
    -- the explicit retained–fast bound `B_N` [definition: Paper V eq. BN]
    (Kp Y2 Y3 Y4 c nN g₀ : ℝ) (hKp : 0 ≤ Kp) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hc : 0 < c) (hnN : 0 ≤ nN) (hg₀ : 0 < g₀)
    -- trace flow [derived: `CanonicalStep.canonical_scaling`, `tadpole_nonneg`]
    (μ t s : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hflow : ∀ n, μ (n + 1) = 4 * (μ n + t n + s n)) (ht : ∀ n, 0 ≤ t n)
    -- Schur correction [derived: `Sandwich.schur_sandwich`; `𝔎` is the extraction norm]
    (hs : ∀ n, |s n| ≤ K * Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2)
    -- small-cell condition [derived at the carrier point: `master_carrier_point`]
    (h5 : 10 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ < 1)
    (hsmall : 4 * K * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2 <
      (1 - Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) * μ 0) (hμ0 : 0 ≤ μ 0)
    -- irrelevant coordinates in vector form [derived: `Irrelevant.irrelevant_lipschitz`,
    -- `engineering_diag`; source = Schur remainder, extraction norm `C`]
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (hJ : ∀ k, |J k| ≤ 1 / 4)
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n) (C : ℝ) (hC : 0 ≤ C)
    (hG : ∀ n, ‖G n‖ ≤ C * Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ^ 2) :
    (∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0) ∧
    (∀ n ≤ N + 1, Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) ≤
      2 * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀) ∧
    (∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n) ∧
    (∀ n ≤ N + 1, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * C * Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ ^ 2) := by
  set B : ℕ → ℝ := fun n => Mixing.BN Kp Y2 Y3 Y4 c nN (gUp u g₀ n) (gLo u g₀ n) with hBdef
  set B₀ := Mixing.BN Kp Y2 Y3 Y4 c nN g₀ g₀ with hB₀def
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hζ1 : 1 ≤ ζ := le_trans (one_le_pow₀ (by linarith)) hζη
  have hζpow : ∀ n ≤ N + 1, (1 + η) ^ n ≤ ζ := fun n hn =>
    (pow_le_pow_right₀ (by linarith) hn).trans hζη
  have hζle2 : (1 + η) ^ (N + 1) ≤ 2 := hζη.trans (by linarith)
  -- (a) the quartic window
  have hNr : ((N + 1 : ℕ) : ℝ) * (δ + η) ≤ 1 / 2 := hN
  have hwin0 := QuarticBeta.quartic_window u δ η hδ hη hu hustep (N + 1) hNr hζle2
  have hpow : ∀ n ≤ N + 1, (1 : ℝ) / 2 ≤ (1 - (δ + η)) ^ n := by
    intro n hn
    have hnr : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    have hd : δ + η ≤ 1 / 2 := by
      have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
      nlinarith
    have b1 : 1 + (n : ℝ) * (-(δ + η)) ≤ (1 + -(δ + η)) ^ n := one_add_mul_le_pow (by linarith) n
    have : (n : ℝ) * (δ + η) ≤ 1 / 2 := by nlinarith
    rw [sub_eq_add_neg]; nlinarith
  have hwin : ∀ n ≤ N + 1, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ ζ * u i 0 := by
    intro n hn i
    obtain ⟨lo, hi⟩ := hwin0 n hn i
    have hp := hu i
    have h12 := hpow n hn
    have hz := hζpow n hn
    exact ⟨by nlinarith, by nlinarith⟩
  -- (b) envelopes
  have hrat : ∀ n ≤ N + 1, ∀ i, 1 / 2 ≤ ratio u i n ∧ ratio u i n ≤ ζ := by
    intro n hn i
    have hp := hu i
    obtain ⟨lo, hi⟩ := hwin n hn i
    unfold ratio
    constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_le_iff₀ hp]; exact hi
  have henv : ∀ n ≤ N + 1, 0 ≤ gUp u g₀ n ∧ gUp u g₀ n ≤ ζ * g₀ ∧ g₀ / 2 ≤ gLo u g₀ n := by
    intro n hn
    have r0 := hrat n hn 0
    have r1 := hrat n hn 1
    have r2 := hrat n hn 2
    unfold gUp gLo
    refine ⟨?_, ?_, ?_⟩
    · have : 0 ≤ max (max (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n) :=
        le_trans (by linarith [r0.1]) (le_max_of_le_left (le_max_left _ _))
      positivity
    · have : max (max (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n) ≤ ζ :=
        max_le (max_le r0.2 r1.2) r2.2
      nlinarith
    · have : 1 / 2 ≤ min (min (ratio u 0 n) (ratio u 1 n)) (ratio u 2 n) :=
        le_min (le_min r0.1 r1.1) r2.1
      nlinarith
  -- (c) mixing
  have hB₀nn : 0 ≤ B₀ := by simp only [hB₀def, Mixing.BN, Mixing.U2]; positivity
  have hBN : ∀ n ≤ N + 1, B n ≤ ζ * (Real.sqrt 2 * B₀) := by
    intro n hn
    obtain ⟨e0, e1, e2⟩ := henv n hn
    exact BN_window_zeta hKp hY2 hY3 hY4 hc hnN hg₀ hζ1 e0 e1 e2
  have hBnn : ∀ n ≤ N + 1, 0 ≤ B n := by
    intro n hn
    obtain ⟨e0, -, -⟩ := henv n hn
    simp only [hBdef, Mixing.BN, Mixing.U2]
    positivity
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt (9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hζs : ζ * Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hB2 : ∀ n ≤ N + 1, B n ≤ 2 * B₀ := fun n hn => (hBN n hn).trans (by nlinarith)
  have hBsq : ∀ n ≤ N + 1, B n ^ 2 ≤ 2 * ζ ^ 2 * B₀ ^ 2 := by
    intro n hn
    have : B n ^ 2 ≤ (ζ * (Real.sqrt 2 * B₀)) ^ 2 := pow_le_pow_left₀ (hBnn n hn) (hBN n hn) 2
    calc B n ^ 2 ≤ (ζ * (Real.sqrt 2 * B₀)) ^ 2 := this
      _ = 2 * ζ ^ 2 * B₀ ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hζc : 2 * ζ ^ 2 * (1 - B₀) ≤ 3 * (1 - 2 * B₀) := by
    have : ζ ^ 2 ≤ 121 / 100 := by nlinarith
    nlinarith
  -- (d) mass growth
  have h5' : 5 * B₀ < 1 := by linarith
  have hmass : ∀ n ≤ N + 1, 3 ^ n * μ 0 ≤ μ n := by
    refine mass_growth_upto_zeta μ (fun n => K * B n ^ 2 / (1 - B n)) B K B₀ ζ hK N h5' hB₀nn hsmall
      hμ0 hζc ?_ (fun n hn => hB2 n (by omega)) (fun n hn => hBsq n (by omega)) ?_
      (fun _ _ => le_rfl)
    · simp only [hBdef, hB₀def]
      have e : gUp u g₀ 0 = g₀ ∧ gLo u g₀ 0 = g₀ := by
        have h : ∀ i, ratio u i 0 = 1 := fun i => div_self (hu i).ne'
        simp [gUp, gLo, h]
      rw [e.1, e.2]
    · intro n hn
      have hB1 : 0 < 1 - B n := by linarith [hB2 n (by omega)]
      have hle1 : 1 - B n ≤ 1 := by linarith [hBnn n (by omega)]
      have hsn : |s n| ≤ K * B n ^ 2 / (1 - B n) := by
        refine (hs n).trans ?_
        rw [le_div_iff₀ hB1]
        nlinarith [mul_nonneg hK (sq_nonneg (B n))]
      exact CanonicalStep.trace_mass_step (μ n) (μ (n + 1)) (t n) (s n) K (B n) (hflow n) (ht n) hsn
  -- (e) the irrelevant step from the vector form
  have hlin : ∀ x : ι → ℝ, ‖(fun k => J k * x k)‖ ≤ ‖x‖ / 4 := by
    intro x
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have := norm_le_pi_norm x k
    rw [Real.norm_eq_abs] at this
    calc |J k| * |x k| ≤ 1 / 4 * ‖x‖ := by
          gcongr
          exact hJ k
      _ = ‖x‖ / 4 := by ring
  have hr : ∀ n ≤ N + 1, ‖R (n + 1)‖ ≤ ‖R n‖ / 4 + C * (B n ^ 2 / (1 - B n)) := by
    intro n hn
    rw [hR n]
    have hB1 : 0 < 1 - B n := by linarith [hB2 n hn]
    have hle1 : 1 - B n ≤ 1 := by linarith [hBnn n hn]
    calc ‖(fun k => J k * R n k) + G n‖ ≤ ‖(fun k => J k * R n k)‖ + ‖G n‖ := norm_add_le _ _
      _ ≤ ‖R n‖ / 4 + C * B n ^ 2 := add_le_add (hlin _) (hG n)
      _ ≤ ‖R n‖ / 4 + C * (B n ^ 2 / (1 - B n)) := by
          gcongr
          rw [le_div_iff₀ hB1]
          nlinarith [sq_nonneg (B n)]
  -- iterate up to `N + 1`, continuing the sequence beyond `N + 1` by pure contraction
  set r' : ℕ → ℝ := fun n => if n ≤ N + 1 then ‖R n‖ else ‖R (N + 1)‖ / 4 ^ (n - (N + 1))
    with hr'
  set B' : ℕ → ℝ := fun n => if n ≤ N then B n else 0 with hB'
  have hstep' : ∀ n, r' (n + 1) ≤ r' n / 4 + C * (B' n ^ 2 / (1 - B' n)) := by
    intro n
    rcases Nat.lt_or_ge n (N + 1) with h | h
    · have h1 : n + 1 ≤ N + 1 := h
      have h2 : n ≤ N + 1 := by omega
      have h3 : n ≤ N := by omega
      simp only [hr', hB', if_pos h1, if_pos h2, if_pos h3]
      exact hr n (by omega)
    · have h1 : ¬ (n + 1 ≤ N + 1) := by omega
      simp only [hr', hB', if_neg h1, if_neg (show ¬ n ≤ N by omega)]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_one,
        mul_zero, add_zero]
      rcases Nat.eq_or_lt_of_le h with h' | h'
      · subst h'
        simp
      · simp only [if_neg (show ¬ n ≤ N + 1 by omega)]
        rw [show n + 1 - (N + 1) = (n - (N + 1)) + 1 by omega, pow_succ]
        rw [div_div]
  have hfloor := irrelevant_floor_upto r' B' C B₀ hC hB₀nn N h5'
    (fun n hn => by simp only [hB', if_pos hn]; exact hBnn n (by omega))
    (fun n hn => by simp only [hB', if_pos hn]; exact hB2 n (by omega)) hstep'
  refine ⟨hwin, hB2, hmass, fun n hn => ?_⟩
  have := hfloor n hn
  have h0 : r' 0 = ‖R 0‖ := by simp [hr']
  have hn' : r' n = ‖R n‖ := by simp [hr', hn]
  rw [h0, hn'] at this
  exact this

end QEG.N.Gravity.Master
