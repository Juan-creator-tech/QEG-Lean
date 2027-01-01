module

public import Mathlib
public import QEG.PaperVN.PoleCellsN

/-!
# Paper V v66, Supp. Prop. S1.30 on the scale range `n ≤ N`

The cell flow of the trace and shear masses is followed through a finite scale range `n ≤ N`
(in the text `N = n_*`, the range of Thm. S1.43). On it:

* `CellFlowN`: the flow, the flow domain `μ_τ ≥ −1/4`, `−1/4 ≤ μ_S ≤ 1/4`, and the remainder bounds,
  for `n ≤ N`.
* `finite_bounds`: an orbit with the end conditions `μ_{S,N} = 0`, `μ_{τ,N} = 4ᴺ·3ν` has
  `0 ≤ μ_{τ,n} ≤ 4ⁿ·3ν` and `−5γ₄ < μ_{S,n} ≤ 0` for every `n ≤ N`.
* `finite_unique`: two such orbits coincide.
* `finite_sensitivity`: any orbit in the domain with the trace end condition has initial values within
  `(1/4)·2⁻ᴺ` (sum of the two differences) of those of the pole orbit.
* `finite_exists`: the pole orbit exists (backward construction, one contraction per step).
* `finite_window`, `cell_digits_N`, `free_shear_N`: the printed values on the finite range.

*Superseded by the volume weight `c₂ = ρ_vac/8`*: stated for the old trace target `3ν`; the carrier chain uses
`PoleRunning.cell_digits_R` and `FastPoleCited.pole_coupled` with target `3ν/4`.
-/

@[expose] public section

open Real Finset

namespace QEG.PaperVN.PoleFinite

open QEG.UnifN QEG.Unification.Chain

/-- The cell flow through the scale range `n ≤ N`, with remainder sequences `rτ`, `rS`. -/
structure CellFlowN (γ : ℝ) (N : ℕ) (μτ μS rτ rS : ℕ → ℝ) : Prop where
  dom_τ : ∀ n ≤ N, -(1 / 4) ≤ μτ n
  dom_S : ∀ n ≤ N, -(1 / 4) ≤ μS n ∧ μS n ≤ 1 / 4
  rem_τ : ∀ n < N, |rτ n| ≤ 3.1e-90
  rem_S : ∀ n < N, |rS n| ≤ 3.1e-90
  flow_τ : ∀ n < N, μτ (n + 1) = 4 * (μτ n + γ * (srcT (μτ n) (μS n) + rτ n))
  flow_S : ∀ n < N, μS (n + 1) = 4 * (μS n + γ * (srcS (μτ n) (μS n) + rS n))

/-- **Bounds along the pole orbit of the finite range.** -/
theorem finite_bounds {ν γ : ℝ} (hν : 5.4e-53 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {μτ μS rτ rS : ℕ → ℝ} (F : CellFlowN γ N μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * ν)) (hSN : μS N = 0) :
    ∀ n ≤ N, 0 ≤ μτ n ∧ μτ n ≤ 4 ^ n * (3 * ν) ∧ -(5 * γ) < μS n ∧ μS n ≤ 0 := by
  -- first pass: the shear coordinate is nonpositive and small, the trace coordinate is bounded
  have key : ∀ m ≤ N, 4 ^ (N - m) * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ (N - m) ∧
      μτ (N - m) ≤ 4 ^ (N - m) * (3 * ν) ∧ -(4 / 3 * (3.562 * γ + 3.1e-90 * γ)) ≤ μS (N - m) ∧
      μS (N - m) ≤ 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, hτN, hSN, le_refl, true_and, and_true]
      constructor
      · nlinarith
      · nlinarith
    | succ m ih =>
      intro hm
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      set n := N - (m + 1) with hn
      have hn1 : n + 1 = N - m := by omega
      have hnN : n < N := by omega
      rw [← hn1] at a1 a2 a3 a4
      have dτ := F.dom_τ n hnN.le
      obtain ⟨dS0, dS1⟩ := F.dom_S n hnN.le
      have fτ := F.flow_τ n hnN
      have fS := F.flow_S n hnN
      have rτb := abs_le.mp (F.rem_τ n hnN)
      have rSb := abs_le.mp (F.rem_S n hnN)
      have sT := srcT_dom dτ dS0
      have sS := srcS_low dτ dS0 dS1
      have sS2 := (srcS_dom dτ dS0).2
      have h4 : (4 : ℝ) ^ (n + 1) = 4 * 4 ^ n := by rw [pow_succ]; ring
      -- the shear coordinate
      have hS_le : μS n ≤ 0 := by nlinarith
      have hS_ge0 : -(1 / 10 ^ 80) ≤ μS n := by nlinarith
      -- the trace coordinate: nonnegative source
      have hv := fastVar_low dS0 dS1
      have hT_lo : 4 ^ n * (3 * ν) - 4 / 3 * (17 * γ) ≤ μτ n := by nlinarith
      have hT0 : 0 ≤ μτ n := by
        have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have sS3 := (srcS_window hT0 hS_ge0 hS_le).2
      have hpos : 0 ≤ srcT (μτ n) (μS n) + rτ n := by
        have : 15 * 0.32 ≤ srcT (μτ n) (μS n) := by
          unfold srcT
          have := QEG.N.Gravity.CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ n by linarith)
          nlinarith
        linarith
      refine ⟨hT_lo, ?_, ?_, hS_le⟩
      · nlinarith
      · nlinarith
  intro n hn
  obtain ⟨a1, a2, a3, a4⟩ := key (N - n) (by omega)
  rw [show N - (N - n) = n by omega] at a1 a2 a3 a4
  have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  refine ⟨by nlinarith, a2, by nlinarith, a4⟩

/-- The sources with the remainder functions, on the flow domain. -/
noncomputable def FT (rτ : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ := srcT a b + rτ n a b
noncomputable def FS (rS : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (a b : ℝ) : ℝ := srcS a b + rS n a b

theorem FT_lip {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) {a b a' b' : ℝ}
    (h : InDom a b) (h' : InDom a' b') : |FT rτ n a b - FT rτ n a' b'| ≤ 5.5 * (|a - a'| + |b - b'|) := by
  have s := srcT_lip h.1 h.2.1 h'.1 h'.2.1
  have r := hr.lipτ n a b a' b' h h'
  have e : FT rτ n a b - FT rτ n a' b' = (srcT a b - srcT a' b') + (rτ n a b - rτ n a' b') := by
    unfold FT; ring
  rw [e]
  have := abs_add_le (srcT a b - srcT a' b') (rτ n a b - rτ n a' b')
  nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b')]

theorem FS_lip {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) {a b a' b' : ℝ}
    (h : InDom a b) (h' : InDom a' b') : |FS rS n a b - FS rS n a' b'| ≤ 5.5 * (|a - a'| + |b - b'|) := by
  have s := srcS_lip h.1 h.2.1 h'.1 h'.2.1
  have r := hr.lipS n a b a' b' h h'
  have e : FS rS n a b - FS rS n a' b' = (srcS a b - srcS a' b') + (rS n a b - rS n a' b') := by
    unfold FS; ring
  rw [e]
  have := abs_add_le (srcS a b - srcS a' b') (rS n a b - rS n a' b')
  nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b')]

/-- **Backward contraction of the differences.** Two orbits in the flow domain through `N`:
`D_n ≤ D_{n+1}/(4(1 − 11γ))`, `D_n = |Δμ_τ| + |Δμ_S|`, hence `D_0 ≤ D_N · 2⁻ᴺ`. -/
theorem backward_contraction {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowN γ N μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowN γ N μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n))) :
    |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ (1 / 2) ^ N * (|μτ N - μτ' N| + |μS N - μS' N|) := by
  have step : ∀ n < N, |μτ n - μτ' n| + |μS n - μS' n| ≤
      (1 / 2) * (|μτ (n + 1) - μτ' (n + 1)| + |μS (n + 1) - μS' (n + 1)|) := by
    intro n hn
    have d : InDom (μτ n) (μS n) := ⟨F.dom_τ n hn.le, (F.dom_S n hn.le).1, (F.dom_S n hn.le).2⟩
    have d' : InDom (μτ' n) (μS' n) := ⟨F'.dom_τ n hn.le, (F'.dom_S n hn.le).1, (F'.dom_S n hn.le).2⟩
    have l1 := FT_lip hr n d d'
    have l2 := FS_lip hr n d d'
    have f1 := F.flow_τ n hn
    have f2 := F.flow_S n hn
    have g1 := F'.flow_τ n hn
    have g2 := F'.flow_S n hn
    unfold FT at l1; unfold FS at l2
    set D := |μτ n - μτ' n| + |μS n - μS' n|
    set E := |μτ (n + 1) - μτ' (n + 1)| + |μS (n + 1) - μS' (n + 1)|
    have e1 : μτ n - μτ' n = (μτ (n + 1) - μτ' (n + 1)) / 4 -
        γ * ((srcT (μτ n) (μS n) + rτ n (μτ n) (μS n)) - (srcT (μτ' n) (μS' n) + rτ n (μτ' n) (μS' n))) := by
      rw [f1, g1]; ring
    have e2 : μS n - μS' n = (μS (n + 1) - μS' (n + 1)) / 4 -
        γ * ((srcS (μτ n) (μS n) + rS n (μτ n) (μS n)) - (srcS (μτ' n) (μS' n) + rS n (μτ' n) (μS' n))) := by
      rw [f2, g2]; ring
    have b1 : |μτ n - μτ' n| ≤ |μτ (n + 1) - μτ' (n + 1)| / 4 + γ * (5.5 * D) := by
      rw [e1]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hγ0]
      gcongr
    have b2 : |μS n - μS' n| ≤ |μS (n + 1) - μS' (n + 1)| / 4 + γ * (5.5 * D) := by
      rw [e2]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hγ0]
      gcongr
    have hD : D ≤ E / 4 + 11 * γ * D := by simp only [D, E] at *; linarith
    have hD0 : 0 ≤ D := by positivity
    have : (1 - 11 * γ) * D ≤ E / 4 := by linarith
    have hc : (1 : ℝ) / 2 ≤ 1 - 11 * γ := by linarith
    nlinarith
  have hall : ∀ m ≤ N, |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤
      (1 / 2) ^ m * (|μτ m - μτ' m| + |μS m - μS' m|) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have := step m (by omega)
      have h1 := ih (by omega)
      calc _ ≤ (1 / 2) ^ m * (|μτ m - μτ' m| + |μS m - μS' m|) := h1
        _ ≤ (1 / 2) ^ m * ((1 / 2) * (|μτ (m + 1) - μτ' (m + 1)| + |μS (m + 1) - μS' (m + 1)|)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [pow_succ]; ring
  exact hall N le_rfl

/-- **Uniqueness on the finite range.** Two orbits with the same end conditions coincide at `0`,
and hence along the range. -/
theorem finite_unique {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowN γ N μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowN γ N μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)))
    (hτ : μτ N = μτ' N) (hS : μS N = μS' N) : μτ 0 = μτ' 0 ∧ μS 0 = μS' 0 := by
  have h := backward_contraction hγ0 hγ hr F F'
  rw [hτ, hS, sub_self, sub_self, abs_zero, add_zero, mul_zero] at h
  have a := abs_nonneg (μτ 0 - μτ' 0)
  have b := abs_nonneg (μS 0 - μS' 0)
  constructor
  · have : |μτ 0 - μτ' 0| = 0 := by linarith
    linarith [abs_eq_zero.mp this, sub_eq_zero.mp (abs_eq_zero.mp this)]
  · have : |μS 0 - μS' 0| = 0 := by linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp this)

/-- **Sensitivity on the finite range.** An orbit staying in the flow domain through `N` with the
trace end condition has its initial values within `(1/4)·2⁻ᴺ` of those of the pole orbit. -/
theorem finite_sensitivity {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {N : ℕ}
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowN γ N μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowN γ N μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)))
    (hτ : μτ N = μτ' N) (hS : μS N = 0) :
    |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ 1 / 4 * (1 / 2) ^ N := by
  have h := backward_contraction hγ0 hγ hr F F'
  rw [hτ, hS, sub_self, abs_zero, zero_add, zero_sub, abs_neg] at h
  have hb : |μS' N| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(F'.dom_S N le_rfl).1], (F'.dom_S N le_rfl).2⟩
  calc _ ≤ (1 / 2) ^ N * |μS' N| := h
    _ ≤ (1 / 2) ^ N * (1 / 4) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- the clamped sources -/
noncomputable def G1 (rτ : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ := FT rτ n (clT p.1) (clS p.2)
noncomputable def G2 (rS : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ := FS rS n (clT p.1) (clS p.2)

theorem cl_dom (p : ℝ × ℝ) : InDom (clT p.1) (clS p.2) := ⟨clT_dom _, (clS_dom _).1, (clS_dom _).2⟩

theorem G1_bound {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) (p : ℝ × ℝ) : |G1 rτ n p| ≤ 17 := by
  obtain ⟨d1, d2, d3⟩ := cl_dom p
  have s := srcT_dom d1 d2
  have r := abs_le.1 (hr.bd_τ n _ _ (cl_dom p))
  unfold G1 FT; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem G2_bound {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) (p : ℝ × ℝ) : |G2 rS n p| ≤ 17 := by
  obtain ⟨d1, d2, d3⟩ := cl_dom p
  have s := srcS_dom d1 d2
  have r := abs_le.1 (hr.bd_S n _ _ (cl_dom p))
  unfold G2 FS; exact abs_le.2 ⟨by linarith, by linarith⟩

theorem G_lip {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (n : ℕ) (p q : ℝ × ℝ) :
    |G1 rτ n p - G1 rτ n q| ≤ 11 * dist p q ∧ |G2 rS n p - G2 rS n q| ≤ 11 * dist p q := by
  have l1 := FT_lip hr n (cl_dom p) (cl_dom q)
  have l2 := FS_lip hr n (cl_dom p) (cl_dom q)
  have c1 := clT_lip p.1 q.1
  have c2 := clS_lip p.2 q.2
  have d1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have d2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, ← Real.dist_eq (p.2)]; exact le_max_right _ _
  unfold G1 G2
  constructor <;> nlinarith [abs_nonneg (clT p.1 - clT q.1), abs_nonneg (clS p.2 - clS q.2)]

/-- the backward step map at scale `n` towards the target `q` -/
noncomputable def Psi (γ : ℝ) (rτ rS : ℕ → ℝ → ℝ → ℝ) (n : ℕ) (q : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 / 4 - γ * G1 rτ n p, q.2 / 4 - γ * G2 rS n p)

theorem Psi_contracting {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {rτ rS : ℕ → ℝ → ℝ → ℝ}
    (hr : RemaindersW rτ rS) (n : ℕ) (q : ℝ × ℝ) :
    ContractingWith (Real.toNNReal (11 * γ)) (Psi γ rτ rS n q) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun p p' => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]; norm_num; linarith
  · rw [Real.coe_toNNReal _ (by positivity), Prod.dist_eq]
    obtain ⟨l1, l2⟩ := G_lip hr n p p'
    simp only [Psi, Real.dist_eq]
    apply max_le
    · rw [show q.1 / 4 - γ * G1 rτ n p - (q.1 / 4 - γ * G1 rτ n p') = -(γ * (G1 rτ n p - G1 rτ n p')) by ring,
        abs_neg, abs_mul, abs_of_pos hγ0]
      nlinarith
    · rw [show q.2 / 4 - γ * G2 rS n p - (q.2 / 4 - γ * G2 rS n p') = -(γ * (G2 rS n p - G2 rS n p')) by ring,
        abs_neg, abs_mul, abs_of_pos hγ0]
      nlinarith

/-- **Existence of the pole orbit on the finite range** (backward construction from the end conditions
`μ_{τ,N} = 4ᴺ·3ν`, `μ_{S,N} = 0`, one contraction per scale step). -/
theorem finite_exists {ν γ : ℝ} (hν : 5.4e-53 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (N : ℕ) :
    ∃ μτ μS : ℕ → ℝ, CellFlowN γ N μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μτ N = 4 ^ N * (3 * ν) ∧ μS N = 0 := by
  let back : ℕ → ℝ × ℝ → ℝ × ℝ := fun n q =>
    ContractingWith.fixedPoint (Psi γ rτ rS n q) (Psi_contracting hγ0 hγ hr n q)
  have hfix : ∀ n q, Psi γ rτ rS n q (back n q) = back n q := fun n q =>
    ContractingWith.fixedPoint_isFixedPt (Psi_contracting hγ0 hγ hr n q)
  let st : ℕ → ℝ × ℝ := fun m => Nat.rec ((4 : ℝ) ^ N * (3 * ν), (0 : ℝ))
    (fun m q => back (N - (m + 1)) q) m
  have st0 : st 0 = ((4 : ℝ) ^ N * (3 * ν), 0) := rfl
  have stS : ∀ m, st (m + 1) = back (N - (m + 1)) (st m) := fun m => rfl
  set c := 4 / 3 * (17 * γ) with hc
  -- bounds along the backward construction
  have bd : ∀ m ≤ N, 4 ^ (N - m) * (3 * ν) - c ≤ (st m).1 ∧ |(st m).2| ≤ c := by
    intro m
    induction m with
    | zero => intro _; simp only [st0, Nat.sub_zero, abs_zero]; constructor <;> nlinarith
    | succ m ih =>
      intro hm
      obtain ⟨a1, a2⟩ := ih (by omega)
      have hf := hfix (N - (m + 1)) (st m)
      rw [← stS] at hf
      have e1 : (st (m + 1)).1 = (st m).1 / 4 - γ * G1 rτ (N - (m + 1)) (st (m + 1)) := by
        have := congrArg Prod.fst hf; simp only [Psi] at this; linarith
      have e2 : (st (m + 1)).2 = (st m).2 / 4 - γ * G2 rS (N - (m + 1)) (st (m + 1)) := by
        have := congrArg Prod.snd hf; simp only [Psi] at this; linarith
      have b1 := abs_le.mp (G1_bound hr (N - (m + 1)) (st (m + 1)))
      have b2 := abs_le.mp (G2_bound hr (N - (m + 1)) (st (m + 1)))
      have h4 : (4 : ℝ) ^ (N - m) = 4 * 4 ^ (N - (m + 1)) := by
        rw [show N - m = N - (m + 1) + 1 by omega, pow_succ]; ring
      have a2' := abs_le.mp a2
      constructor
      · rw [e1]; nlinarith
      · rw [e2, abs_le]; constructor <;> nlinarith
  let μτ : ℕ → ℝ := fun n => (st (N - n)).1
  let μS : ℕ → ℝ := fun n => (st (N - n)).2
  have hc1 : c ≤ 1 / 10 ^ 80 := by rw [hc]; nlinarith
  have domτ : ∀ n ≤ N, 0 ≤ μτ n := by
    intro n hn
    obtain ⟨a1, -⟩ := bd (N - n) (by omega)
    rw [show N - (N - n) = n by omega] at a1
    have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    show 0 ≤ (st (N - n)).1; nlinarith
  have domS : ∀ n ≤ N, |μS n| ≤ c := fun n hn => (bd (N - n) (by omega)).2
  have clTe : ∀ n ≤ N, clT (μτ n) = μτ n := fun n hn => clT_of (by linarith [domτ n hn])
  have clSe : ∀ n ≤ N, clS (μS n) = μS n := fun n hn => by
    have := abs_le.mp (domS n hn); exact clS_of (by nlinarith) (by nlinarith)
  have dom : ∀ n ≤ N, InDom (μτ n) (μS n) := fun n hn => by
    have := abs_le.mp (domS n hn)
    exact ⟨by linarith [domτ n hn], by nlinarith, by nlinarith⟩
  refine ⟨μτ, μS, ⟨fun n hn => (dom n hn).1, fun n hn => ⟨(dom n hn).2.1, (dom n hn).2.2⟩,
    fun n hn => hr.bd_τ n _ _ (dom n hn.le), fun n hn => hr.bd_S n _ _ (dom n hn.le), ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    have hm : N - n = (N - (n + 1)) + 1 := by omega
    have hf := hfix (N - ((N - (n + 1)) + 1)) (st (N - (n + 1)))
    rw [← stS, ← hm, show N - (N - n) = n by omega] at hf
    have e1 : (st (N - n)).1 = (st (N - (n + 1))).1 / 4 - γ * G1 rτ n (st (N - n)) := by
      have := congrArg Prod.fst hf; simp only [Psi] at this; linarith
    show (st (N - (n + 1))).1 = 4 * ((st (N - n)).1 + γ * (srcT (μτ n) (μS n) + rτ n (μτ n) (μS n)))
    have : G1 rτ n (st (N - n)) = srcT (μτ n) (μS n) + rτ n (μτ n) (μS n) := by
      unfold G1 FT; rw [clTe n hn.le, clSe n hn.le]
    rw [this] at e1; linarith
  · intro n hn
    have hm : N - n = (N - (n + 1)) + 1 := by omega
    have hf := hfix (N - ((N - (n + 1)) + 1)) (st (N - (n + 1)))
    rw [← stS, ← hm, show N - (N - n) = n by omega] at hf
    have e2 : (st (N - n)).2 = (st (N - (n + 1))).2 / 4 - γ * G2 rS n (st (N - n)) := by
      have := congrArg Prod.snd hf; simp only [Psi] at this; linarith
    show (st (N - (n + 1))).2 = 4 * ((st (N - n)).2 + γ * (srcS (μτ n) (μS n) + rS n (μτ n) (μS n)))
    have : G2 rS n (st (N - n)) = srcS (μτ n) (μS n) + rS n (μτ n) (μS n) := by
      unfold G2 FS; rw [clTe n hn.le, clSe n hn.le]
    rw [this] at e2; linarith
  · show (st (N - N)).1 = _; rw [Nat.sub_self, st0]
  · show (st (N - N)).2 = _; rw [Nat.sub_self, st0]

/-- **Finite closed form.** -/
theorem closed_form_N (x g : ℕ → ℝ) {N : ℕ} (hx : ∀ n < N, x (n + 1) = 4 * (x n + g n)) :
    ∀ n ≤ N, x n = 4 ^ n * (x 0 + ∑ k ∈ range n, (1 / 4 : ℝ) ^ k * g k) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    rw [hx n (by omega), ih (by omega), sum_range_succ, pow_succ]
    have h1 : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(4 * g n)) * h1

/-- **A finite weighted window.** -/
theorem finite_window (c A C : ℝ) (e : ℕ → ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (he : ∀ k, |e k| ≤ 2 ^ k * A + C) (N : ℕ) :
    |∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (c + e k) - 4 / 3 * c| ≤ 2 * A + 4 / 3 * C + 4 / 3 * |c| * (1 / 4) ^ N := by
  have hsplit : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (c + e k) =
      c * ∑ k ∈ range N, (1 / 4 : ℝ) ^ k + ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * e k := by
    rw [mul_sum, ← sum_add_distrib]; congr 1; funext k; ring
  have g4 : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k = 4 / 3 * (1 - (1 / 4) ^ N) := by
    rw [geom_sum_eq (by norm_num) N]; field_simp; ring
  have g2 : ∑ k ∈ range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
    rw [geom_sum_eq (by norm_num) N]
    have : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
    have e : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2) ^ N) := by field_simp; ring
    rw [e]; linarith
  have g4' : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
    rw [g4]; have : 0 ≤ (1 / 4 : ℝ) ^ N := by positivity
    linarith
  have hb : |∑ k ∈ range N, (1 / 4 : ℝ) ^ k * e k| ≤ 2 * A + 4 / 3 * C := by
    calc |∑ k ∈ range N, (1 / 4 : ℝ) ^ k * e k| ≤ ∑ k ∈ range N, |(1 / 4 : ℝ) ^ k * e k| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range N, ((1 / 2 : ℝ) ^ k * A + (1 / 4 : ℝ) ^ k * C) := by
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc (1 / 4 : ℝ) ^ k * |e k| ≤ (1 / 4) ^ k * (2 ^ k * A + C) :=
                mul_le_mul_of_nonneg_left (he k) (by positivity)
            _ = (1 / 2 : ℝ) ^ k * A + (1 / 4 : ℝ) ^ k * C := by
                rw [mul_add, ← mul_assoc, ← mul_pow]; norm_num
      _ = (∑ k ∈ range N, (1 / 2 : ℝ) ^ k) * A + (∑ k ∈ range N, (1 / 4 : ℝ) ^ k) * C := by
          rw [sum_add_distrib, sum_mul, sum_mul]
      _ ≤ 2 * A + 4 / 3 * C := by gcongr
  rw [hsplit, g4]
  have : c * (4 / 3 * (1 - (1 / 4) ^ N)) + ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * e k - 4 / 3 * c =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * e k + (-(4 / 3 * c * (1 / 4) ^ N)) := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4) ^ N)]
  linarith

theorem quarter_pow_small {N : ℕ} (hN : 100 ≤ N) : (1 / 4 : ℝ) ^ N ≤ 1e-60 := by
  calc (1 / 4 : ℝ) ^ N ≤ (1 / 4) ^ 100 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    _ ≤ 1e-60 := by norm_num

open QEG.PaperVN.PoleCells in
set_option maxHeartbeats 4000000 in
/-- **The printed cell values on the finite range** (v66, Supp. Prop. S1.30 (i), (ii)). -/
theorem cell_digits_N {N : ℕ} (hN : 100 ≤ N) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowN QEG.N.Principle.gammaQEG N μτ μS rτ rS)
    (hτN : μτ N = 4 ^ N * (3 * QEG.N.Principle.nuQEG)) (hSN : μS N = 0) :
    -1.1324035e-43 < μS 0 / QEG.N.Principle.nuQEG ∧ μS 0 / QEG.N.Principle.nuQEG < -1.1324025e-43 ∧
      1.5853635e-43 < 1 - μτ 0 / (3 * QEG.N.Principle.nuQEG) ∧
        1 - μτ 0 / (3 * QEG.N.Principle.nuQEG) < 1.5853645e-43 := by
  set ν := QEG.N.Principle.nuQEG with hνdef
  set lam := QEG.N.Principle.lambdaQEG with hlamdef
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hgnl : γ = ν * lam := rfl
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨l1, l2⟩ := lambdaQEG_fine
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨v1, v2⟩ := fastVar_zero
  have hν0 : 0 < ν := by linarith
  have hγ0 : 0 < γ := by linarith
  set V := QEG.N.Gravity.CanonicalStep.fastVar
  have B := finite_bounds (by linarith) hγ0 g2 F hτN hSN
  have hq := quarter_pow_small hN
  -- variance windows for `k < N`
  have hvS : ∀ k < N, V 0 ≤ V (μS k) ∧ V (μS k) ≤ V 0 + γ := by
    intro k hk
    obtain ⟨-, -, a, b⟩ := B k hk.le
    have hd : -(1 / 4) ≤ μS k := by linarith
    refine ⟨fastVar_anti hd b, ?_⟩
    have hl := abs_le.mp (fastVar_lip hd (by norm_num : -(1 / 4 : ℝ) ≤ 0))
    have : |μS k - 0| ≤ 5 * γ := by rw [sub_zero, abs_le]; constructor <;> linarith
    linarith
  have hdef : ∀ k < N, 0 ≤ V 0 - V (μτ k) ∧ V 0 - V (μτ k) ≤ 2 ^ k * √(0.6 * ν * 0.35616692) := by
    intro k hk
    obtain ⟨t0, t1, -, -⟩ := B k hk.le
    have hd0 : 0 ≤ V 0 - V (μτ k) := by
      have := fastVar_anti (by norm_num : -(1 / 4 : ℝ) ≤ 0) t0; linarith
    refine ⟨hd0, min_sqrt k hd0 (by positivity) (by norm_num) ?_ ?_⟩
    · have hl := abs_le.mp (fastVar_lip (by norm_num : -(1 / 4 : ℝ) ≤ 0) (by linarith : -(1 / 4) ≤ μτ k))
      have : |(0 : ℝ) - μτ k| = μτ k := by rw [zero_sub, abs_neg, abs_of_nonneg t0]
      nlinarith
    · have := fastVar_nonneg (μτ k); linarith
  set s := √(0.6 * ν * 0.35616692) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 7e-27 := by rw [hs, Real.sqrt_le_left (by norm_num)]; nlinarith
  -- the error sequences, extended by zero beyond `N`
  let eS : ℕ → ℝ := fun k => if k < N then (srcS (μτ k) (μS k) + rS k) - 10 * V 0 else 0
  let eT : ℕ → ℝ := fun k => if k < N then (srcT (μτ k) (μS k) + rτ k) - 42 * V 0 else 0
  have heS : ∀ k, |eS k| ≤ 2 ^ k * (3 * s) + (7 * γ + 3.1e-90) := by
    intro k
    by_cases hk : k < N
    · simp only [eS, if_pos hk]
      unfold srcS
      obtain ⟨d0, d1⟩ := hdef k hk
      obtain ⟨w0, w1⟩ := hvS k hk
      have hr := abs_le.mp (F.rem_S k hk)
      rw [abs_le]
      constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · simp only [eS, if_neg hk, abs_zero]; positivity
  have heT : ∀ k, |eT k| ≤ 2 ^ k * (27 * s) + (15 * γ + 3.1e-90) := by
    intro k
    by_cases hk : k < N
    · simp only [eT, if_pos hk]
      unfold srcT
      obtain ⟨d0, d1⟩ := hdef k hk
      obtain ⟨w0, w1⟩ := hvS k hk
      have hr := abs_le.mp (F.rem_τ k hk)
      rw [abs_le]
      constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · simp only [eT, if_neg hk, abs_zero]; positivity
  have wS := finite_window (10 * V 0) (3 * s) (7 * γ + 3.1e-90) eS (by positivity) (by positivity) heS N
  have wT := finite_window (42 * V 0) (27 * s) (15 * γ + 3.1e-90) eT (by positivity) (by positivity) heT N
  have eqS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (10 * V 0 + eS k) =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [eS, if_pos (mem_range.mp hk)]; ring
  have eqT : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (42 * V 0 + eT k) =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcT (μτ k) (μS k) + rτ k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [eT, if_pos (mem_range.mp hk)]; ring
  rw [eqS] at wS
  rw [eqT] at wT
  set TS := ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) with hTS
  set TT := ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcT (μτ k) (μS k) + rτ k) with hTT
  -- the closed forms
  have cS := closed_form_N μS (fun k => γ * (srcS (μτ k) (μS k) + rS k)) F.flow_S N le_rfl
  have cT := closed_form_N μτ (fun k => γ * (srcT (μτ k) (μS k) + rτ k)) F.flow_τ N le_rfl
  have h4 : (0 : ℝ) < 4 ^ N := by positivity
  have sumS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (γ * (srcS (μτ k) (μS k) + rS k)) = γ * TS := by
    rw [hTS, mul_sum]; congr 1; funext k; ring
  have sumT : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (γ * (srcT (μτ k) (μS k) + rτ k)) = γ * TT := by
    rw [hTT, mul_sum]; congr 1; funext k; ring
  rw [sumS, hSN] at cS
  rw [sumT, hτN] at cT
  have hS0 : μS 0 = -(γ * TS) := by
    have : μS 0 + γ * TS = 0 := by
      rcases mul_eq_zero.mp cS.symm with h | h
      · linarith
      · exact h
    linarith
  have hT0 : μτ 0 = 3 * ν - γ * TT := by
    have : 3 * ν = μτ 0 + γ * TT := mul_left_cancel₀ h4.ne' cT
    linarith
  have hbS : μS 0 / ν = -(lam * TS) := by rw [hS0, hgnl]; field_simp
  have haT : 1 - μτ 0 / (3 * ν) = lam / 3 * TT := by rw [hT0, hgnl]; field_simp; ring
  rw [abs_le] at wS wT
  have hcS : |10 * V 0| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  have hcT : |42 * V 0| ≤ 16 := by rw [abs_le]; constructor <;> nlinarith
  have tailS : 4 / 3 * |10 * V 0| * (1 / 4 : ℝ) ^ N ≤ 1e-58 := by nlinarith [abs_nonneg (10 * V 0)]
  have tailT : 4 / 3 * |42 * V 0| * (1 / 4 : ℝ) ^ N ≤ 1e-58 := by nlinarith [abs_nonneg (42 * V 0)]
  have TS1 : 4 / 3 * (10 * 0.35616691) - 1e-25 ≤ TS := by nlinarith
  have TS2 : TS ≤ 4 / 3 * (10 * 0.35616692) + 1e-25 := by nlinarith
  have TT1 : 4 / 3 * (42 * 0.35616691) - 1e-24 ≤ TT := by nlinarith
  have TT2 : TT ≤ 4 / 3 * (42 * 0.35616692) + 1e-24 := by nlinarith
  have hl0 : 0 ≤ lam := by linarith
  rw [hbS, haT]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : lam * TS ≤ 2.38456241e-44 * (4 / 3 * (10 * 0.35616692) + 1e-25) :=
      mul_le_mul l2 TS2 (by linarith) (by norm_num)
    linarith [show (2.38456241e-44 : ℝ) * (4 / 3 * (10 * 0.35616692) + 1e-25) < 1.1324035e-43 by norm_num]
  · have : 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) ≤ lam * TS :=
      mul_le_mul l1 TS1 (by norm_num) hl0
    linarith [show (1.1324025e-43 : ℝ) < 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) by norm_num]
  · have : 2.38456239e-44 / 3 * (4 / 3 * (42 * 0.35616691) - 1e-24) ≤ lam / 3 * TT :=
      mul_le_mul (by linarith) TT1 (by norm_num) (by linarith)
    linarith [show (1.5853635e-43 : ℝ) < 2.38456239e-44 / 3 * (4 / 3 * (42 * 0.35616691) - 1e-24) by norm_num]
  · have : lam / 3 * TT ≤ 2.38456241e-44 / 3 * (4 / 3 * (42 * 0.35616692) + 1e-24) :=
      mul_le_mul (by linarith) TT2 (by linarith) (by norm_num)
    linarith [show (2.38456241e-44 : ℝ) / 3 * (4 / 3 * (42 * 0.35616692) + 1e-24) < 1.5853645e-43 by norm_num]

open QEG.PaperVN.PoleCells in
set_option maxHeartbeats 4000000 in
/-- **(iii) on the finite range.** Along an orbit with `μ_{S,0} = 0` that stays in the flow domain
through `N ≥ 100` (trace coordinate in `[0, 4ᵏ·3ν]`), the dimensionful shear coordinate
`4⁻ᴺμ_{S,N}` lies in `(1.1324025, 1.1324035)·10⁻⁴³ν`. -/
theorem free_shear_N {N : ℕ} (hN : 100 ≤ N) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlowN QEG.N.Principle.gammaQEG N μτ μS rτ rS) (hS0 : μS 0 = 0)
    (hτ0 : ∀ k < N, 0 ≤ μτ k) (hτup : ∀ k < N, μτ k ≤ 4 ^ k * (3 * QEG.N.Principle.nuQEG)) :
    1.1324025e-43 * QEG.N.Principle.nuQEG < (1 / 4 : ℝ) ^ N * μS N ∧
      (1 / 4 : ℝ) ^ N * μS N < 1.1324035e-43 * QEG.N.Principle.nuQEG := by
  set ν := QEG.N.Principle.nuQEG with hνdef
  set lam := QEG.N.Principle.lambdaQEG with hlamdef
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hgnl : γ = ν * lam := rfl
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨l1, l2⟩ := lambdaQEG_fine
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨v1, v2⟩ := fastVar_zero
  have hν0 : 0 < ν := by linarith
  have hγ0 : 0 < γ := by linarith
  set V := QEG.N.Gravity.CanonicalStep.fastVar
  have hq := quarter_pow_small hN
  -- `|μ_{S,k}| ≤ 4ᵏ·(16/3)γ`
  have hgS : ∀ k < N, |γ * (srcS (μτ k) (μS k) + rS k)| ≤ 4 * γ := by
    intro k hk
    have hs := srcS_dom (F.dom_τ k hk.le) (F.dom_S k hk.le).1
    have hr := abs_le.mp (F.rem_S k hk)
    have h4 : |srcS (μτ k) (μS k) + rS k| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]
    rw [abs_mul, abs_of_pos hγ0]; nlinarith
  have cS := closed_form_N μS (fun k => γ * (srcS (μτ k) (μS k) + rS k)) F.flow_S
  have hSup : ∀ k < N, |μS k| ≤ 4 ^ k * (16 / 3 * γ) := by
    intro k hk
    rw [cS k hk.le, hS0, zero_add, abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |∑ j ∈ range k, (1 / 4 : ℝ) ^ j * (γ * (srcS (μτ j) (μS j) + rS j))|
        ≤ ∑ j ∈ range k, (1 / 4 : ℝ) ^ j * (4 * γ) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hgS j (by have := mem_range.mp hj; omega)) (by positivity)
      _ ≤ 16 / 3 * γ := by
          rw [← sum_mul, geom_sum_eq (by norm_num) k]
          have : 0 ≤ (1 / 4 : ℝ) ^ k := by positivity
          have e : ((1 / 4 : ℝ) ^ k - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4) ^ k) := by field_simp; ring
          rw [e]; nlinarith
  have hdτ : ∀ k < N, 0 ≤ V 0 - V (μτ k) ∧ V 0 - V (μτ k) ≤ 2 ^ k * √(0.6 * ν * 0.35616692) := by
    intro k hk
    have hd0 : 0 ≤ V 0 - V (μτ k) := by
      have := fastVar_anti (by norm_num : -(1 / 4 : ℝ) ≤ 0) (hτ0 k hk); linarith
    refine ⟨hd0, min_sqrt k hd0 (by positivity) (by norm_num) ?_ ?_⟩
    · have hl := abs_le.mp (fastVar_lip (by norm_num : -(1 / 4 : ℝ) ≤ 0) (by linarith [hτ0 k hk] : -(1 / 4) ≤ μτ k))
      have := hτup k hk
      have : |(0 : ℝ) - μτ k| = μτ k := by rw [zero_sub, abs_neg, abs_of_nonneg (hτ0 k hk)]
      nlinarith
    · have := fastVar_nonneg (μτ k); linarith
  have hdS : ∀ k < N, |V (μS k) - V 0| ≤ 2 ^ k * √(16 / 15 * γ * 0.396) := by
    intro k hk
    have hd := (F.dom_S k hk.le).1
    have hl := fastVar_lip hd (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    rw [sub_zero] at hl
    refine min_sqrt k (abs_nonneg _) (by positivity) (by norm_num) ?_ ?_
    · have := hSup k hk; nlinarith
    · rw [abs_le]
      have a := QEG.UnifN.fastVar_quarter hd
      have b := QEG.UnifN.fastVar_quarter (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      have c := fastVar_nonneg (μS k)
      constructor <;> linarith
  set s := √(0.6 * ν * 0.35616692) with hs
  set t := √(16 / 15 * γ * 0.396) with ht
  have hs1 : s ≤ 7e-27 := by rw [hs, Real.sqrt_le_left (by norm_num)]; nlinarith
  have ht1 : t ≤ 2e-48 := by rw [ht, Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  let eS : ℕ → ℝ := fun k => if k < N then (srcS (μτ k) (μS k) + rS k) - 10 * V 0 else 0
  have heS : ∀ k, |eS k| ≤ 2 ^ k * (3 * s + 7 * t) + 3.1e-90 := by
    intro k
    by_cases hk : k < N
    · simp only [eS, if_pos hk]
      unfold srcS
      obtain ⟨d0, d1⟩ := hdτ k hk
      have w := abs_le.mp (hdS k hk)
      have hr := abs_le.mp (F.rem_S k hk)
      rw [abs_le]
      constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · simp only [eS, if_neg hk, abs_zero]; positivity
  have wS := finite_window (10 * V 0) (3 * s + 7 * t) 3.1e-90 eS (by positivity) (by positivity) heS N
  have eqS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (10 * V 0 + eS k) =
      ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) := by
    refine sum_congr rfl fun k hk => ?_
    simp only [eS, if_pos (mem_range.mp hk)]; ring
  rw [eqS] at wS
  set TS := ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) with hTS
  have sumS : ∑ k ∈ range N, (1 / 4 : ℝ) ^ k * (γ * (srcS (μτ k) (μS k) + rS k)) = γ * TS := by
    rw [hTS, mul_sum]; congr 1; funext k; ring
  have cN := cS N le_rfl
  rw [hS0, zero_add, sumS] at cN
  have hval : (1 / 4 : ℝ) ^ N * μS N = γ * TS := by
    rw [cN, ← mul_assoc, ← mul_pow]; norm_num
  rw [hval]
  rw [abs_le] at wS
  have hcS : |10 * V 0| ≤ 4 := by rw [abs_le]; constructor <;> nlinarith
  have tailS : 4 / 3 * |10 * V 0| * (1 / 4 : ℝ) ^ N ≤ 1e-58 := by nlinarith [abs_nonneg (10 * V 0)]
  have TS1 : 4 / 3 * (10 * 0.35616691) - 1e-25 ≤ TS := by nlinarith
  have TS2 : TS ≤ 4 / 3 * (10 * 0.35616692) + 1e-25 := by nlinarith
  rw [hgnl, mul_assoc]
  constructor
  · have : 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) ≤ lam * TS :=
      mul_le_mul l1 TS1 (by norm_num) (by linarith)
    nlinarith [show (1.1324025e-43 : ℝ) < 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) by norm_num]
  · have : lam * TS ≤ 2.38456241e-44 * (4 / 3 * (10 * 0.35616692) + 1e-25) :=
      mul_le_mul l2 TS2 (by linarith) (by norm_num)
    nlinarith [show (2.38456241e-44 : ℝ) * (4 / 3 * (10 * 0.35616692) + 1e-25) < 1.1324035e-43 by norm_num]

/-- A finite-range orbit only sees the remainders of the steps `n < N`. -/
theorem CellFlowN.congr {γ : ℝ} {N : ℕ} {μτ μS rτ rS rτ' rS' : ℕ → ℝ} (F : CellFlowN γ N μτ μS rτ rS)
    (hτ : ∀ n < N, rτ n = rτ' n) (hS : ∀ n < N, rS n = rS' n) : CellFlowN γ N μτ μS rτ' rS' where
  dom_τ := F.dom_τ
  dom_S := F.dom_S
  rem_τ n hn := hτ n hn ▸ F.rem_τ n hn
  rem_S n hn := hS n hn ▸ F.rem_S n hn
  flow_τ n hn := hτ n hn ▸ F.flow_τ n hn
  flow_S n hn := hS n hn ▸ F.flow_S n hn

/-- **v66, Supp. Prop. S1.30 (i), (ii) on the scale range `n ≤ N`**: with the higher-order parts of the
steps `n < N` realized at the running quartic coefficient of each step (`q_n ∈ (0, 5.228·10⁻⁹⁶]`), there is a
pole orbit with `μ_{S,N} = 0`, `μ_{τ,N} = 4ᴺ·3ν`; along it `0 ≤ μ_{τ,n} ≤ 4ⁿ·3ν` and `−5γ₄ < μ_{S,n} ≤ 0`; it
is the only orbit with these end conditions; and every orbit staying in the flow domain with the trace end
condition starts within `(1/4)·2⁻ᴺ` of it. Applied with `N = n_*`. -/
theorem pole_finite {N : ℕ} (hN : 0 < N) (q : ℕ → ℝ) (hq : ∀ n < N, 0 < q n ∧ q n ≤ 5.228e-96)
    (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n < N, ∀ b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n < N, ∀ a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n < N, ∀ b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n < N, ∀ a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlowN QEG.N.Principle.gammaQEG N μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μτ N = 4 ^ N * (3 * QEG.N.Principle.nuQEG) ∧ μS N = 0 ∧
      (∀ n ≤ N, 0 ≤ μτ n ∧ μτ n ≤ 4 ^ n * (3 * QEG.N.Principle.nuQEG) ∧
        -(5 * QEG.N.Principle.gammaQEG) < μS n ∧ μS n ≤ 0) ∧
      (∀ μτ' μS' : ℕ → ℝ,
        CellFlowN QEG.N.Principle.gammaQEG N μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μτ' N = 4 ^ N * (3 * QEG.N.Principle.nuQEG) →
        |μτ 0 - μτ' 0| + |μS 0 - μS' 0| ≤ 1 / 4 * (1 / 2) ^ N ∧ (μS' N = 0 → μτ' 0 = μτ 0 ∧ μS' 0 = μS 0)) := by
  obtain ⟨ν1, -⟩ := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  have hν : (5.4e-53 : ℝ) ≤ QEG.N.Principle.nuQEG := by unfold QEG.N.Principle.nuQEG; linarith
  have hγ0 : 0 < QEG.N.Principle.gammaQEG := by linarith
  -- the steps beyond the range repeat the last step; they never enter a finite-range orbit
  let m : ℕ → ℕ := fun n => min n (N - 1)
  have hm : ∀ n, m n < N := fun n => by simp only [m]; omega
  have hmn : ∀ n < N, m n = n := fun n hn => by simp only [m]; omega
  have hr := QEG.PaperVN.PoleCells.remaindersW_running (fun n => q (m n)) (fun n => hq _ (hm n))
    (fun n => rτ (m n)) (fun n => rS (m n)) (fun n => lτa _ (hm n)) (fun n => lτb _ (hm n))
    (fun n => lSa _ (hm n)) (fun n => lSb _ (hm n))
  obtain ⟨μτ, μS, F, hτN, hSN⟩ := finite_exists hν hγ0 g2 hr N
  have back : ∀ {x y : ℕ → ℝ}, CellFlowN QEG.N.Principle.gammaQEG N x y
      (fun n => rτ (m n) (x n) (y n)) (fun n => rS (m n) (x n) (y n)) →
      CellFlowN QEG.N.Principle.gammaQEG N x y (fun n => rτ n (x n) (y n)) (fun n => rS n (x n) (y n)) :=
    fun F => F.congr (fun n hn => by simp only [hmn n hn]) (fun n hn => by simp only [hmn n hn])
  have fwd : ∀ {x y : ℕ → ℝ}, CellFlowN QEG.N.Principle.gammaQEG N x y
      (fun n => rτ n (x n) (y n)) (fun n => rS n (x n) (y n)) →
      CellFlowN QEG.N.Principle.gammaQEG N x y
        (fun n => rτ (m n) (x n) (y n)) (fun n => rS (m n) (x n) (y n)) :=
    fun F => F.congr (fun n hn => by simp only [hmn n hn]) (fun n hn => by simp only [hmn n hn])
  refine ⟨μτ, μS, back F, hτN, hSN, finite_bounds hν hγ0 g2 F hτN hSN,
    fun μτ' μS' F' hτ' => ⟨?_, fun hS' => ?_⟩⟩
  · exact finite_sensitivity hγ0 g2 hr F (fwd F') (by rw [hτN, hτ']) hSN
  · obtain ⟨a, b⟩ := finite_unique hγ0 g2 hr F (fwd F') (by rw [hτN, hτ']) (by rw [hSN, hS'])
    exact ⟨a.symm, b.symm⟩

end QEG.PaperVN.PoleFinite
