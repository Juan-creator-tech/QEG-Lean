module

public import QEG.Unification.Chain.QGPoleExist

/-!
# The pole orbits with the remainder Lipschitz bound that the contraction uses

The Banach argument of `pole_orbit_exists_unique` uses the Lipschitz bound of the remainders only through the total
Lipschitz constant `5.4 + L ≤ 5.5` of the clamped sources, so any `L ≤ 1/10` gives the same conclusion. `RemaindersW`
states the remainder bounds with `L = 1/10`; `Remainders.toW` shows that `Remainders` (Paper V's `2.5·10⁻⁸⁹`) implies
it, and `pole_orbit_exists_unique_W` has the same conclusion as `pole_orbit_exists_unique`, word for word.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Real

/-- **The remainder bounds used by the pole orbits**: the size `3.1·10⁻⁹⁰` on the flow domain and Lipschitz constant
`1/10` on the whole flow domain. -/
structure RemaindersW (rτ rS : ℕ → ℝ → ℝ → ℝ) : Prop where
  bd_τ : ∀ n a b, InDom a b → |rτ n a b| ≤ 3.1e-90
  bd_S : ∀ n a b, InDom a b → |rS n a b| ≤ 3.1e-90
  lipτ : ∀ n a b a' b', InDom a b → InDom a' b' → |rτ n a b - rτ n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|)
  lipS : ∀ n a b a' b', InDom a b → InDom a' b' → |rS n a b - rS n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|)

/-- **Paper V's bounds imply the weaker ones**. -/
theorem Remainders.toW {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : Remainders rτ rS) : RemaindersW rτ rS := by
  refine ⟨hr.bd_τ, hr.bd_S, fun n a b a' b' h h' => ?_, fun n a b a' b' h h' => ?_⟩
  · have := hr.lipτ n a b a' b' h h'
    have := abs_nonneg (a - a'); have := abs_nonneg (b - b')
    nlinarith
  · have := hr.lipS n a b a' b' h h'
    have := abs_nonneg (a - a'); have := abs_nonneg (b - b')
    nlinarith

/-- **Exactly one pair of cell orbits obeys the two pole conditions** (Paper V, Proposition «Pole conditions» (i),
(ii), «exactly one cell value»): on the flow domain there is a pair `(μ_τ, μ_S)` of orbits of the cell flow with
vanishing shear pole and trace weight `3ν`, and any other such pair coincides with it. -/
theorem pole_orbit_exists_unique_W {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    (rτ rS : ℕ → ℝ → ℝ → ℝ) (hr : RemaindersW rτ rS) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlow γ μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μS 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS (fun n => rS n (μτ n) (μS n)) k = 0 ∧
      μτ 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS (fun n => rτ n (μτ n) (μS n)) k = 3 * ν ∧
      ∀ μτ' μS' : ℕ → ℝ,
        CellFlow γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μS' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = 0 →
        μτ' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k = 3 * ν →
        μτ' = μτ ∧ μS' = μS := by
  -- the clamped sources in the variables `u_n = μ_{τ,n} − 4ⁿ·3ν` and `s_n = μ_{S,n}`
  set T : ℕ → ℝ → ℝ := fun n a => clT (4 ^ n * (3 * ν) + a) with hT
  set F1 : ℕ → ℝ → ℝ → ℝ := fun n a b => srcT (T n a) (clS b) + rτ n (T n a) (clS b) with hF1
  set F2 : ℕ → ℝ → ℝ → ℝ := fun n a b => srcS (T n a) (clS b) + rS n (T n a) (clS b) with hF2
  have hD : ∀ n a b, InDom (T n a) (clS b) := fun n a b => ⟨clT_dom _, (clS_dom b).1, (clS_dom b).2⟩
  have hTl : ∀ n a a', |T n a - T n a'| ≤ |a - a'| := fun n a a' => by
    have := clT_lip (4 ^ n * (3 * ν) + a) (4 ^ n * (3 * ν) + a')
    rwa [show 4 ^ n * (3 * ν) + a - (4 ^ n * (3 * ν) + a') = a - a' by ring] at this
  have hB1 : ∀ n a b, |F1 n a b| ≤ 17 := fun n a b => by
    obtain ⟨d1, d2, d3⟩ := hD n a b
    have s := srcT_dom d1 d2
    have r := abs_le.1 (hr.bd_τ n _ _ (hD n a b))
    exact abs_le.2 ⟨by simp only [hF1]; linarith, by simp only [hF1]; linarith⟩
  have hB2 : ∀ n a b, |F2 n a b| ≤ 17 := fun n a b => by
    obtain ⟨d1, d2, d3⟩ := hD n a b
    have s := srcS_dom d1 d2
    have r := abs_le.1 (hr.bd_S n _ _ (hD n a b))
    exact abs_le.2 ⟨by simp only [hF2]; linarith, by simp only [hF2]; linarith⟩
  have hL1 : ∀ n a b a' b', |F1 n a b - F1 n a' b'| ≤ 5.5 * (|a - a'| + |b - b'|) := fun n a b a' b' => by
    obtain ⟨d1, d2, -⟩ := hD n a b
    obtain ⟨e1, e2, -⟩ := hD n a' b'
    have s := srcT_lip d1 d2 e1 e2
    have r := hr.lipτ n _ _ _ _ (hD n a b) (hD n a' b')
    have ta := hTl n a a'
    have tb := clS_lip b b'
    have e : F1 n a b - F1 n a' b' = (srcT (T n a) (clS b) - srcT (T n a') (clS b')) +
        (rτ n (T n a) (clS b) - rτ n (T n a') (clS b')) := by simp only [hF1]; ring
    rw [e]
    have := abs_add_le (srcT (T n a) (clS b) - srcT (T n a') (clS b')) (rτ n (T n a) (clS b) - rτ n (T n a') (clS b'))
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b'), abs_nonneg (T n a - T n a'), abs_nonneg (clS b - clS b')]
  have hL2 : ∀ n a b a' b', |F2 n a b - F2 n a' b'| ≤ 5.5 * (|a - a'| + |b - b'|) := fun n a b a' b' => by
    obtain ⟨d1, d2, -⟩ := hD n a b
    obtain ⟨e1, e2, -⟩ := hD n a' b'
    have s := srcS_lip d1 d2 e1 e2
    have r := hr.lipS n _ _ _ _ (hD n a b) (hD n a' b')
    have ta := hTl n a a'
    have tb := clS_lip b b'
    have e : F2 n a b - F2 n a' b' = (srcS (T n a) (clS b) - srcS (T n a') (clS b')) +
        (rS n (T n a) (clS b) - rS n (T n a') (clS b')) := by simp only [hF2]; ring
    rw [e]
    have := abs_add_le (srcS (T n a) (clS b) - srcS (T n a') (clS b')) (rS n (T n a) (clS b) - rS n (T n a') (clS b'))
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b'), abs_nonneg (T n a - T n a'), abs_nonneg (clS b - clS b')]
  obtain ⟨u, s, hu, hs, huniq⟩ := pair_fixed F1 F2 hγ0.le hB1 hB2 (by norm_num) hL1 hL2 (by nlinarith)
  have hub : ∀ n, |u n| ≤ 4 / 3 * (γ * 17) := fun n => by rw [hu n]; exact ptail_bound hγ0.le hB1 u s n
  have hsb : ∀ n, |s n| ≤ 4 / 3 * (γ * 17) := fun n => by rw [hs n]; exact ptail_bound hγ0.le hB2 u s n
  have h4 : ∀ n : ℕ, (1 : ℝ) ≤ 4 ^ n := fun n => one_le_pow₀ (by norm_num)
  set μτ : ℕ → ℝ := fun n => 4 ^ n * (3 * ν) + u n with hμτ
  have hTn : ∀ n, T n (u n) = μτ n := fun n => by
    simp only [hT, hμτ]
    refine clT_of ?_
    have := (abs_le.1 (hub n)).1
    nlinarith [h4 n]
  have hSn : ∀ n, clS (s n) = s n := fun n => by
    have := abs_le.1 (hsb n)
    exact clS_of (by nlinarith) (by nlinarith)
  have hF1e : ∀ n, γ * F1 n (u n) (s n) = gT γ μτ s (fun n => rτ n (μτ n) (s n)) n := fun n => by
    simp only [hF1, gT, hTn n, hSn n]
  have hF2e : ∀ n, γ * F2 n (u n) (s n) = gS γ μτ s (fun n => rS n (μτ n) (s n)) n := fun n => by
    simp only [hF2, gS, hTn n, hSn n]
  have hgb1 : ∀ k, |γ * F1 k (u k) (s k)| ≤ γ * 17 := fun k => by
    rw [abs_mul, abs_of_pos hγ0]; exact mul_le_mul_of_nonneg_left (hB1 _ _ _) hγ0.le
  have hgb2 : ∀ k, |γ * F2 k (u k) (s k)| ≤ γ * 17 := fun k => by
    rw [abs_mul, abs_of_pos hγ0]; exact mul_le_mul_of_nonneg_left (hB2 _ _ _) hγ0.le
  -- the flows
  have fu : ∀ n, u (n + 1) = 4 * (u n + γ * F1 n (u n) (s n)) := fun n => by
    have h := wtail_succ (fun k => γ * F1 k (u k) (s k)) (γ * 17) hgb1 n
    have e0 := hu n; have e1 := hu (n + 1)
    unfold ptail at e0 e1
    linarith
  have fs : ∀ n, s (n + 1) = 4 * (s n + γ * F2 n (u n) (s n)) := fun n => by
    have h := wtail_succ (fun k => γ * F2 k (u k) (s k)) (γ * 17) hgb2 n
    have e0 := hs n; have e1 := hs (n + 1)
    unfold ptail at e0 e1
    linarith
  have hdomτ : ∀ n, -(1 / 4) ≤ μτ n := fun n => by rw [← hTn n]; exact clT_dom _
  have hdomS : ∀ n, -(1 / 4) ≤ s n ∧ s n ≤ 1 / 4 := fun n => by rw [← hSn n]; exact clS_dom _
  have hF : CellFlow γ μτ s (fun n => rτ n (μτ n) (s n)) (fun n => rS n (μτ n) (s n)) := by
    refine ⟨hdomτ, fun n => (hdomS n).1, fun n => hr.bd_τ n _ _ ⟨hdomτ n, (hdomS n).1, (hdomS n).2⟩,
      fun n => hr.bd_S n _ _ ⟨hdomτ n, (hdomS n).1, (hdomS n).2⟩, fun n => ?_, fun n => ?_⟩
    · have := fu n
      have e := hF1e n; simp only [gT] at e
      simp only [hμτ, pow_succ] at this ⊢
      rw [← e]; linarith
    · have := fs n
      have e := hF2e n; simp only [gS] at e
      rw [← e]; linarith
  refine ⟨μτ, s, hF, ?_, ?_, ?_⟩
  · have e0 := hs 0; unfold ptail at e0
    simp only [zero_add] at e0
    have : ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ s (fun n => rS n (μτ n) (s n)) k =
        ∑' k, (1 / 4 : ℝ) ^ k * (γ * F2 k (u k) (s k)) := by
      congr 1; funext k; rw [hF2e k]
    linarith
  · have e0 := hu 0; unfold ptail at e0
    simp only [zero_add] at e0
    have : ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ s (fun n => rτ n (μτ n) (s n)) k =
        ∑' k, (1 / 4 : ℝ) ^ k * (γ * F1 k (u k) (s k)) := by
      congr 1; funext k; rw [hF1e k]
    have hμ0 : μτ 0 = 3 * ν + u 0 := by simp [hμτ]
    linarith
  · -- uniqueness
    intro μτ' μS' F' hS' hτ'
    have hτ0 : μτ' 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k := by
      linarith
    have hS0 : μS' 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k := by linarith
    have hpos := trace_nonneg_of_pole hν hγ0 hγ F' hτ0
    have hwin := fun n => (shear_window_of_pole hγ0 hγ F' hpos hS0 n).1
    set u' : ℕ → ℝ := fun n => μτ' n - 4 ^ n * (3 * ν) with hu'
    have hT' : ∀ n, T n (u' n) = μτ' n := fun n => by
      simp only [hT, hu', add_sub_cancel]; exact clT_of (by linarith [hpos n])
    have hS'n : ∀ n, clS (μS' n) = μS' n := fun n => by
      obtain ⟨a, b⟩ := hwin n; exact clS_of (by nlinarith) (by nlinarith)
    have e1 : ∀ k, gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k = γ * F1 k (u' k) (μS' k) := fun k => by
      simp only [hF1, gT, hT' k, hS'n k]
    have e2 : ∀ k, gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = γ * F2 k (u' k) (μS' k) := fun k => by
      simp only [hF2, gS, hT' k, hS'n k]
    have tu : ∀ n, u' n = ptail γ F1 u' μS' n := fun n => by
      obtain ⟨hf, -⟩ := tail_formula μτ' _ (17 * γ) (3 * ν) (gT_bound hγ0 F') F'.flow_τ hτ0 n
      unfold ptail
      have : ∑' j, (1 / 4 : ℝ) ^ j * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (n + j) =
          ∑' j, (1 / 4 : ℝ) ^ j * (γ * F1 (n + j) (u' (n + j)) (μS' (n + j))) := by
        congr 1; funext j; rw [e1]
      simp only [hu']; linarith
    have ts : ∀ n, μS' n = ptail γ F2 u' μS' n := fun n => by
      have hg4 : ∀ k, |gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k| ≤ 17 * γ := fun k => by
        rw [e2, abs_mul, abs_of_pos hγ0, mul_comm]; exact mul_le_mul_of_nonneg_right (hB2 _ _ _) hγ0.le
      obtain ⟨hf, -⟩ := tail_formula μS' _ (17 * γ) 0 hg4 F'.flow_S (by rw [hS0]; ring) n
      unfold ptail
      have : ∑' j, (1 / 4 : ℝ) ^ j * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) (n + j) =
          ∑' j, (1 / 4 : ℝ) ^ j * (γ * F2 (n + j) (u' (n + j)) (μS' (n + j))) := by
        congr 1; funext j; rw [e2]
      rw [hf]; simp only [mul_zero, zero_sub]; linarith
    have hbd : ∃ M, ∀ n, |u' n| ≤ M ∧ |μS' n| ≤ M := ⟨4 / 3 * (γ * 17), fun n => by
      rw [tu n, ts n]; exact ⟨ptail_bound hγ0.le hB1 _ _ n, ptail_bound hγ0.le hB2 _ _ n⟩⟩
    obtain ⟨h1, h2⟩ := huniq u' μS' hbd tu ts
    refine ⟨funext fun n => ?_, h2⟩
    have := congrFun h1 n
    simp only [hu', hμτ] at this ⊢
    linarith


end QEG.Unification.Chain
