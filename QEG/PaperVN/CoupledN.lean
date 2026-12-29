module

public import Mathlib
public import QEG.PaperVN.PoleRunningN

/-!
# Paper V: the coupled pole orbit and quartic flow (towards Supplemental Prop. S1.30)

The mass orbit of Prop. S1.30 uses the quartic factors `f_n = u_n/u_0` of the step quartic, and the
quartic flow of Thm. S1.43 uses the shell factors of the masses `μ_n`. The two are solved together
as one fixed point.

* `src_factor_lip`: the running first-order parts are Lipschitz in the factors, with constants
  `0.396 · (27 + 15)` and `0.396 · (3 + 7)` on the flow domain (`fastVar_quarter`).
* `factor_sensitivity`: two pole orbits with the same end conditions, with factors differing by at
  most `δ` and remainders differing by at most `ε` at each step, differ by at most
  `8γ(16.7δ + ε)` at every step of the range.
* `coupled_fixed_point`: a self-map of a closed nonempty subset of a complete metric space that
  contracts there has a unique fixed point in it (the contraction principle, on the subtype).
-/

@[expose] public section

open Real

namespace QEG.PaperVN.Coupled

open QEG.UnifN QEG.Unification.Chain QEG.PaperVN.PoleFinite QEG.PaperVN.PoleRunning QEG.N.Gravity

/-- **The running first-order parts are Lipschitz in the factors** on the flow domain:
`|srcTr(a,b,c) - srcTr(a',b',c')| ≤ 0.396 (27|a-a'| + 15|b-b'|)` and
`|srcSr(a,b,c) - srcSr(a',b',c')| ≤ 0.396 (3|b-b'| + 7|c-c'|)`. -/
theorem src_factor_lip {a b c a' b' c' x y : ℝ} (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) :
    |srcTr a b c x y - srcTr a' b' c' x y| ≤ 0.396 * (27 * |a - a'| + 15 * |b - b'|) ∧
    |srcSr a b c x y - srcSr a' b' c' x y| ≤ 0.396 * (3 * |b - b'| + 7 * |c - c'|) := by
  have p := fastVar_quarter hx; have q := fastVar_quarter hy
  have p0 := (CanonicalStep.fastVar_pos (show (-1 : ℝ) < x by linarith)).le
  have q0 := (CanonicalStep.fastVar_pos (show (-1 : ℝ) < y by linarith)).le
  unfold srcTr srcSr
  constructor
  · have e : 27 * a * CanonicalStep.fastVar x + 15 * b * CanonicalStep.fastVar y -
        (27 * a' * CanonicalStep.fastVar x + 15 * b' * CanonicalStep.fastVar y) =
        27 * (a - a') * CanonicalStep.fastVar x + 15 * (b - b') * CanonicalStep.fastVar y := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg q0]
    norm_num
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b')]
  · have e : 3 * b * CanonicalStep.fastVar x + 7 * c * CanonicalStep.fastVar y -
        (3 * b' * CanonicalStep.fastVar x + 7 * c' * CanonicalStep.fastVar y) =
        3 * (b - b') * CanonicalStep.fastVar x + 7 * (c - c') * CanonicalStep.fastVar y := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg p0, abs_of_nonneg q0]
    norm_num
    nlinarith [abs_nonneg (b - b'), abs_nonneg (c - c')]

/-- **Sensitivity of the pole orbit to the factors and remainders.** Two orbits of the finite
range (factors `f`, `f'` in the factor window, remainder families `r`, `r'` with the bounds of
`RemaindersW`), with the same end conditions, whose factors differ by at most `δ` and whose
remainders differ by at most `ε` on the flow domain, obey
`|μ_τ,n - μ'_τ,n| + |μ_S,n - μ'_S,n| ≤ 8γ(16.7δ + ε)` for every `n ≤ N`. -/
theorem factor_sensitivity {γ δ ε : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    {N : ℕ} {fa fb fc fa' fb' fc' : ℕ → ℝ} (FW : FactorWin fa fb fc) (_FW' : FactorWin fa' fb' fc')
    (hf : ∀ n, |fa n - fa' n| ≤ δ ∧ |fb n - fb' n| ≤ δ ∧ |fc n - fc' n| ≤ δ)
    {rτ rS rτ' rS' : ℕ → ℝ → ℝ → ℝ} (hr : RemaindersW rτ rS) (_hr' : RemaindersW rτ' rS')
    (hrr : ∀ n a b, InDom a b → |rτ n a b - rτ' n a b| ≤ ε ∧ |rS n a b - rS' n a b| ≤ ε)
    {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowR γ N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowR γ N fa' fb' fc' μτ' μS' (fun n => rτ' n (μτ' n) (μS' n))
      (fun n => rS' n (μτ' n) (μS' n)))
    (hτ : μτ N = μτ' N) (hS : μS N = μS' N) :
    ∀ n ≤ N, |μτ n - μτ' n| + |μS n - μS' n| ≤ 8 * γ * (16.7 * δ + ε) := by
  set K := 8 * γ * (16.7 * δ + ε) with hK
  have hK0 : 0 ≤ K := by positivity
  -- one backward step: D_n ≤ D_{n+1}/2 + 4γ(16.7δ + ε)
  have step : ∀ n < N, |μτ n - μτ' n| + |μS n - μS' n| ≤
      (|μτ (n + 1) - μτ' (n + 1)| + |μS (n + 1) - μS' (n + 1)|) / 2 + γ * 4 * (16.7 * δ + ε) := by
    intro n hn
    have d : InDom (μτ n) (μS n) := ⟨F.dom_τ n hn.le, (F.dom_S n hn.le).1, (F.dom_S n hn.le).2⟩
    have d' : InDom (μτ' n) (μS' n) := ⟨F'.dom_τ n hn.le, (F'.dom_S n hn.le).1, (F'.dom_S n hn.le).2⟩
    have l1 := PoleRunning.FT_lip FW hr n d d'
    have l2 := PoleRunning.FS_lip FW hr n d d'
    obtain ⟨s1, s2⟩ := src_factor_lip (a := fa n) (b := fb n) (c := fc n) (a' := fa' n) (b' := fb' n)
      (c' := fc' n) d'.1 d'.2.1
    obtain ⟨hfa, hfb, hfc⟩ := hf n
    obtain ⟨e1, e2⟩ := hrr n _ _ d'
    have f1 := F.flow_τ n hn; have f2 := F.flow_S n hn
    have g1 := F'.flow_τ n hn; have g2 := F'.flow_S n hn
    unfold PoleRunning.FT at l1; unfold PoleRunning.FS at l2
    set D := |μτ n - μτ' n| + |μS n - μS' n|
    set E := |μτ (n + 1) - μτ' (n + 1)| + |μS (n + 1) - μS' (n + 1)|
    -- difference of the full sources
    have gT : |(srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n)) -
        (srcTr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n) + rτ' n (μτ' n) (μS' n))| ≤
        5.6 * D + 16.7 * δ + ε := by
      have e : (srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n)) -
          (srcTr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n) + rτ' n (μτ' n) (μS' n)) =
          ((srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n)) -
            (srcTr (fa n) (fb n) (fc n) (μτ' n) (μS' n) + rτ n (μτ' n) (μS' n))) +
          (srcTr (fa n) (fb n) (fc n) (μτ' n) (μS' n) - srcTr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n)) +
          (rτ n (μτ' n) (μS' n) - rτ' n (μτ' n) (μS' n)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add l1 ?_)) e1)
      nlinarith
    have gS : |(srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n)) -
        (srcSr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n) + rS' n (μτ' n) (μS' n))| ≤
        5.6 * D + 16.7 * δ + ε := by
      have e : (srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n)) -
          (srcSr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n) + rS' n (μτ' n) (μS' n)) =
          ((srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n)) -
            (srcSr (fa n) (fb n) (fc n) (μτ' n) (μS' n) + rS n (μτ' n) (μS' n))) +
          (srcSr (fa n) (fb n) (fc n) (μτ' n) (μS' n) - srcSr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n)) +
          (rS n (μτ' n) (μS' n) - rS' n (μτ' n) (μS' n)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add l2 ?_)) e2)
      nlinarith
    have b1 : |μτ n - μτ' n| ≤ |μτ (n + 1) - μτ' (n + 1)| / 4 + γ * (5.6 * D + 16.7 * δ + ε) := by
      have : μτ n - μτ' n = (μτ (n + 1) - μτ' (n + 1)) / 4 -
          γ * ((srcTr (fa n) (fb n) (fc n) (μτ n) (μS n) + rτ n (μτ n) (μS n)) -
            (srcTr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n) + rτ' n (μτ' n) (μS' n))) := by
        rw [f1, g1]; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hγ0]
      gcongr
    have b2 : |μS n - μS' n| ≤ |μS (n + 1) - μS' (n + 1)| / 4 + γ * (5.6 * D + 16.7 * δ + ε) := by
      have : μS n - μS' n = (μS (n + 1) - μS' (n + 1)) / 4 -
          γ * ((srcSr (fa n) (fb n) (fc n) (μτ n) (μS n) + rS n (μτ n) (μS n)) -
            (srcSr (fa' n) (fb' n) (fc' n) (μτ' n) (μS' n) + rS' n (μτ' n) (μS' n))) := by
        rw [f2, g2]; ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul, abs_of_pos hγ0]
      gcongr
    have hD : (1 - 11.2 * γ) * D ≤ E / 4 + γ * 2 * (16.7 * δ + ε) := by
      simp only [D, E] at *; nlinarith
    have hD0 : 0 ≤ D := by positivity
    have hE0 : 0 ≤ E := by positivity
    have hc : (1 : ℝ) / 2 ≤ 1 - 11.2 * γ := by linarith
    have hs : 0 ≤ γ * 2 * (16.7 * δ + ε) := by positivity
    nlinarith
  -- backward induction from D_N = 0: D_{N-m} ≤ K
  have hall : ∀ m ≤ N, |μτ (N - m) - μτ' (N - m)| + |μS (N - m) - μS' (N - m)| ≤ K := by
    intro m
    induction m with
    | zero => intro _; simp [hτ, hS, hK0]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hs := step (N - (m + 1)) (by omega)
      rw [show N - (m + 1) + 1 = N - m by omega] at hs
      have : γ * 4 * (16.7 * δ + ε) = K / 2 := by rw [hK]; ring
      linarith
  intro n hn
  have := hall (N - n) (by omega)
  rwa [show N - (N - n) = n by omega] at this

/-- **The contraction principle on a closed set.** A self-map of a closed nonempty subset `S` of a
complete metric space that contracts on `S` with constant `K < 1` has exactly one fixed point
in `S`. -/
theorem coupled_fixed_point {X : Type*} [MetricSpace X] [CompleteSpace X] {S : Set X}
    (hS : IsClosed S) (hne : S.Nonempty) {Φ : X → X} (hmap : Set.MapsTo Φ S S) {K : NNReal}
    (hK : K < 1) (hlip : ∀ x ∈ S, ∀ y ∈ S, dist (Φ x) (Φ y) ≤ K * dist x y) :
    ∃ x ∈ S, Φ x = x ∧ ∀ y ∈ S, Φ y = y → y = x := by
  have : CompleteSpace S := hS.completeSpace_coe
  have : Nonempty S := hne.to_subtype
  let g : S → S := fun x => ⟨Φ x, hmap x.2⟩
  have hg : ContractingWith K g := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    show dist (Φ x) (Φ y) ≤ K * dist (x : X) y
    exact hlip (x : X) x.2 (y : X) y.2
  let p : S := ContractingWith.fixedPoint (α := S) g hg
  have hp : g p = p := ContractingWith.fixedPoint_isFixedPt (f := g) hg
  refine ⟨(p : X), p.2, congrArg Subtype.val hp, ?_⟩
  intro y hy hfix
  have : g ⟨y, hy⟩ = ⟨y, hy⟩ := Subtype.ext hfix
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique hg this)

end QEG.PaperVN.Coupled
