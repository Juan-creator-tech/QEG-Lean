module

public import Mathlib
public import QEG.PaperVN.PoleRunningN
public import QEG.PaperVN.QuarticWindowN
public import QEG.UnifN.QGRemainderCells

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
* `inv_cub_lip`, `sqrt_lip`, `shell_lip`: the shell factor is Lipschitz in the masses with constant
  `(7/32)/(2c⁵)`, `c = √(1 - ε)`.
* `sq_term_lip`, `tri_term_lip`, `beta_lip`: the second-order beta of Prop. S1.41 is Lipschitz in
  the quartics (`80γ`) and the shell factors (`7200γ²`) on the factor-two window.
* `quartic_sensitivity`: two quartic flows from the source quartic with masses differing by at most
  `M` (and remainders differing by at most `γ D + γ² M`) differ by at most `4760 γ² M n` at step
  `n ≤ n_*`; relative to the coordinates, `≤ 0.57 M` on the whole range.
* `coord_lip`, `box_lip`, `remainder_lip`: the remainder of the block step, holomorphic in each block
  parameter on discs of radius `γ/4` (quartics) and `1/8` (masses) with modulus `≤ 10¹⁹γ³`, is
  Lipschitz on the window box (Cauchy along each coordinate, `cauchy_lipschitz` of `UnifN`), with
  the constants `γ`, `γ²` that `quartic_sensitivity` uses.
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
    (D : ℝ → ℝ → Prop)
    (hrr : ∀ n a b, D a b → InDom a b → |rτ n a b - rτ' n a b| ≤ ε ∧ |rS n a b - rS' n a b| ≤ ε)
    {μτ μS μτ' μS' : ℕ → ℝ}
    (F : CellFlowR γ N fa fb fc μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)))
    (F' : CellFlowR γ N fa' fb' fc' μτ' μS' (fun n => rτ' n (μτ' n) (μS' n))
      (fun n => rS' n (μτ' n) (μS' n)))
    (hD : ∀ n < N, D (μτ' n) (μS' n))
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
    obtain ⟨e1, e2⟩ := hrr n _ _ (hD n hn) d'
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

/-- One-variable Lipschitz bound of `1/(x y (x+y))` for arguments at least `c > 0`. -/
theorem inv_cub_lip {c x x' y : ℝ} (hc : 0 < c) (hx : c ≤ x) (hx' : c ≤ x') (hy : c ≤ y) :
    |1 / (x * y * (x + y)) - 1 / (x' * y * (x' + y))| ≤ |x - x'| / c ^ 4 := by
  have x0 : 0 < x := by linarith
  have x0' : 0 < x' := by linarith
  have y0 : 0 < y := by linarith
  have e : 1 / (x * y * (x + y)) - 1 / (x' * y * (x' + y)) =
      (x' - x) * (x + x' + y) / (x * x' * y * (x + y) * (x' + y)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < x + x' + y),
    abs_of_pos (by positivity : 0 < x * x' * y * (x + y) * (x' + y)), abs_sub_comm x' x]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : c ^ 4 * (x + x' + y) ≤ x * x' * y * (x + y) * (x' + y) := by
    have a1 : c * c * c ≤ x * x' * y := by
      have := mul_le_mul (mul_le_mul hx hx' hc.le x0.le) hy hc.le (by positivity); simpa using this
    have a2 : (x + x' + y) * c ≤ (x + y) * (x' + y) := by nlinarith
    calc c ^ 4 * (x + x' + y) = (c * c * c) * ((x + x' + y) * c) := by ring
      _ ≤ (x * x' * y) * ((x + y) * (x' + y)) := by
          apply mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by ring
  have := abs_nonneg (x - x')
  nlinarith

/-- The frequency `√(w + μ)` (`w ≥ 1`) is Lipschitz in the mass with constant `1/(2c)` for masses
`≥ -ε`, `c = √(1 - ε)`. -/
theorem sqrt_lip {w μ μ' ε : ℝ} (hw : 1 ≤ w) (hε : ε < 1) (hμ : -ε ≤ μ) (hμ' : -ε ≤ μ') :
    |Real.sqrt (w + μ) - Real.sqrt (w + μ')| ≤ |μ - μ'| / (2 * Real.sqrt (1 - ε)) := by
  have hc : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have a : Real.sqrt (1 - ε) ≤ Real.sqrt (w + μ) := Real.sqrt_le_sqrt (by linarith)
  have b : Real.sqrt (1 - ε) ≤ Real.sqrt (w + μ') := Real.sqrt_le_sqrt (by linarith)
  have hs : Real.sqrt (w + μ) ^ 2 = w + μ := Real.sq_sqrt (by linarith)
  have hs' : Real.sqrt (w + μ') ^ 2 = w + μ' := Real.sq_sqrt (by linarith)
  have e : Real.sqrt (w + μ) - Real.sqrt (w + μ') =
      (μ - μ') / (Real.sqrt (w + μ) + Real.sqrt (w + μ')) := by
    rw [eq_div_iff (by linarith)]
    nlinarith
  rw [e, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (w + μ) + Real.sqrt (w + μ'))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)

open QEG.N.Gravity.Shell in
/-- **The shell factor is Lipschitz in the masses**: for masses `≥ -ε`, `ε < 1`, `c = √(1 - ε)`,
`|shell(μ_a, μ_b) - shell(μ_a', μ_b')| ≤ (7/32)(|μ_a - μ_a'| + |μ_b - μ_b'|)/(2c⁵)` (each term
`1/(ω_a ω_b (ω_a + ω_b))` is `1/c⁴`-Lipschitz in each frequency, `inv_cub_lip`, and each frequency
`√(|σ| + μ)` is `1/(2c)`-Lipschitz in the mass, `sqrt_lip`). -/
theorem shell_lip {ε μa μb μa' μb' : ℝ} (hε : ε < 1) (ha : -ε ≤ μa) (hb : -ε ≤ μb)
    (ha' : -ε ≤ μa') (hb' : -ε ≤ μb') :
    |shell μa μb - shell μa' μb'| ≤
      7 / 32 * ((|μa - μa'| + |μb - μb'|) / (2 * Real.sqrt (1 - ε) ^ 5)) := by
  set c := Real.sqrt (1 - ε) with hcdef
  have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have tl : ∀ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false),
      |term μa μb σ - term μa' μb' σ| ≤ (|μa - μa'| + |μb - μb'|) / (2 * c ^ 5) := by
    intro σ hσ
    have hw : (1 : ℝ) ≤ wt σ := by exact_mod_cast wt_pos (Finset.mem_filter.mp hσ).2
    have fge : ∀ μ, -ε ≤ μ → c ≤ freq μ σ := fun μ hμ => Real.sqrt_le_sqrt (by linarith)
    have A := fge μa ha; have B := fge μb hb; have A' := fge μa' ha'; have B' := fge μb' hb'
    have l1 := inv_cub_lip hc A A' B
    have l2 := inv_cub_lip hc B B' A'
    have s1 := sqrt_lip (w := wt σ) hw hε ha ha'
    have s2 := sqrt_lip (w := wt σ) hw hε hb hb'
    unfold term
    have sym : ∀ p q : ℝ, 1 / (p * q * (p + q)) = 1 / (q * p * (q + p)) := fun p q => by ring_nf
    have e : 1 / (freq μa σ * freq μb σ * (freq μa σ + freq μb σ)) -
        1 / (freq μa' σ * freq μb' σ * (freq μa' σ + freq μb' σ)) =
        (1 / (freq μa σ * freq μb σ * (freq μa σ + freq μb σ)) -
          1 / (freq μa' σ * freq μb σ * (freq μa' σ + freq μb σ))) +
        (1 / (freq μb σ * freq μa' σ * (freq μb σ + freq μa' σ)) -
          1 / (freq μb' σ * freq μa' σ * (freq μb' σ + freq μa' σ))) := by
      rw [sym (freq μa' σ) (freq μb σ), sym (freq μa' σ) (freq μb' σ)]; ring
    rw [e]
    have hc4 : 0 < c ^ 4 := by positivity
    calc _ ≤ |freq μa σ - freq μa' σ| / c ^ 4 + |freq μb σ - freq μb' σ| / c ^ 4 :=
          (abs_add_le _ _).trans (add_le_add l1 l2)
      _ ≤ |μa - μa'| / (2 * c) / c ^ 4 + |μb - μb'| / (2 * c) / c ^ 4 := by
          unfold freq; gcongr
      _ = (|μa - μa'| + |μb - μb'|) / (2 * c ^ 5) := by field_simp
  unfold shell
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / ((32 : ℕ) : ℝ))]
  calc 1 / ((32 : ℕ) : ℝ) * |∑ σ ∈ _, (term μa μb σ - term μa' μb' σ)|
      ≤ 1 / ((32 : ℕ) : ℝ) * ∑ σ ∈ Finset.univ.filter (fun σ : Fin 3 → Bool => σ ≠ fun _ => false),
          (|μa - μa'| + |μb - μb'|) / (2 * c ^ 5) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum tl)
    _ = 7 / 32 * ((|μa - μa'| + |μb - μb'|) / (2 * c ^ 5)) := by
        rw [Finset.sum_const, card_nonzero]; push_cast; ring

/-- `|a x² - a' x'²| ≤ A·2X|x - x'| + X²|a - a'|`. -/
theorem sq_term_lip {a a' x x' A X : ℝ} (ha : |a| ≤ A) (_ha' : |a'| ≤ A) (hx : |x| ≤ X) (hx' : |x'| ≤ X) :
    |a * x ^ 2 - a' * x' ^ 2| ≤ A * (2 * X) * |x - x'| + X ^ 2 * |a - a'| := by
  have e : a * x ^ 2 - a' * x' ^ 2 = a * ((x + x') * (x - x')) + (a - a') * x' ^ 2 := by ring
  rw [e]
  have hX : 0 ≤ X := le_trans (abs_nonneg _) hx
  have hA : 0 ≤ A := le_trans (abs_nonneg _) ha
  have s : |x + x'| ≤ 2 * X := (abs_add_le _ _).trans (by linarith)
  have q : |x' ^ 2| ≤ X ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx' 2
  calc _ ≤ |a * ((x + x') * (x - x'))| + |(a - a') * x' ^ 2| := abs_add_le _ _
    _ = |a| * (|x + x'| * |x - x'|) + |a - a'| * |x' ^ 2| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ A * (2 * X * |x - x'|) + |a - a'| * X ^ 2 := by
        gcongr
    _ = _ := by ring

/-- `|a x y - a' x' y'| ≤ A(Y|x - x'| + X|y - y'|) + XY|a - a'|`. -/
theorem tri_term_lip {a a' x x' y y' A X Y : ℝ} (ha : |a| ≤ A) (_ha' : |a'| ≤ A) (hx : |x| ≤ X)
    (hx' : |x'| ≤ X) (hy : |y| ≤ Y) (hy' : |y'| ≤ Y) :
    |a * x * y - a' * x' * y'| ≤ A * (Y * |x - x'| + X * |y - y'|) + X * Y * |a - a'| := by
  have e : a * x * y - a' * x' * y' = a * ((x - x') * y + x' * (y - y')) + (a - a') * (x' * y') := by
    ring
  rw [e]
  have hX : 0 ≤ X := le_trans (abs_nonneg _) hx
  have hY : 0 ≤ Y := le_trans (abs_nonneg _) hy
  have hA : 0 ≤ A := le_trans (abs_nonneg _) ha
  have s : |(x - x') * y + x' * (y - y')| ≤ Y * |x - x'| + X * |y - y'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg (x - x'), abs_nonneg (y - y'), abs_nonneg y, abs_nonneg x']
  have q : |x' * y'| ≤ X * Y := by rw [abs_mul]; exact mul_le_mul hx' hy' (abs_nonneg _) hX
  calc _ ≤ |a * ((x - x') * y + x' * (y - y'))| + |(a - a') * (x' * y')| := abs_add_le _ _
    _ = |a| * |(x - x') * y + x' * (y - y')| + |a - a'| * |x' * y'| := by rw [abs_mul, abs_mul]
    _ ≤ A * (Y * |x - x'| + X * |y - y'|) + |a - a'| * (X * Y) := by gcongr
    _ = _ := by ring

/-- **The second-order beta is Lipschitz in the quartics and the shell factors.** On the factor-two
window (`|u_ττ| ≤ 18γ`, `|u_τS| ≤ 12γ`, `|u_SS| ≤ 2γ`) with shell factors at most `0.11`, the three
components `β_ττ = -18 J_ττ u_ττ² - (5/2) J_SS u_τS²`,
`β_τS = -2u_τS(3J_ττ u_ττ + 2J_τS u_τS + 7J_SS u_SS)`, `β_SS = -(1/2)J_ττ u_τS² - 26 J_SS u_SS²`
(`beta_trace`, `beta_mixed`, `beta_shear`) obey
`Σ|Δβ| ≤ 80γ Σ|Δu| + 7200γ² Σ|ΔJ|`. -/
theorem beta_lip {γ t m s t' m' s' jt jm js jt' jm' js' : ℝ} (hγ : 0 ≤ γ)
    (ht : |t| ≤ 18 * γ) (hm : |m| ≤ 12 * γ) (hs : |s| ≤ 2 * γ)
    (ht' : |t'| ≤ 18 * γ) (hm' : |m'| ≤ 12 * γ) (hs' : |s'| ≤ 2 * γ)
    (hjt : |jt| ≤ 0.11) (hjm : |jm| ≤ 0.11) (hjs : |js| ≤ 0.11)
    (hjt' : |jt'| ≤ 0.11) (hjm' : |jm'| ≤ 0.11) (hjs' : |js'| ≤ 0.11) :
    |(-18 * jt * t ^ 2 - 5 / 2 * js * m ^ 2) - (-18 * jt' * t' ^ 2 - 5 / 2 * js' * m' ^ 2)| +
      |(-2 * m * (3 * jt * t + 2 * jm * m + 7 * js * s)) -
        (-2 * m' * (3 * jt' * t' + 2 * jm' * m' + 7 * js' * s'))| +
      |(-(1 / 2) * jt * m ^ 2 - 26 * js * s ^ 2) - (-(1 / 2) * jt' * m' ^ 2 - 26 * js' * s' ^ 2)| ≤
    80 * γ * (|t - t'| + |m - m'| + |s - s'|) +
      7200 * γ ^ 2 * (|jt - jt'| + |jm - jm'| + |js - js'|) := by
  have a1 := sq_term_lip hjt hjt' ht ht'
  have a2 := sq_term_lip hjs hjs' hm hm'
  have b1 := tri_term_lip hjt hjt' ht ht' hm hm'
  have b2 := sq_term_lip hjm hjm' hm hm'
  have b3 := tri_term_lip hjs hjs' hm hm' hs hs'
  have c1 := sq_term_lip hjt hjt' hm hm'
  have c2 := sq_term_lip hjs hjs' hs hs'
  have e1 : (-18 * jt * t ^ 2 - 5 / 2 * js * m ^ 2) - (-18 * jt' * t' ^ 2 - 5 / 2 * js' * m' ^ 2) =
      -18 * (jt * t ^ 2 - jt' * t' ^ 2) - 5 / 2 * (js * m ^ 2 - js' * m' ^ 2) := by ring
  have e2 : (-2 * m * (3 * jt * t + 2 * jm * m + 7 * js * s)) -
      (-2 * m' * (3 * jt' * t' + 2 * jm' * m' + 7 * js' * s')) =
      -6 * (jt * t * m - jt' * t' * m') - 4 * (jm * m ^ 2 - jm' * m' ^ 2) -
        14 * (js * m * s - js' * m' * s') := by ring
  have e3 : (-(1 / 2) * jt * m ^ 2 - 26 * js * s ^ 2) - (-(1 / 2) * jt' * m' ^ 2 - 26 * js' * s' ^ 2) =
      -(1 / 2) * (jt * m ^ 2 - jt' * m' ^ 2) - 26 * (js * s ^ 2 - js' * s' ^ 2) := by ring
  have f1 : |-18 * (jt * t ^ 2 - jt' * t' ^ 2) - 5 / 2 * (js * m ^ 2 - js' * m' ^ 2)| ≤
      18 * |jt * t ^ 2 - jt' * t' ^ 2| + 5 / 2 * |js * m ^ 2 - js' * m' ^ 2| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; norm_num
  have f2 : |-6 * (jt * t * m - jt' * t' * m') - 4 * (jm * m ^ 2 - jm' * m' ^ 2) -
        14 * (js * m * s - js' * m' * s')| ≤
      6 * |jt * t * m - jt' * t' * m'| + 4 * |jm * m ^ 2 - jm' * m' ^ 2| +
        14 * |js * m * s - js' * m' * s'| := by
    refine (abs_sub _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans ?_) ?_
    · rw [abs_mul, abs_mul]; norm_num
    · rw [abs_mul]; norm_num
  have f3 : |-(1 / 2) * (jt * m ^ 2 - jt' * m' ^ 2) - 26 * (js * s ^ 2 - js' * s' ^ 2)| ≤
      1 / 2 * |jt * m ^ 2 - jt' * m' ^ 2| + 26 * |js * s ^ 2 - js' * s' ^ 2| := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; norm_num
  rw [e1, e2, e3]
  have p1 := abs_nonneg (t - t'); have p2 := abs_nonneg (m - m'); have p3 := abs_nonneg (s - s')
  have q1 := abs_nonneg (jt - jt'); have q2 := abs_nonneg (jm - jm'); have q3 := abs_nonneg (js - js')
  nlinarith [mul_nonneg hγ p1, mul_nonneg hγ p2, mul_nonneg hγ p3, mul_nonneg (sq_nonneg γ) q1,
    mul_nonneg (sq_nonneg γ) q2, mul_nonneg (sq_nonneg γ) q3]


open QEG.N.Gravity.Shell QEG.N.Gravity.QuarticBeta QEG.PaperVN.QuarticWindow in
set_option maxHeartbeats 2000000 in
/-- **Sensitivity of the quartic flow to the masses.** Two quartic flows from the same source
quartic `(9γ, 6γ, γ)`, inside the factor-two window through `N ≤ n_*`, driven by masses `≥ -5γ`
through the shell factors of Prop. S1.41, with remainders whose difference is at most
`γ D_n + γ² M_n` (`D_n = Σ|Δu_n|`, `M_n = |Δμ_τ,n| + |Δμ_S,n|`), and with `M_n ≤ M`, stay within
`D_n ≤ 4760 γ² M n` (`beta_lip`, `shell_lip`, `shell_le_neg`; `(1 + 81γ)^n ≤ 2` on `n ≤ n_*`). -/
theorem quartic_sensitivity {γ M : ℝ} (hγ : 5.227e-96 ≤ γ) (hγ1 : γ ≤ 5.228e-96) (hM0 : 0 ≤ M)
    {N : ℕ} (hN : N ≤ nstar γ) (u u' ρ ρ' : Fin 3 → ℕ → ℝ) (μτ μS μτ' μS' : ℕ → ℝ)
    (h0 : u 0 0 = 9 * γ ∧ u 1 0 = 6 * γ ∧ u 2 0 = γ) (h0' : ∀ i, u' i 0 = u i 0)
    (hw : ∀ n ≤ N, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 2 * u i 0)
    (hw' : ∀ n ≤ N, ∀ i, u' i 0 / 2 ≤ u' i n ∧ u' i n ≤ 2 * u' i 0)
    (hm : ∀ n < N, -(5 * γ) ≤ μτ n ∧ -(5 * γ) ≤ μS n)
    (hm' : ∀ n < N, -(5 * γ) ≤ μτ' n ∧ -(5 * γ) ≤ μS' n)
    (hstep : ∀ n < N,
      u 0 (n + 1) = u 0 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 0 0 / 6 +
        ρ 0 n ∧
      u 1 (n + 1) = u 1 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 0 0 1 1 +
        ρ 1 n ∧
      u 2 (n + 1) = u 2 n + dLam (Lam (u 0 n) (u 1 n) (u 2 n)) (shellJ (μτ n) (μS n)) 1 1 1 1 / 6 +
        ρ 2 n)
    (hstep' : ∀ n < N,
      u' 0 (n + 1) = u' 0 n + dLam (Lam (u' 0 n) (u' 1 n) (u' 2 n)) (shellJ (μτ' n) (μS' n)) 0 0 0 0 / 6 +
        ρ' 0 n ∧
      u' 1 (n + 1) = u' 1 n + dLam (Lam (u' 0 n) (u' 1 n) (u' 2 n)) (shellJ (μτ' n) (μS' n)) 0 0 1 1 +
        ρ' 1 n ∧
      u' 2 (n + 1) = u' 2 n + dLam (Lam (u' 0 n) (u' 1 n) (u' 2 n)) (shellJ (μτ' n) (μS' n)) 1 1 1 1 / 6 +
        ρ' 2 n)
    (hρ : ∀ n < N, |ρ 0 n - ρ' 0 n| + |ρ 1 n - ρ' 1 n| + |ρ 2 n - ρ' 2 n| ≤
      γ * (|u 0 n - u' 0 n| + |u 1 n - u' 1 n| + |u 2 n - u' 2 n|) +
        γ ^ 2 * (|μτ n - μτ' n| + |μS n - μS' n|))
    (hMb : ∀ n < N, |μτ n - μτ' n| + |μS n - μS' n| ≤ M) :
    ∀ n ≤ N, |u 0 n - u' 0 n| + |u 1 n - u' 1 n| + |u 2 n - u' 2 n| ≤ 4760 * γ ^ 2 * M * n := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨e0, e1, e2⟩ := h0
  set D : ℕ → ℝ := fun n => |u 0 n - u' 0 n| + |u 1 n - u' 1 n| + |u 2 n - u' 2 n| with hD
  set K := 2380 * γ ^ 2 * M with hK
  have hK0 : 0 ≤ K := by positivity
  set q := 1 + 81 * γ with hq
  have hq1 : 1 ≤ q := by linarith
  -- shell factor bounds and Lipschitz constants with ε = 5γ
  have hε : 5 * γ < 1 := by linarith
  have hc : (0.9999 : ℝ) ≤ Real.sqrt (1 - 5 * γ) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have shb : ∀ a b, -(5 * γ) ≤ a → -(5 * γ) ≤ b → |shell a b| ≤ 0.11 := fun a b ha hb => by
    rw [abs_of_nonneg (shell_nonneg a b)]
    refine (shell_le_neg hε ha hb).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : (0.9997 : ℝ) ≤ Real.sqrt (1 - 5 * γ) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hc 3]
    nlinarith
  have shl : ∀ a b a' b', -(5 * γ) ≤ a → -(5 * γ) ≤ b → -(5 * γ) ≤ a' → -(5 * γ) ≤ b' →
      |shell a b - shell a' b'| ≤ 0.11 * (|a - a'| + |b - b'|) := fun a b a' b' ha hb ha' hb' => by
    refine (shell_lip hε ha hb ha' hb').trans ?_
    have h5 : (0.9995 : ℝ) ≤ Real.sqrt (1 - 5 * γ) ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num) hc 5]
    have hs0 : 0 ≤ |a - a'| + |b - b'| := by positivity
    calc 7 / 32 * ((|a - a'| + |b - b'|) / (2 * Real.sqrt (1 - 5 * γ) ^ 5))
        ≤ 7 / 32 * ((|a - a'| + |b - b'|) / (2 * 0.9995)) := by gcongr
      _ = 7 / (32 * (2 * 0.9995)) * (|a - a'| + |b - b'|) := by ring
      _ ≤ 0.11 * (|a - a'| + |b - b'|) := by
          apply mul_le_mul_of_nonneg_right (by norm_num) hs0
  -- one step
  have step : ∀ n < N, D (n + 1) ≤ q * D n + K := by
    intro n hn
    obtain ⟨s0, s1, s2⟩ := hstep n hn
    obtain ⟨t0, t1, t2⟩ := hstep' n hn
    obtain ⟨m1, m2⟩ := hm n hn
    obtain ⟨n1, n2⟩ := hm' n hn
    have w := hw n hn.le; have w' := hw' n hn.le
    have b : ∀ i, |u i n| ≤ 2 * u i 0 ∧ |u' i n| ≤ 2 * u i 0 := fun i => by
      have := w i; have := w' i; have := h0' i
      have p : 0 < u i 0 := by fin_cases i <;> simp_all
      constructor <;> rw [abs_le] <;> constructor <;> nlinarith
    rw [show shellJ (μτ n) (μS n) = Jp (shell (μτ n) (μτ n)) (shell (μτ n) (μS n)) (shell (μS n) (μS n))
      from rfl] at s0 s1 s2
    rw [show shellJ (μτ' n) (μS' n) = Jp (shell (μτ' n) (μτ' n)) (shell (μτ' n) (μS' n))
      (shell (μS' n) (μS' n)) from rfl] at t0 t1 t2
    rw [beta_trace] at s0 t0; rw [beta_mixed] at s1 t1; rw [beta_shear] at s2 t2
    have B := beta_lip (t := u 0 n) (m := u 1 n) (s := u 2 n) (t' := u' 0 n) (m' := u' 1 n)
      (s' := u' 2 n) hγ0.le (by have := (b 0).1; rw [e0] at this; linarith)
      (by have := (b 1).1; rw [e1] at this; linarith) (by have := (b 2).1; rw [e2] at this; linarith)
      (by have := (b 0).2; rw [e0] at this; linarith) (by have := (b 1).2; rw [e1] at this; linarith)
      (by have := (b 2).2; rw [e2] at this; linarith)
      (shb _ _ m1 m1) (shb _ _ m1 m2) (shb _ _ m2 m2) (shb _ _ n1 n1) (shb _ _ n1 n2) (shb _ _ n2 n2)
    have j1 := shl _ _ _ _ m1 m1 n1 n1
    have j2 := shl _ _ _ _ m1 m2 n1 n2
    have j3 := shl _ _ _ _ m2 m2 n2 n2
    have r := hρ n hn
    have Mn := hMb n hn
    simp only [hD]
    rw [s0, s1, s2, t0, t1, t2]
    have tri : ∀ x y z x' y' z' : ℝ, |x + y + z - (x' + y' + z')| ≤ |x - x'| + |y - y'| + |z - z'| :=
      fun x y z x' y' z' => by
        have e : x + y + z - (x' + y' + z') = (x - x') + (y - y') + (z - z') := by ring
        rw [e]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have T0 := tri (u 0 n) (-18 * shell (μτ n) (μτ n) * u 0 n ^ 2 - 5 / 2 * shell (μS n) (μS n) * u 1 n ^ 2)
      (ρ 0 n) (u' 0 n) (-18 * shell (μτ' n) (μτ' n) * u' 0 n ^ 2 - 5 / 2 * shell (μS' n) (μS' n) * u' 1 n ^ 2)
      (ρ' 0 n)
    have T1 := tri (u 1 n) (-2 * u 1 n * (3 * shell (μτ n) (μτ n) * u 0 n + 2 * shell (μτ n) (μS n) * u 1 n +
      7 * shell (μS n) (μS n) * u 2 n)) (ρ 1 n) (u' 1 n) (-2 * u' 1 n * (3 * shell (μτ' n) (μτ' n) * u' 0 n +
      2 * shell (μτ' n) (μS' n) * u' 1 n + 7 * shell (μS' n) (μS' n) * u' 2 n)) (ρ' 1 n)
    have T2 := tri (u 2 n) (-(1 / 2) * shell (μτ n) (μτ n) * u 1 n ^ 2 - 26 * shell (μS n) (μS n) * u 2 n ^ 2)
      (ρ 2 n) (u' 2 n) (-(1 / 2) * shell (μτ' n) (μτ' n) * u' 1 n ^ 2 - 26 * shell (μS' n) (μS' n) * u' 2 n ^ 2)
      (ρ' 2 n)
    have hJ : |shell (μτ n) (μτ n) - shell (μτ' n) (μτ' n)| + |shell (μτ n) (μS n) - shell (μτ' n) (μS' n)| +
        |shell (μS n) (μS n) - shell (μS' n) (μS' n)| ≤ 0.33 * (|μτ n - μτ' n| + |μS n - μS' n|) := by
      nlinarith [abs_nonneg (μτ n - μτ' n), abs_nonneg (μS n - μS' n)]
    have Dn0 : 0 ≤ D n := by simp only [hD]; positivity
    have : 7200 * γ ^ 2 * (0.33 * (|μτ n - μτ' n| + |μS n - μS' n|)) ≤ 2376 * γ ^ 2 * M := by
      nlinarith [sq_nonneg γ]
    simp only [hD] at Dn0
    nlinarith [sq_nonneg γ, mul_nonneg (sq_nonneg γ) (abs_nonneg (μτ n - μτ' n)),
      mul_nonneg (sq_nonneg γ) (abs_nonneg (μS n - μS' n))]
  -- induction: D_n ≤ K n q^n
  have ind : ∀ n ≤ N, D n ≤ K * n * q ^ n := by
    intro n
    induction n with
    | zero => intro _; simp [hD, h0']
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := step n (by omega)
      have hqn : 1 ≤ q ^ n := one_le_pow₀ hq1
      have hqn0 : 0 ≤ q ^ n := by positivity
      calc D (n + 1) ≤ q * D n + K := h2
        _ ≤ q * (K * n * q ^ n) + K := by gcongr
        _ ≤ K * ((n : ℝ) + 1) * q ^ (n + 1) := by
            rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ q ^ n * q by nlinarith) hK0]
        _ = K * ((n + 1 : ℕ) : ℝ) * q ^ (n + 1) := by push_cast; ring
  -- (1 + 81γ)^n ≤ 2 on n ≤ n_*
  intro n hn
  have hns := nstar_le γ hγ0
  have hnr : (n : ℝ) * γ ≤ 1 / 8611 := by
    have : (n : ℝ) ≤ nstar γ := by exact_mod_cast hn.trans hN
    nlinarith
  have hpow : q ^ n ≤ 2 := by
    have e1 : q ≤ Real.exp (81 * γ) := by rw [hq]; linarith [Real.add_one_le_exp (81 * γ)]
    have e2 : q ^ n ≤ Real.exp (81 * γ) ^ n := pow_le_pow_left₀ (by linarith) e1 n
    rw [← Real.exp_natCast_mul] at e2
    have e3 : (n : ℝ) * (81 * γ) ≤ 0.011 := by
      have : (n : ℝ) * (81 * γ) = 81 * ((n : ℝ) * γ) := by ring
      rw [this]; linarith
    have e4 : Real.exp ((n : ℝ) * (81 * γ)) ≤ Real.exp 0.011 := Real.exp_le_exp.mpr e3
    have e5 : Real.exp (0.011 : ℝ) ≤ 2 := by
      have hl := Real.log_two_gt_d9
      have : Real.exp (0.011 : ℝ) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      rwa [Real.exp_log (by norm_num)] at this
    linarith
  have := ind n hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc D n ≤ K * n * q ^ n := this
    _ ≤ K * n * 2 := by gcongr
    _ ≤ 4760 * γ ^ 2 * M * n := by rw [hK]; nlinarith [mul_nonneg (mul_nonneg (sq_nonneg γ) hM0) hn0]

open Metric

/-- The complexification of a real point. -/
def cpxN {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun j => (x j : ℂ)

/-- Intermediate point: the first `k` coordinates from `y`, the rest from `x`. -/
def mid {n : ℕ} (x y : Fin n → ℝ) (k : ℕ) : Fin n → ℝ := fun j => if j.val < k then y j else x j

/-- The intermediate points stay in the box. -/
theorem mid_box {n : ℕ} {lo hi x y : Fin n → ℝ} (hx : ∀ j, lo j ≤ x j ∧ x j ≤ hi j)
    (hy : ∀ j, lo j ≤ y j ∧ y j ≤ hi j) (k : ℕ) : ∀ j, lo j ≤ mid x y k j ∧ mid x y k j ≤ hi j := by
  intro j; unfold mid; split_ifs <;> simp_all

/-- **Lipschitz bound along one coordinate from holomorphy (Cauchy).** -/
theorem coord_lip {n : ℕ} {lo hi : Fin n → ℝ} {F : (Fin n → ℂ) → ℂ} {R : Fin n → ℝ} {B : ℝ}
    (hR : ∀ j, 0 < R j)
    (hH : ∀ x : Fin n → ℝ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) → ∀ j,
      DiffContOnCl ℂ (fun w => F (Function.update (cpxN x) j w)) (ball (x j : ℂ) (R j)) ∧
      ∀ w ∈ sphere (x j : ℂ) (R j), ‖F (Function.update (cpxN x) j w)‖ ≤ B)
    (x : Fin n → ℝ) (hx : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) (j : Fin n) (t : ℝ)
    (ht : lo j ≤ t ∧ t ≤ hi j) :
    ‖F (cpxN (Function.update x j t)) - F (cpxN x)‖ ≤ B / R j * |t - x j| := by
  have upd : ∀ s : ℝ, cpxN (Function.update x j s) = Function.update (cpxN x) j (s : ℂ) := by
    intro s; funext i; by_cases h : i = j
    · subst h; simp [cpxN]
    · simp [cpxN, Function.update_of_ne h]
  have hxj : cpxN x = Function.update (cpxN x) j (x j : ℂ) := by simp [cpxN]
  rw [upd t, show F (cpxN x) = F (Function.update (cpxN x) j (x j : ℂ)) by rw [← hxj]]
  have key := QEG.UnifN.cauchy_lipschitz (f := fun w => F (Function.update (cpxN x) j w)) (B := B) (hR j)
    (x := (x j : ℂ)) (y := (t : ℂ)) ?_ ?_
  · simpa [← Complex.ofReal_sub, Complex.norm_real] using key
  all_goals
    intro z hz
    obtain ⟨r, hr0, hr1, rfl⟩ : ∃ r : ℝ, min (x j) t ≤ r ∧ r ≤ max (x j) t ∧ (r : ℂ) = z := by
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hz
      refine ⟨x j + s * (t - x j), ?_, ?_, ?_⟩
      · rcases le_total (x j) t with h | h
        · simp [min_eq_left h]; nlinarith
        · simp [min_eq_right h]; nlinarith
      · rcases le_total (x j) t with h | h
        · simp [max_eq_right h]; nlinarith
        · simp [max_eq_left h]; nlinarith
      · simp [AffineMap.lineMap_apply]; ring
    have hb : ∀ i, lo i ≤ Function.update x j r i ∧ Function.update x j r i ≤ hi i := by
      intro i; by_cases h : i = j
      · subst h; simp only [Function.update_self]
        exact ⟨le_trans (le_min (hx i).1 ht.1) hr0, le_trans hr1 (max_le (hx i).2 ht.2)⟩
      · simp [Function.update_of_ne h, hx i]
    have := hH (Function.update x j r) hb j
    have e : ∀ w, Function.update (cpxN (Function.update x j r)) j w = Function.update (cpxN x) j w := by
      intro w; funext i; by_cases h : i = j
      · subst h; simp
      · simp [cpxN, Function.update_of_ne h]
    simp only [e, Function.update_self] at this
    first | exact this.1 | exact this.2

/-- One more coordinate taken from `y`. -/
theorem mid_succ {n : ℕ} (x y : Fin n → ℝ) (k : ℕ) (hk : k < n) :
    mid x y (k + 1) = Function.update (mid x y k) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
  funext j; unfold mid; by_cases h : j = ⟨k, hk⟩
  · subst h; simp
  · have hj : j.val ≠ k := fun e => h (Fin.ext e)
    simp only [Function.update_of_ne h]
    by_cases h2 : j.val < k
    · simp [h2, show j.val < k + 1 by omega]
    · simp [h2, show ¬ j.val < k + 1 by omega]

/-- **Lipschitz bound on a box from coordinatewise holomorphy.** -/
theorem box_lip {n : ℕ} {lo hi : Fin n → ℝ} {F : (Fin n → ℂ) → ℂ} {R : Fin n → ℝ} {B : ℝ}
    (hR : ∀ j, 0 < R j)
    (hH : ∀ x : Fin n → ℝ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) → ∀ j,
      DiffContOnCl ℂ (fun w => F (Function.update (cpxN x) j w)) (ball (x j : ℂ) (R j)) ∧
      ∀ w ∈ sphere (x j : ℂ) (R j), ‖F (Function.update (cpxN x) j w)‖ ≤ B)
    (x y : Fin n → ℝ) (hx : ∀ j, lo j ≤ x j ∧ x j ≤ hi j) (hy : ∀ j, lo j ≤ y j ∧ y j ≤ hi j) :
    ‖F (cpxN y) - F (cpxN x)‖ ≤ ∑ j, B / R j * |y j - x j| := by
  have hmk : ∀ k ≤ n, ‖F (cpxN (mid x y k)) - F (cpxN x)‖ ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), B / R j * |y j - x j| := by
    intro k
    induction k with
    | zero =>
      intro _
      have : mid x y 0 = x := by funext j; simp [mid]
      simp [this]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hb := mid_box hx hy k
      have c := coord_lip hR hH (mid x y k) hb ⟨k, by omega⟩ (y ⟨k, by omega⟩) (hy _)
      rw [← mid_succ x y k (by omega)] at c
      have hmk : mid x y k ⟨k, by omega⟩ = x ⟨k, by omega⟩ := by simp [mid]
      rw [hmk] at c
      have split : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases e : j.val = k
          · left; exact Fin.ext e
          · right; omega
        · rintro (h | h)
          · rw [h]; simp
          · omega
      rw [split, Finset.sum_insert (by simp)]
      calc _ = ‖(F (cpxN (mid x y (k + 1))) - F (cpxN (mid x y k))) + (F (cpxN (mid x y k)) - F (cpxN x))‖ := by
            ring_nf
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add c h1)
  have := hmk n le_rfl
  have hn : mid x y n = y := by funext j; simp [mid, j.isLt]
  rw [hn] at this
  refine this.trans (le_of_eq ?_)
  congr 1; ext j; simp

/-- The five block parameters of a step: the three quartic coordinates and the two masses. -/
def par (u : Fin 3 → ℝ) (μτ μS : ℝ) : Fin 5 → ℝ := ![u 0, u 1, u 2, μτ, μS]

/-- **The remainder of the block step is Lipschitz in the quartics and the masses** (Cauchy on
each coordinate, `box_lip`). If at each step the three remainder components are the real parts of
functions `F` of the five block parameters, holomorphic in each parameter on discs of radius `γ/4`
(quartics) and `1/8` (masses) around every point of the window box, with modulus at most
`B ≤ 10¹⁹ γ³` there, then two flows evaluated with the same `F` obey the hypothesis `hρ` of
`quartic_sensitivity`: `Σ|Δρ| ≤ γ D + γ² M`. -/
theorem remainder_lip {γ B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (_hB0 : 0 ≤ B)
    (hB : B ≤ 1e19 * γ ^ 3) (lo hi : Fin 5 → ℝ) (F : Fin 3 → (Fin 5 → ℂ) → ℂ)
    (hH : ∀ i, ∀ x : Fin 5 → ℝ, (∀ j, lo j ≤ x j ∧ x j ≤ hi j) → ∀ j,
      DiffContOnCl ℂ (fun w => F i (Function.update (cpxN x) j w))
        (ball (x j : ℂ) (![1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ, 1e20 * γ] j)) ∧
      ∀ w ∈ sphere (x j : ℂ) (![1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ, 1e20 * γ] j),
        ‖F i (Function.update (cpxN x) j w)‖ ≤ B)
    (u u' : Fin 3 → ℝ) (μτ μS μτ' μS' : ℝ) (hx : ∀ j, lo j ≤ par u μτ μS j ∧ par u μτ μS j ≤ hi j)
    (hy : ∀ j, lo j ≤ par u' μτ' μS' j ∧ par u' μτ' μS' j ≤ hi j) :
    |(F 0 (cpxN (par u μτ μS))).re - (F 0 (cpxN (par u' μτ' μS'))).re| +
      |(F 1 (cpxN (par u μτ μS))).re - (F 1 (cpxN (par u' μτ' μS'))).re| +
      |(F 2 (cpxN (par u μτ μS))).re - (F 2 (cpxN (par u' μτ' μS'))).re| ≤
    γ * (|u 0 - u' 0| + |u 1 - u' 1| + |u 2 - u' 2|) + γ ^ 2 * (|μτ - μτ'| + |μS - μS'|) := by
  have hR : ∀ j, 0 < (![1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ ^ 2, 1e20 * γ, 1e20 * γ] : Fin 5 → ℝ) j := by
    intro j; fin_cases j <;> simp <;> positivity
  have one : ∀ i, |(F i (cpxN (par u μτ μS))).re - (F i (cpxN (par u' μτ' μS'))).re| ≤
      γ / 3 * (|u 0 - u' 0| + |u 1 - u' 1| + |u 2 - u' 2|) + γ ^ 2 / 3 * (|μτ - μτ'| + |μS - μS'|) := by
    intro i
    have L := box_lip hR (hH i) _ _ hy hx
    rw [← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans (L.trans ?_)
    simp only [Fin.sum_univ_five, par]
    simp
    have hg : B / (1e20 * γ ^ 2) ≤ γ / 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hγ0 2, pow_pos hγ0 3]
    have hm : B / (1e20 * γ) ≤ γ ^ 2 / 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos hγ0 2, pow_pos hγ0 3]
    have a0 := abs_nonneg (u 0 - u' 0); have a1 := abs_nonneg (u 1 - u' 1)
    have a2 := abs_nonneg (u 2 - u' 2); have a3 := abs_nonneg (μτ - μτ'); have a4 := abs_nonneg (μS - μS')
    nlinarith [mul_le_mul_of_nonneg_right hg a0, mul_le_mul_of_nonneg_right hg a1,
      mul_le_mul_of_nonneg_right hg a2, mul_le_mul_of_nonneg_right hm a3,
      mul_le_mul_of_nonneg_right hm a4]
  have := one 0; have := one 1; have := one 2
  linarith

end QEG.PaperVN.Coupled
