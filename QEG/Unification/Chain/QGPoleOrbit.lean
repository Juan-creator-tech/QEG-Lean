module

public import QEG.Unification.Chain.QGPoleCells

/-!
# The pole orbit of the cell flow (Paper V, Proposition «Pole conditions fix the cell quadratic coefficients», proof)

**Starting points**: the first-order sources `srcT`, `srcS` and the pole readings (`QGPoleCells`); the orbit formulas
(`Gravity.Pole`); the postulate (`one_factor`).

The cell flow of Paper V (Theorem «One-step trace–shear coupling map») acts on masses where the fast block is bounded
with its frequencies `√(|σ| + μ)`; the proposition and its proof work on masses `μ ≥ −1/4` («or leaves the interval
downward, where the fast shear frequencies cease to bound the block»). On that domain the proof bounds the sources:
first-order parts by `10 𝔳(−1/4) < 3.96`, remainders by `3.1·10⁻⁹⁰`.

* `fastVar_quarter`, `fastVar_low`: `𝔳(μ) ≤ 0.396` for `μ ≥ −1/4`; `𝔳(μ) ≥ 0.32` for `−1/4 ≤ μ ≤ 1/4`.
* `fastVar_lip`: `|𝔳(x) − 𝔳(y)| ≤ 0.2 |x − y|` for `x, y ≥ −1/4`.
* `CellFlow`: the two flows `μ_{A,n+1} = 4[μ_{A,n} + γ₄ f_{A,n}]`, `f_A = f^{(1)}_A + r_A`, on the domain.
* `pole_orbit`: from the two pole readings, along the flow `μ_{τ,n} ≥ 0`, `−5γ₄ < μ_{S,n} < 0`,
  `0 < γ₄ f_{S,n} ≤ 3.57 γ₄` and `|γ₄ f_{τ,n}| ≤ 17 γ₄`.
* `cell_values`: (i) and (ii) of the proposition with no hypothesis on the sources.
* `shear_unique`: exactly one shear orbit with vanishing pole (the step maps have slope at least `2`).
-/

@[expose] public section

namespace QEG.Unification.Chain

open Filter Topology QEG.Gravity QEG.PaperI

/-- **The variance on the flow domain**: `𝔳(μ) ≤ 𝔳(−1/4) < 0.396` for `μ ≥ −1/4`. -/
theorem fastVar_quarter {μ : ℝ} (hμ : -(1 / 4) ≤ μ) : CanonicalStep.fastVar μ ≤ 0.396 := by
  unfold CanonicalStep.fastVar
  push_cast
  have h1 : 0.866 ≤ Real.sqrt (1 + μ) := sqrt_lower (by norm_num) (by nlinarith)
  have h2 : 1.3228 ≤ Real.sqrt (2 + μ) := sqrt_lower (by norm_num) (by nlinarith)
  have h3 : 1.6583 ≤ Real.sqrt (3 + μ) := sqrt_lower (by norm_num) (by nlinarith)
  have e1 : 3 / Real.sqrt (1 + μ) ≤ 3 / 0.866 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have e2 : 3 / Real.sqrt (2 + μ) ≤ 3 / 1.3228 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have e3 : 1 / Real.sqrt (3 + μ) ≤ 1 / 1.6583 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  have : 3 / (0.866 : ℝ) + 3 / 1.3228 + 1 / 1.6583 ≤ 16 * 0.396 := by norm_num
  nlinarith

/-- **Lower bound of the variance** on `[−1/4, 1/4]`: `𝔳(μ) ≥ 𝔳(1/4) > 0.32`. -/
theorem fastVar_low {μ : ℝ} (hμ0 : -(1 / 4) ≤ μ) (hμ : μ ≤ 1 / 4) : 0.32 ≤ CanonicalStep.fastVar μ := by
  unfold CanonicalStep.fastVar
  push_cast
  have p1 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 (by linarith)
  have p2 : 0 < Real.sqrt (2 + μ) := Real.sqrt_pos.2 (by linarith)
  have p3 : 0 < Real.sqrt (3 + μ) := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.sqrt (1 + μ) ≤ 1.1181 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h2 : Real.sqrt (2 + μ) ≤ 1.5 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h3 : Real.sqrt (3 + μ) ≤ 1.8028 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have e1 : 3 / 1.1181 ≤ 3 / Real.sqrt (1 + μ) := div_le_div_of_nonneg_left (by norm_num) p1 h1
  have e2 : 3 / 1.5 ≤ 3 / Real.sqrt (2 + μ) := div_le_div_of_nonneg_left (by norm_num) p2 h2
  have e3 : 1 / 1.8028 ≤ 1 / Real.sqrt (3 + μ) := div_le_div_of_nonneg_left (by norm_num) p3 h3
  have : 16 * 0.32 ≤ 3 / (1.1181 : ℝ) + 3 / 1.5 + 1 / 1.8028 := by norm_num
  nlinarith

/-- `|1/√a − 1/√b| ≤ |a − b| / (2cs)` for `a, b ≥ c` and `0 < s ≤ √c`. -/
theorem inv_sqrt_lip {a b c s : ℝ} (hs : 0 < s) (hsc : s ≤ Real.sqrt c) (ha : c ≤ a) (hb : c ≤ b) :
    |1 / Real.sqrt a - 1 / Real.sqrt b| ≤ |a - b| / (2 * c * s) := by
  have hc : 0 < c := Real.sqrt_pos.1 (lt_of_lt_of_le hs hsc)
  have hA : s ≤ Real.sqrt a := hsc.trans (Real.sqrt_le_sqrt ha)
  have hB : s ≤ Real.sqrt b := hsc.trans (Real.sqrt_le_sqrt hb)
  have hA0 : 0 < Real.sqrt a := lt_of_lt_of_le hs hA
  have hB0 : 0 < Real.sqrt b := lt_of_lt_of_le hs hB
  have hAA : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by linarith)
  have hBB : Real.sqrt b ^ 2 = b := Real.sq_sqrt (by linarith)
  have hAc : Real.sqrt c ≤ Real.sqrt a := Real.sqrt_le_sqrt ha
  have hBc : Real.sqrt c ≤ Real.sqrt b := Real.sqrt_le_sqrt hb
  have hcc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hAB : c ≤ Real.sqrt a * Real.sqrt b := by
    have := mul_le_mul hAc hBc (Real.sqrt_nonneg _) hA0.le
    nlinarith
  have hden : 0 < Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b) :=
    mul_pos (mul_pos hA0 hB0) (add_pos hA0 hB0)
  have key : 1 / Real.sqrt a - 1 / Real.sqrt b =
      (b - a) / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    rw [eq_div_iff hden.ne']
    have h1 : 1 / Real.sqrt a * Real.sqrt a = 1 := one_div_mul_cancel hA0.ne'
    have h2 : 1 / Real.sqrt b * Real.sqrt b = 1 := one_div_mul_cancel hB0.ne'
    linear_combination (Real.sqrt b * (Real.sqrt a + Real.sqrt b)) * h1 -
      (Real.sqrt a * (Real.sqrt a + Real.sqrt b)) * h2 + hBB - hAA
  rw [key, abs_div, abs_of_pos hden, abs_sub_comm b a]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  have := mul_le_mul hAB (show 2 * s ≤ Real.sqrt a + Real.sqrt b by linarith) (by positivity) (by positivity)
  linarith

/-- **The variance is Lipschitz** on the flow domain, with constant `0.2`. -/
theorem fastVar_lip {x y : ℝ} (hx : -(1 / 4) ≤ x) (hy : -(1 / 4) ≤ y) :
    |CanonicalStep.fastVar x - CanonicalStep.fastVar y| ≤ 0.2 * |x - y| := by
  have s1 : (0.866 : ℝ) ≤ Real.sqrt 0.75 := sqrt_lower (by norm_num) (by norm_num)
  have s2 : (1.3228 : ℝ) ≤ Real.sqrt 1.75 := sqrt_lower (by norm_num) (by norm_num)
  have s3 : (1.6583 : ℝ) ≤ Real.sqrt 2.75 := sqrt_lower (by norm_num) (by norm_num)
  have l1 := inv_sqrt_lip (a := 1 + x) (b := 1 + y) (by norm_num) s1 (by linarith) (by linarith)
  have l2 := inv_sqrt_lip (a := 2 + x) (b := 2 + y) (by norm_num) s2 (by linarith) (by linarith)
  have l3 := inv_sqrt_lip (a := 3 + x) (b := 3 + y) (by norm_num) s3 (by linarith) (by linarith)
  have d1 : (1 + x) - (1 + y) = x - y := by ring
  have d2 : (2 + x) - (2 + y) = x - y := by ring
  have d3 : (3 + x) - (3 + y) = x - y := by ring
  rw [d1] at l1; rw [d2] at l2; rw [d3] at l3
  have e : CanonicalStep.fastVar x - CanonicalStep.fastVar y =
      (1 / 16) * (3 * (1 / Real.sqrt (1 + x) - 1 / Real.sqrt (1 + y)) +
        3 * (1 / Real.sqrt (2 + x) - 1 / Real.sqrt (2 + y)) +
        (1 / Real.sqrt (3 + x) - 1 / Real.sqrt (3 + y))) := by
    unfold CanonicalStep.fastVar; push_cast; ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
  have t := abs_add_three (3 * (1 / Real.sqrt (1 + x) - 1 / Real.sqrt (1 + y)))
    (3 * (1 / Real.sqrt (2 + x) - 1 / Real.sqrt (2 + y))) (1 / Real.sqrt (3 + x) - 1 / Real.sqrt (3 + y))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t
  have hd := abs_nonneg (x - y)
  have k1 : |x - y| / (2 * 0.75 * 0.866) ≤ 0.7699 * |x - y| := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have k2 : |x - y| / (2 * 1.75 * 1.3228) ≤ 0.2161 * |x - y| := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  have k3 : |x - y| / (2 * 2.75 * 1.6583) ≤ 0.1097 * |x - y| := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  nlinarith

/-- the first-order sources on the flow domain -/
theorem srcS_dom {μτ μS : ℝ} (hτ : -(1 / 4) ≤ μτ) (hS : -(1 / 4) ≤ μS) :
    0 < srcS μτ μS ∧ srcS μτ μS ≤ 3.96 := by
  have a := fastVar_quarter hτ
  have b := fastVar_quarter hS
  have c := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ by linarith)
  have d := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μS by linarith)
  unfold srcS; constructor <;> nlinarith

theorem srcT_dom {μτ μS : ℝ} (hτ : -(1 / 4) ≤ μτ) (hS : -(1 / 4) ≤ μS) :
    0 ≤ srcT μτ μS ∧ srcT μτ μS ≤ 16.632 := by
  have a := fastVar_quarter hτ
  have b := fastVar_quarter hS
  have c := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ by linarith)
  have d := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μS by linarith)
  unfold srcT; constructor <;> nlinarith

theorem srcS_low {μτ μS : ℝ} (hτ : -(1 / 4) ≤ μτ) (hS0 : -(1 / 4) ≤ μS) (hS : μS ≤ 1 / 4) :
    2.24 ≤ srcS μτ μS := by
  have c := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ by linarith)
  have d := fastVar_low hS0 hS
  unfold srcS; nlinarith

/-- **The cell flow** (Paper V, Proposition «Pole conditions», statement): the trace and shear masses obey
`μ_{A,n+1} = 4[μ_{A,n} + γ₄ f_{A,n}]` with `f_A = f^{(1)}_A + r_A`, the first-order parts of the coupling map at
`κ_V = 1` and remainders `|r_{A,n}| < 3.1·10⁻⁹⁰` (bounded in the proof, for masses `≥ −1/4`, «for larger masses the
variances only decrease»), on the domain `μ ≥ −1/4` of the flow. The domain is part of the statement: the coupling map
and the bounds of its remainders hold on masses `μ ≥ −1/4`, and an initial value whose orbit leaves the interval downward
leaves the flow, «where the fast shear frequencies `√(|σ| + μ)` cease to bound the block» (Paper V, proof of the
proposition); such a sequence is not an orbit of the flow of the statement. -/
structure CellFlow (γ : ℝ) (μτ μS rτ rS : ℕ → ℝ) : Prop where
  dom_τ : ∀ n, -(1 / 4) ≤ μτ n
  dom_S : ∀ n, -(1 / 4) ≤ μS n
  rem_τ : ∀ n, |rτ n| ≤ 3.1e-90
  rem_S : ∀ n, |rS n| ≤ 3.1e-90
  flow_τ : ∀ n, μτ (n + 1) = 4 * (μτ n + γ * (srcT (μτ n) (μS n) + rτ n))
  flow_S : ∀ n, μS (n + 1) = 4 * (μS n + γ * (srcS (μτ n) (μS n) + rS n))

/-- the sources `γ₄ f_{A,n}` along the flow -/
noncomputable def gT (γ : ℝ) (μτ μS rτ : ℕ → ℝ) (n : ℕ) : ℝ := γ * (srcT (μτ n) (μS n) + rτ n)
noncomputable def gS (γ : ℝ) (μτ μS rS : ℕ → ℝ) (n : ℕ) : ℝ := γ * (srcS (μτ n) (μS n) + rS n)

/-- **The tail formula** of an orbit whose limit weight is `w`: `x_n = 4ⁿ w − Σ_j 4⁻ʲ g_{n+j}`. -/
theorem tail_formula (x g : ℕ → ℝ) (G w : ℝ) (hg : ∀ k, |g k| ≤ G)
    (hx : ∀ n, x (n + 1) = 4 * (x n + g n)) (h0 : x 0 = w - ∑' k, (1 / 4 : ℝ) ^ k * g k) (n : ℕ) :
    x n = 4 ^ n * w - ∑' j, (1 / 4 : ℝ) ^ j * g (n + j) ∧ |∑' j, (1 / 4 : ℝ) ^ j * g (n + j)| ≤ 4 / 3 * G := by
  have hsum := Pole.weighted_summable g G hg
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hsn : Summable (fun j => (1 / 4 : ℝ) ^ j * g (n + j)) :=
    Pole.weighted_summable (fun j => g (n + j)) G (fun j => hg _)
  have htail : ∑' j, (1 / 4 : ℝ) ^ (j + n) * g (j + n) =
      (1 / 4 : ℝ) ^ n * ∑' j, (1 / 4 : ℝ) ^ j * g (n + j) := by
    rw [← tsum_mul_left]; congr 1; funext j; rw [pow_add, add_comm j n]; ring
  refine ⟨?_, ?_⟩
  · rw [Pole.orbit_closed_form x g hx n, h0, ← hsplit, htail]
    have : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(∑' j, (1 / 4 : ℝ) ^ j * g (n + j))) * this
  · have hgeo : Summable (fun j : ℕ => G * (1 / 4 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left G
    calc |∑' j, (1 / 4 : ℝ) ^ j * g (n + j)| ≤ ∑' j, |(1 / 4 : ℝ) ^ j * g (n + j)| := by
          have := norm_tsum_le_tsum_norm (f := fun j => (1 / 4 : ℝ) ^ j * g (n + j))
            (by simpa [Real.norm_eq_abs] using hsn.abs)
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' j, G * (1 / 4 : ℝ) ^ j := by
          refine Summable.tsum_le_tsum (fun j => ?_) hsn.abs hgeo
          rw [abs_mul, abs_of_nonneg (by positivity)]
          nlinarith [hg (n + j), pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) j]
      _ = 4 / 3 * G := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- **The shear orbit with vanishing pole stays in the window.** On the domain the sources are bounded by `4γ₄`; the
vanishing pole gives the tail formula, so `|μ_{S,n}| ≤ (16/3)γ₄ ≤ 1/4`; there the source is positive, the orbit is
negative and above `−10⁻⁸⁰`, and the source is at most `3.57γ₄`. -/
theorem shear_window_of_pole {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlow γ μτ μS rτ rS) (hτ0 : ∀ n, 0 ≤ μτ n)
    (h0 : μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k) (n : ℕ) :
    (-(5 * γ) < μS n ∧ μS n < 0) ∧ (0 < gS γ μτ μS rS n ∧ gS γ μτ μS rS n ≤ 3.57 * γ) := by
  set g := gS γ μτ μS rS with hgdef
  have hflow : ∀ n, μS (n + 1) = 4 * (μS n + g n) := F.flow_S
  have hgb : ∀ k, |g k| ≤ 4 * γ := fun k => by
    have a := srcS_dom (F.dom_τ k) (F.dom_S k)
    have r := abs_le.1 (F.rem_S k)
    rw [hgdef, gS, abs_mul, abs_of_pos hγ0]
    have : |srcS (μτ k) (μS k) + rS k| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have hsmall : ∀ m, |μS m| ≤ 16 / 3 * γ := fun m => by
    obtain ⟨hf, hb⟩ := tail_formula μS g (4 * γ) 0 hgb hflow (by rw [h0]; ring) m
    rw [hf]; simp only [mul_zero, zero_sub, abs_neg]; linarith
  have hpos : ∀ k, 0 < g k := fun k => by
    have hk := abs_le.1 (hsmall k)
    have a := srcS_low (F.dom_τ k) (F.dom_S k) (by nlinarith)
    have r := abs_le.1 (F.rem_S k)
    rw [hgdef, gS]; exact mul_pos hγ0 (by linarith)
  have hwin := Pole.shear_window μS g (4 * γ) hpos (fun k => (abs_le.1 (hgb k)).2) hflow h0
  have hup : ∀ k, g k ≤ 3.57 * γ := fun k => by
    have hk := abs_le.1 (hsmall k)
    have a := srcS_window (hτ0 k) (by nlinarith) (hwin k).2.le
    have r := abs_le.1 (F.rem_S k)
    rw [hgdef, gS]; nlinarith
  exact ⟨Pole.shear_window_carrier μS g γ hγ0 hpos hup hflow h0 n, hpos n, hup n⟩

/-- **The pole orbit**, from the postulate: along the cell flow read by the two poles, `μ_{τ,n} ≥ 0`,
`−5γ₄ < μ_{S,n} < 0`, `0 < γ₄ f_{S,n} ≤ 3.57γ₄` and `|γ₄ f_{τ,n}| ≤ 17γ₄`. -/
theorem pole_orbit {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ)
    (hγ : γ ≤ 5.228e-96) {μτ μS rτ rS : ℕ → ℝ} (F : CellFlow γ μτ μS rτ rS)
    (R : PoleReading 𝒲 ν μS μτ (gS γ μτ μS rS) (gT γ μτ μS rτ)) :
    (∀ n, 0 ≤ μτ n) ∧ (∀ n, -(5 * γ) < μS n ∧ μS n < 0) ∧
      (∀ n, 0 < gS γ μτ μS rS n ∧ gS γ μτ μS rS n ≤ 3.57 * γ) ∧ (∀ n, |gT γ μτ μS rτ n| ≤ 17 * γ) := by
  have hT : ∀ k, |gT γ μτ μS rτ k| ≤ 17 * γ := fun k => by
    have a := srcT_dom (F.dom_τ k) (F.dom_S k)
    have r := abs_le.1 (F.rem_τ k)
    rw [gT, abs_mul, abs_of_pos hγ0]
    have : |srcT (μτ k) (μS k) + rτ k| ≤ 17 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith
  have ht := one_factor (R.trace.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at ht
  have hτ0 : μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS rτ k := by linarith
  have hτ : ∀ n, 0 ≤ μτ n := fun n => by
    obtain ⟨hf, hb⟩ := tail_formula μτ (gT γ μτ μS rτ) (17 * γ) (3 * ν) hT F.flow_τ hτ0 n
    have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    have hb' := (abs_le.1 hb).2
    rw [hf]; nlinarith
  have hs := one_factor (R.shear.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at hs
  have hS0 : μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k := by linarith
  exact ⟨hτ, fun n => (shear_window_of_pole hγ0 hγ F hτ hS0 n).1,
    fun n => (shear_window_of_pole hγ0 hγ F hτ hS0 n).2, hT⟩

/-- **The cell values** (Paper V, Proposition «Pole conditions», (i) and (ii)), from the postulate, with no
hypothesis on the sources: `νb₀ = μ_{S,0} = −Σ 4⁻ᵏ γ₄ f_{S,k}` with the orbit in `(−5γ₄, 0)`, and
`3νa₀ = μ_{τ,0} = 3ν − Σ 4⁻ᵏ γ₄ f_{τ,k}` with `|a₀ − 1| ≤ 10⁻⁴⁰`. -/
theorem cell_values {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ)
    (hγ : γ ≤ 5.228e-96) {μτ μS rτ rS : ℕ → ℝ} (F : CellFlow γ μτ μS rτ rS)
    (R : PoleReading 𝒲 ν μS μτ (gS γ μτ μS rS) (gT γ μτ μS rτ)) :
    (μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k ∧ ∀ n, -(5 * γ) < μS n ∧ μS n < 0) ∧
      (μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS rτ k ∧ |μτ 0 / (3 * ν) - 1| ≤ 1 / 10 ^ 40) := by
  obtain ⟨-, -, hS, hT⟩ := pole_orbit h𝒲 hν hγ0 hγ F R
  exact ⟨shear_cell h𝒲 hγ0 R F.flow_S (fun k => (hS k).1) (fun k => (hS k).2),
    trace_cell h𝒲 hν (by positivity) (by nlinarith) R hT⟩

/-- **Exactly one shear orbit with vanishing pole** (Paper V, Proposition «Pole conditions» (i), «exactly one cell
value `b = b₀`»). For a trace orbit `t` and step sources `f_n(μ) = f^{(1)}_S(t_n, μ) + r_n(μ)` with the remainders
bounded by `3.1·10⁻⁹⁰` and with mass derivatives at most `2.5·10⁻⁸⁹` on `[−1/4, 1/4]` (Paper V, proof: Cauchy's
estimate), two shear orbits on the domain with vanishing pole coincide: both lie in `(−5γ₄, 0)`, where each step map
has slope at least `2`. -/
theorem shear_unique {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {t rτ : ℕ → ℝ} (r : ℕ → ℝ → ℝ)
    (hr : ∀ n x, |r n x| ≤ 3.1e-90)
    (hrL : ∀ n x y, -(1 / 4) ≤ x → x ≤ 1 / 4 → -(1 / 4) ≤ y → y ≤ 1 / 4 → |r n x - r n y| ≤ 2.5e-89 * |x - y|)
    {x y : ℕ → ℝ} (Fx : CellFlow γ t x rτ (fun n => r n (x n))) (Fy : CellFlow γ t y rτ (fun n => r n (y n)))
    (ht : ∀ n, 0 ≤ t n)
    (hx0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ t x (fun n => r n (x n)) k)
    (hy0 : y 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ t y (fun n => r n (y n)) k) : x = y := by
  have wx := fun n => (shear_window_of_pole hγ0 hγ Fx ht hx0 n).1
  have wy := fun n => (shear_window_of_pole hγ0 hγ Fy ht hy0 n).1
  have hI : ∀ n, -(1 / 4) ≤ x n ∧ x n ≤ 1 / 4 ∧ -(1 / 4) ≤ y n ∧ y n ≤ 1 / 4 := fun n => by
    obtain ⟨x1, x2⟩ := wx n
    obtain ⟨y1, y2⟩ := wy n
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  -- the slope of the step maps
  have hstep : ∀ n, 2 * |x n - y n| ≤ |x (n + 1) - y (n + 1)| := fun n => by
    obtain ⟨a1, a2, a3, a4⟩ := hI n
    have hL := fastVar_lip a1 a3
    have hR := hrL n (x n) (y n) a1 a2 a3 a4
    have e : x (n + 1) - y (n + 1) = 4 * ((x n - y n) + γ * (7 * (CanonicalStep.fastVar (x n) -
        CanonicalStep.fastVar (y n)) + (r n (x n) - r n (y n)))) := by
      rw [Fx.flow_S n, Fy.flow_S n]; unfold srcS; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hd := abs_nonneg (x n - y n)
    have h1 : |γ * (7 * (CanonicalStep.fastVar (x n) - CanonicalStep.fastVar (y n)) + (r n (x n) - r n (y n)))|
        ≤ γ * (1.4 + 2.5e-89) * |x n - y n| := by
      rw [abs_mul, abs_of_pos hγ0]
      have := abs_add_le (7 * (CanonicalStep.fastVar (x n) - CanonicalStep.fastVar (y n))) (r n (x n) - r n (y n))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at this
      nlinarith
    have h2 := abs_sub_abs_le_abs_sub (x n - y n) (-(γ * (7 * (CanonicalStep.fastVar (x n) -
      CanonicalStep.fastVar (y n)) + (r n (x n) - r n (y n)))))
    rw [sub_neg_eq_add, abs_neg] at h2
    nlinarith
  have hgrow : ∀ n, 2 ^ n * |x 0 - y 0| ≤ |x n - y n| := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; nlinarith [hstep n]
  have hbd : ∀ n, |x n - y n| ≤ 1 / 2 := fun n => by
    obtain ⟨a1, a2, a3, a4⟩ := hI n
    rw [abs_le]; constructor <;> linarith
  have h00 : x 0 = y 0 := by
    by_contra hne
    have hpos : 0 < |x 0 - y 0| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |x 0 - y 0|) (by norm_num : (1 : ℝ) < 2)
    have := hgrow n
    have : 1 < 2 ^ n * |x 0 - y 0| := by rwa [div_lt_iff₀ hpos] at hn
    linarith [hbd n]
  funext n
  induction n with
  | zero => exact h00
  | succ n ih => rw [Fx.flow_S n, Fy.flow_S n, ih]

/-- **Exactly one shear orbit with vanishing pole** (Paper V, Proposition «Pole conditions» (i), «exactly one cell
value `b = b₀`»). For a trace orbit `t` and step sources `f_n(μ) = f^{(1)}_S(t_n, μ) + r_n(μ)` with the remainders
bounded by `3.1·10⁻⁹⁰` and with mass derivatives at most `1/10` on `[−1/4, 1/4]` (Paper V v64, proof: the real-mass
argument, `remaindersW_of_sources`), two shear orbits on the domain with vanishing pole coincide: both lie in `(−5γ₄, 0)`, where each step map
has slope at least `2`. -/
theorem shear_unique_W {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96) {t rτ : ℕ → ℝ} (r : ℕ → ℝ → ℝ)
    (hr : ∀ n x, |r n x| ≤ 3.1e-90)
    (hrL : ∀ n x y, -(1 / 4) ≤ x → x ≤ 1 / 4 → -(1 / 4) ≤ y → y ≤ 1 / 4 → |r n x - r n y| ≤ 0.1 * |x - y|)
    {x y : ℕ → ℝ} (Fx : CellFlow γ t x rτ (fun n => r n (x n))) (Fy : CellFlow γ t y rτ (fun n => r n (y n)))
    (ht : ∀ n, 0 ≤ t n)
    (hx0 : x 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ t x (fun n => r n (x n)) k)
    (hy0 : y 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ t y (fun n => r n (y n)) k) : x = y := by
  have wx := fun n => (shear_window_of_pole hγ0 hγ Fx ht hx0 n).1
  have wy := fun n => (shear_window_of_pole hγ0 hγ Fy ht hy0 n).1
  have hI : ∀ n, -(1 / 4) ≤ x n ∧ x n ≤ 1 / 4 ∧ -(1 / 4) ≤ y n ∧ y n ≤ 1 / 4 := fun n => by
    obtain ⟨x1, x2⟩ := wx n
    obtain ⟨y1, y2⟩ := wy n
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  -- the slope of the step maps
  have hstep : ∀ n, 2 * |x n - y n| ≤ |x (n + 1) - y (n + 1)| := fun n => by
    obtain ⟨a1, a2, a3, a4⟩ := hI n
    have hL := fastVar_lip a1 a3
    have hR := hrL n (x n) (y n) a1 a2 a3 a4
    have e : x (n + 1) - y (n + 1) = 4 * ((x n - y n) + γ * (7 * (CanonicalStep.fastVar (x n) -
        CanonicalStep.fastVar (y n)) + (r n (x n) - r n (y n)))) := by
      rw [Fx.flow_S n, Fy.flow_S n]; unfold srcS; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hd := abs_nonneg (x n - y n)
    have h1 : |γ * (7 * (CanonicalStep.fastVar (x n) - CanonicalStep.fastVar (y n)) + (r n (x n) - r n (y n)))|
        ≤ γ * (1.4 + 0.1) * |x n - y n| := by
      rw [abs_mul, abs_of_pos hγ0]
      have := abs_add_le (7 * (CanonicalStep.fastVar (x n) - CanonicalStep.fastVar (y n))) (r n (x n) - r n (y n))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7)] at this
      nlinarith
    have h2 := abs_sub_abs_le_abs_sub (x n - y n) (-(γ * (7 * (CanonicalStep.fastVar (x n) -
      CanonicalStep.fastVar (y n)) + (r n (x n) - r n (y n)))))
    rw [sub_neg_eq_add, abs_neg] at h2
    nlinarith
  have hgrow : ∀ n, 2 ^ n * |x 0 - y 0| ≤ |x n - y n| := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; nlinarith [hstep n]
  have hbd : ∀ n, |x n - y n| ≤ 1 / 2 := fun n => by
    obtain ⟨a1, a2, a3, a4⟩ := hI n
    rw [abs_le]; constructor <;> linarith
  have h00 : x 0 = y 0 := by
    by_contra hne
    have hpos : 0 < |x 0 - y 0| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |x 0 - y 0|) (by norm_num : (1 : ℝ) < 2)
    have := hgrow n
    have : 1 < 2 ^ n * |x 0 - y 0| := by rwa [div_lt_iff₀ hpos] at hn
    linarith [hbd n]
  funext n
  induction n with
  | zero => exact h00
  | succ n ih => rw [Fx.flow_S n, Fy.flow_S n, ih]

end QEG.Unification.Chain
