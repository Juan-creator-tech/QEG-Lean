module

public import Mathlib
public import QEG.UnifN.QGPoleExistW
public import QEG.UnifN.QGRemainderSources
public import QEG.PaperV.CellChainN

/-!
# Paper V, Supp. Prop. S1.30: the printed cell values `b₀`, `a₀`

Along the pole orbit of the cell flow (`QEG.UnifN.CellFlow` with the two pole conditions), with
`γ₄ = νλ` the derived quartic weight, the two cell values are certified to the printed digits:

  `−1.1324035·10⁻⁴³ < b₀ = μ_{S,0}/ν < −1.1324025·10⁻⁴³`,
  `1.5853635·10⁻⁴³ < 1 − a₀ = 1 − μ_{τ,0}/(3ν) < 1.5853645·10⁻⁴³`.

* `lambdaQEG_fine`: `2.38456239·10⁻⁴⁴ ≤ λ ≤ 2.38456241·10⁻⁴⁴` (thirteen-decimal packing depth, derived `α`).
* `fastVar_zero`: `0.35616691 ≤ 𝔳(0) ≤ 0.35616692`.
* `fastVar_anti`, `fastVar_nonneg`: `𝔳` is antitone and nonnegative on the flow domain.
* `weighted_window`: a weighted sum `Σ 4⁻ᵏ(c + e_k)` with `|e_k| ≤ 2ᵏA + C` lies within `2A + (4/3)C` of `(4/3)c`.
* `cell_digits`: the two printed values.

*Superseded by the volume weight `c₂ = ρ_vac/8`*: the statement below is for the old trace target `3ν`; the carrier
chain uses `PoleRunning.cell_digits_R` and `FastPoleCited.pole_coupled` with target `3ν/4`.
-/

@[expose] public section

open Real Filter Topology

namespace QEG.PaperVN.PoleCells

open QEG.UnifN QEG.Unification.Chain

/-- **The quartic coupling to eight digits.** -/
theorem lambdaQEG_fine :
    2.38456239e-44 ≤ QEG.N.Principle.lambdaQEG ∧ QEG.N.Principle.lambdaQEG ≤ 2.38456241e-44 := by
  obtain ⟨a1, a2, -, -⟩ := QEG.N.Principle.ainvN_window
  obtain ⟨s1, s2⟩ := QEG.PaperV.CellChainN.log_one_add_sqrt5_fine
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  set A := QEG.N.Principle.ainvN with hA
  set S := Real.log (1 + √5) with hS
  have hα : QEG.N.Principle.alphaQEG = 1 / A := rfl
  have hA0 : 0 < A := by linarith
  have hb1 : 1 - 7 * (1 / (137.035998 : ℝ)) ^ 2 ≤ 1 - 7 * (1 / A) ^ 2 := by
    have : 1 / A ≤ 1 / 137.035998 := one_div_le_one_div_of_le (by norm_num) a1
    have h0 : 0 ≤ 1 / A := by positivity
    nlinarith
  have hb2 : 1 - 7 * (1 / A) ^ 2 ≤ 1 - 7 * (1 / (137.036 : ℝ)) ^ 2 := by
    have : 1 / (137.036 : ℝ) ≤ 1 / A := one_div_le_one_div_of_le hA0 a2
    have h0 : 0 ≤ 1 / (137.036 : ℝ) := by positivity
    nlinarith
  set β := 1 - 7 * (1 / A) ^ 2 with hβ
  have hβ0 : 0 < 1 - 7 * (1 / (137.035998 : ℝ)) ^ 2 := by norm_num
  have hbb1 : (1 - 7 * (1 / (137.035998 : ℝ)) ^ 2) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hβ0.le hb1 2
  have hbb2 : β ^ 2 ≤ (1 - 7 * (1 / (137.036 : ℝ)) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hb2 2
  have hSS1 : (1.1743590056195 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) s1.le 2
  have hSS2 : S ^ 2 ≤ (1.1743590056196 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) s2.le 2
  have hD1 : 4 * 3.14159265358979323846 * (299792458 : ℝ) ^ 5 * 1.1743590056195 ^ 2 *
      (1 - 7 * (1 / (137.035998 : ℝ)) ^ 2) ^ 2 ≤ 4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * β ^ 2 := by
    gcongr
  have hD2 : 4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * β ^ 2 ≤ 4 * 3.14159265358979323847 *
      (299792458 : ℝ) ^ 5 * 1.1743590056196 ^ 2 * (1 - 7 * (1 / (137.036 : ℝ)) ^ 2) ^ 2 := by
    gcongr
  have hlamD : QEG.N.Principle.lambdaQEG = 1 / (4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * β ^ 2) := by
    unfold QEG.N.Principle.lambdaQEG; rw [hα]
  have hDp : 0 < 4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * β ^ 2 := by
    have : (0 : ℝ) < 4 * 3.14159265358979323846 * (299792458 : ℝ) ^ 5 * 1.1743590056195 ^ 2 *
      (1 - 7 * (1 / (137.035998 : ℝ)) ^ 2) ^ 2 := by norm_num
    linarith
  rw [hlamD]
  constructor
  · rw [le_div_iff₀ hDp]
    calc 2.38456239e-44 * (4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * β ^ 2)
        ≤ 2.38456239e-44 * (4 * 3.14159265358979323847 * (299792458 : ℝ) ^ 5 * 1.1743590056196 ^ 2 *
          (1 - 7 * (1 / (137.036 : ℝ)) ^ 2) ^ 2) := by gcongr
      _ ≤ 1 := by norm_num
  · rw [div_le_iff₀ hDp]
    calc (1 : ℝ) ≤ 2.38456241e-44 * (4 * 3.14159265358979323846 * (299792458 : ℝ) ^ 5 *
          1.1743590056195 ^ 2 * (1 - 7 * (1 / (137.035998 : ℝ)) ^ 2) ^ 2) := by norm_num
      _ ≤ 2.38456241e-44 * (4 * π * (299792458 : ℝ) ^ 5 * S ^ 2 * β ^ 2) := by gcongr

theorem fastVar_eq (μ : ℝ) : QEG.N.Gravity.CanonicalStep.fastVar μ =
    1 / 16 * (3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ)) := by
  unfold QEG.N.Gravity.CanonicalStep.fastVar; push_cast; ring

/-- **The fast variance at zero mass**, `𝔳(0) = (3 + 3/√2 + 1/√3)/16`. -/
theorem fastVar_zero : 0.35616691 ≤ QEG.N.Gravity.CanonicalStep.fastVar 0 ∧
    QEG.N.Gravity.CanonicalStep.fastVar 0 ≤ 0.35616692 := by
  rw [fastVar_eq]
  simp only [add_zero, Real.sqrt_one, div_one]
  have r2a : (1.4142135623 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r2b : √2 ≤ (1.4142135624 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have r3a : (1.7320508075 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have r3b : √3 ≤ (1.7320508076 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have e1 : 3 / (1.4142135624 : ℝ) ≤ 3 / √2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) r2b
  have e2 : 3 / √2 ≤ 3 / (1.4142135623 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) r2a
  have e3 : 1 / (1.7320508076 : ℝ) ≤ 1 / √3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) r3b
  have e4 : 1 / √3 ≤ 1 / (1.7320508075 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) r3a
  constructor
  · have : (0.35616691 : ℝ) ≤ 1 / 16 * (3 + 3 / 1.4142135624 + 1 / 1.7320508076) := by norm_num
    linarith
  · have : 1 / 16 * (3 + 3 / 1.4142135623 + 1 / (1.7320508075 : ℝ)) ≤ 0.35616692 := by norm_num
    linarith

/-- **Antitone** on the flow domain. -/
theorem fastVar_anti {x y : ℝ} (hx : -(1 / 4) ≤ x) (hxy : x ≤ y) :
    QEG.N.Gravity.CanonicalStep.fastVar y ≤ QEG.N.Gravity.CanonicalStep.fastVar x := by
  rw [fastVar_eq, fastVar_eq]
  have k : ∀ s : ℝ, 1 ≤ s → ∀ c : ℝ, 0 ≤ c → c / √(s + y) ≤ c / √(s + x) := by
    intro s hs c hc
    apply div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (by linarith))
    exact Real.sqrt_le_sqrt (by linarith)
  have := k 1 le_rfl 3 (by norm_num)
  have := k 2 (by norm_num) 3 (by norm_num)
  have := k 3 (by norm_num) 1 (by norm_num)
  linarith

theorem fastVar_nonneg (μ : ℝ) : 0 ≤ QEG.N.Gravity.CanonicalStep.fastVar μ := by
  rw [fastVar_eq]; positivity

/-- **A weighted window.** If `|e_k| ≤ 2ᵏA + C`, then `Σ 4⁻ᵏ(c + e_k)` lies within `2A + (4/3)C`
of `(4/3)c`. -/
theorem weighted_window (c A C : ℝ) (e : ℕ → ℝ) (he : ∀ k, |e k| ≤ 2 ^ k * A + C) :
    Summable (fun k => (1 / 4 : ℝ) ^ k * (c + e k)) ∧
      |∑' k, (1 / 4 : ℝ) ^ k * (c + e k) - 4 / 3 * c| ≤ 2 * A + 4 / 3 * C := by
  have hA : ∀ k, 0 ≤ 2 ^ k * A + C := fun k => (abs_nonneg _).trans (he k)
  have hg : HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ k * A + (1 / 4 : ℝ) ^ k * C) (2 * A + 4 / 3 * C) := by
    have h1 := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right A
    have h2 := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_right C
    convert h1.add h2 using 1; norm_num
  have hb : ∀ k, ‖(1 / 4 : ℝ) ^ k * e k‖ ≤ (1 / 2 : ℝ) ^ k * A + (1 / 4 : ℝ) ^ k * C := by
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / 4 : ℝ) ^ k * |e k| ≤ (1 / 4) ^ k * (2 ^ k * A + C) :=
          mul_le_mul_of_nonneg_left (he k) (by positivity)
      _ = (1 / 2 : ℝ) ^ k * A + (1 / 4 : ℝ) ^ k * C := by
          rw [mul_add, ← mul_assoc, ← mul_pow]; norm_num
  have hse : Summable (fun k => (1 / 4 : ℝ) ^ k * e k) := Summable.of_norm_bounded hg.summable hb
  have hsc : Summable (fun k => (1 / 4 : ℝ) ^ k * c) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right c
  have hsplit : (fun k => (1 / 4 : ℝ) ^ k * (c + e k)) =
      fun k => (1 / 4 : ℝ) ^ k * c + (1 / 4 : ℝ) ^ k * e k := by funext k; ring
  refine ⟨hsplit ▸ hsc.add hse, ?_⟩
  rw [hsplit, hsc.tsum_add hse, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hn := tsum_of_norm_bounded hg hb
  rw [Real.norm_eq_abs] at hn
  have : (1 - 1 / 4 : ℝ)⁻¹ * c = 4 / 3 * c := by norm_num
  rw [this, add_sub_cancel_left]
  exact hn

/-- `0 ≤ d ≤ a·4ᵏ`, `d ≤ b`, `0 ≤ a, b` give `d ≤ 2ᵏ√(ab)`. -/
theorem min_sqrt {d a b : ℝ} (k : ℕ) (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : d ≤ a * 4 ^ k) (h2 : d ≤ b) : d ≤ 2 ^ k * √(a * b) := by
  have hsq : d ^ 2 ≤ (2 ^ k) ^ 2 * (a * b) := by
    have e : (2 ^ k : ℝ) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e]
    have : d * d ≤ (a * 4 ^ k) * b := mul_le_mul h1 h2 hd (by positivity)
    nlinarith
  calc d = √(d ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ √((2 ^ k) ^ 2 * (a * b)) := Real.sqrt_le_sqrt hsq
    _ = 2 ^ k * √(a * b) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

set_option maxHeartbeats 2000000 in
/-- **The printed cell values** (Supp. Prop. S1.30 (i), (ii)): along the pole orbit, at the derived
`ν = nuQEG` and `γ₄ = νλ`, `b₀ = μ_{S,0}/ν` and `a₀ = μ_{τ,0}/(3ν)` round to `−1.132403·10⁻⁴³`
and `1 − 1.585364·10⁻⁴³`. -/
theorem cell_digits {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlow QEG.N.Principle.gammaQEG μτ μS rτ rS)
    (hS0 : μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS QEG.N.Principle.gammaQEG μτ μS rS k)
    (hT0 : μτ 0 = 3 * QEG.N.Principle.nuQEG -
      ∑' k, (1 / 4 : ℝ) ^ k * gT QEG.N.Principle.gammaQEG μτ μS rτ k) :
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
  have hγ1 : γ ≤ 5.228e-96 := g2
  set V := QEG.N.Gravity.CanonicalStep.fastVar
  -- the orbit bounds
  have hτ0 : ∀ n, 0 ≤ μτ n := trace_nonneg_of_pole (by linarith) hγ0 hγ1 F hT0
  have hSw : ∀ n, -(5 * γ) < μS n ∧ μS n < 0 := fun n => (shear_window_of_pole hγ0 hγ1 F hτ0 hS0 n).1
  -- the shear variance stays within `γ` above `𝔳(0)`
  have hvS : ∀ n, V 0 ≤ V (μS n) ∧ V (μS n) ≤ V 0 + γ := by
    intro n
    obtain ⟨a, b⟩ := hSw n
    have hd : -(1 / 4) ≤ μS n := by linarith
    refine ⟨fastVar_anti hd b.le, ?_⟩
    have := fastVar_lip hd (le_refl (0 : ℝ) |>.trans' (by norm_num : -(1 / 4 : ℝ) ≤ 0))
    rw [abs_le] at this
    have : |μS n - 0| ≤ 5 * γ := by rw [sub_zero, abs_of_neg b]; linarith
    linarith [(abs_le.mp (fastVar_lip hd (by norm_num : -(1 / 4 : ℝ) ≤ 0))).2]
  -- the trace sources are nonnegative, so `μ_{τ,n} ≤ 4ⁿ 3ν`
  have hgT : ∀ n, 0 ≤ gT γ μτ μS rτ n := by
    intro n
    unfold gT srcT
    have h1 := (hvS n).1
    have h2 := fastVar_nonneg (μτ n)
    have hr := abs_le.mp (F.rem_τ n)
    have : 0 ≤ 3 * (3 * V (μτ n) + 5 * V (μS n)) + 18 * V (μτ n) + rτ n := by
      have : (3.1e-90 : ℝ) ≤ 15 * 0.35616691 := by norm_num
      nlinarith
    exact mul_nonneg hγ0.le this
  have hgTb : ∀ k, |gT γ μτ μS rτ k| ≤ 17 * γ := by
    intro k
    unfold gT
    have hs := srcT_dom (F.dom_τ k) (F.dom_S k)
    have hr := abs_le.mp (F.rem_τ k)
    have h17 : |srcT (μτ k) (μS k) + rτ k| ≤ 17 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]
    rw [abs_mul, abs_of_pos hγ0]
    nlinarith
  have hτup : ∀ n, μτ n ≤ 4 ^ n * (3 * ν) := by
    intro n
    obtain ⟨h, -⟩ := tail_formula μτ (gT γ μτ μS rτ) (17 * γ) (3 * ν) hgTb
      (fun n => by unfold gT; exact F.flow_τ n) hT0 n
    have hs : 0 ≤ ∑' j, (1 / 4 : ℝ) ^ j * gT γ μτ μS rτ (n + j) :=
      tsum_nonneg fun j => mul_nonneg (by positivity) (hgT _)
    linarith
  -- the trace-variance defect `d_n = 𝔳(0) − 𝔳(μ_{τ,n})`
  have hdef : ∀ n, 0 ≤ V 0 - V (μτ n) ∧ V 0 - V (μτ n) ≤ 2 ^ n * √(0.6 * ν * 0.35616692) := by
    intro n
    have hd0 : 0 ≤ V 0 - V (μτ n) := by
      have := fastVar_anti (by norm_num : -(1 / 4 : ℝ) ≤ 0) (hτ0 n); linarith
    refine ⟨hd0, min_sqrt n hd0 (by positivity) (by norm_num) ?_ ?_⟩
    · have hl := abs_le.mp (fastVar_lip (by norm_num : -(1 / 4 : ℝ) ≤ 0) (by linarith [hτ0 n] : -(1 / 4) ≤ μτ n))
      have := hτup n
      have h4 : (0 : ℝ) ≤ 4 ^ n := by positivity
      have : |(0 : ℝ) - μτ n| = μτ n := by rw [zero_sub, abs_neg, abs_of_nonneg (hτ0 n)]
      nlinarith
    · have := fastVar_nonneg (μτ n); linarith
  set s := √(0.6 * ν * 0.35616692) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 7e-27 := by
    rw [hs, Real.sqrt_le_left (by norm_num)]
    nlinarith
  -- the shear sum
  have heS : ∀ k, |(srcS (μτ k) (μS k) + rS k) - 10 * V 0| ≤ 2 ^ k * (3 * s) + (7 * γ + 3.1e-90) := by
    intro k
    unfold srcS
    obtain ⟨d0, d1⟩ := hdef k
    obtain ⟨w0, w1⟩ := hvS k
    have hr := abs_le.mp (F.rem_S k)
    rw [abs_le]
    constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have heT : ∀ k, |(srcT (μτ k) (μS k) + rτ k) - 42 * V 0| ≤ 2 ^ k * (27 * s) + (15 * γ + 3.1e-90) := by
    intro k
    unfold srcT
    obtain ⟨d0, d1⟩ := hdef k
    obtain ⟨w0, w1⟩ := hvS k
    have hr := abs_le.mp (F.rem_τ k)
    rw [abs_le]
    constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  obtain ⟨-, wS⟩ := weighted_window (10 * V 0) (3 * s) (7 * γ + 3.1e-90)
    (fun k => (srcS (μτ k) (μS k) + rS k) - 10 * V 0) heS
  obtain ⟨-, wT⟩ := weighted_window (42 * V 0) (27 * s) (15 * γ + 3.1e-90)
    (fun k => (srcT (μτ k) (μS k) + rτ k) - 42 * V 0) heT
  have eS : ∑' k, (1 / 4 : ℝ) ^ k * (10 * V 0 + ((srcS (μτ k) (μS k) + rS k) - 10 * V 0)) =
      ∑' k, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) := by
    congr 1; funext k; ring
  have eT : ∑' k, (1 / 4 : ℝ) ^ k * (42 * V 0 + ((srcT (μτ k) (μS k) + rτ k) - 42 * V 0)) =
      ∑' k, (1 / 4 : ℝ) ^ k * (srcT (μτ k) (μS k) + rτ k) := by
    congr 1; funext k; ring
  rw [eS] at wS
  rw [eT] at wT
  set TS := ∑' k, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) with hTS
  set TT := ∑' k, (1 / 4 : ℝ) ^ k * (srcT (μτ k) (μS k) + rτ k) with hTT
  have hgSsum : ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k = γ * TS := by
    rw [hTS, ← tsum_mul_left]; congr 1; funext k; unfold gS; ring
  have hgTsum : ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS rτ k = γ * TT := by
    rw [hTT, ← tsum_mul_left]; congr 1; funext k; unfold gT; ring
  have hbS : μS 0 / ν = -(lam * TS) := by
    rw [hS0, hgSsum, hgnl]; field_simp
  have haT : 1 - μτ 0 / (3 * ν) = lam / 3 * TT := by
    rw [hT0, hgTsum, hgnl]; field_simp; ring
  rw [abs_le] at wS wT
  have hγs : 2 * (3 * s) + 4 / 3 * (7 * γ + 3.1e-90) ≤ 1e-25 := by nlinarith
  have hγt : 2 * (27 * s) + 4 / 3 * (15 * γ + 3.1e-90) ≤ 1e-24 := by nlinarith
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

set_option maxHeartbeats 2000000 in
/-- **(iii) The shear weight induced at `b = 0`.** Along any flow orbit with `μ_{S,0} = 0` and a
nonnegative trace coordinate bounded by `4ⁿ·3ν` (as on the trace pole orbit), the dimensionful shear
pole tends to `L` with `1.1324025·10⁻⁴³ν < L < 1.1324035·10⁻⁴³ν`: the quartic fluctuations generate an
isotropic shear weight, of which `b₀` is the exact compensation. -/
theorem free_shear_limit {μτ μS rτ rS : ℕ → ℝ}
    (F : CellFlow QEG.N.Principle.gammaQEG μτ μS rτ rS) (hS0 : μS 0 = 0)
    (hτ0 : ∀ n, 0 ≤ μτ n) (hτup : ∀ n, μτ n ≤ 4 ^ n * (3 * QEG.N.Principle.nuQEG)) :
    ∃ L, Tendsto (fun n => (1 / 4 : ℝ) ^ n * μS n) atTop (𝓝 L) ∧
      1.1324025e-43 * QEG.N.Principle.nuQEG < L ∧ L < 1.1324035e-43 * QEG.N.Principle.nuQEG := by
  set ν := QEG.N.Principle.nuQEG with hνdef
  set lam := QEG.N.Principle.lambdaQEG with hlamdef
  set γ := QEG.N.Principle.gammaQEG with hγdef
  have hgnl : γ = ν * lam := rfl
  obtain ⟨ν1, ν2⟩ : 2.1922e-52 ≤ ν ∧ ν ≤ 2.1923e-52 := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨l1, l2⟩ := lambdaQEG_fine
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  obtain ⟨v1, v2⟩ := fastVar_zero
  have hγ0 : 0 < γ := by linarith
  set V := QEG.N.Gravity.CanonicalStep.fastVar
  have hgS : ∀ k, |gS γ μτ μS rS k| ≤ 4 * γ := by
    intro k
    unfold gS
    have hs := srcS_dom (F.dom_τ k) (F.dom_S k)
    have hr := abs_le.mp (F.rem_S k)
    have h4 : |srcS (μτ k) (μS k) + rS k| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, hr.1, hr.2]
    rw [abs_mul, abs_of_pos hγ0]
    nlinarith
  -- `|μ_{S,n}| ≤ 4ⁿ·(16/3)γ` from the closed form
  have hSup : ∀ n, |μS n| ≤ 4 ^ n * (16 / 3 * γ) := by
    intro n
    have h := QEG.N.Gravity.Pole.orbit_closed_form μS (gS γ μτ μS rS) (fun n => by unfold gS; exact F.flow_S n) n
    rw [h, hS0, zero_add, abs_mul, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc |∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k|
        ≤ ∑ k ∈ Finset.range n, (1 / 4 : ℝ) ^ k * (4 * γ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hgS k) (by positivity)
      _ ≤ 16 / 3 * γ := by
          rw [← Finset.sum_mul, geom_sum_eq (by norm_num) n]
          have : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
          have : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have e : ((1 / 4 : ℝ) ^ n - 1) / (1 / 4 - 1) = 4 / 3 * (1 - (1 / 4) ^ n) := by
            field_simp; ring
          rw [e]
          nlinarith
  have hdτ : ∀ n, 0 ≤ V 0 - V (μτ n) ∧ V 0 - V (μτ n) ≤ 2 ^ n * √(0.6 * ν * 0.35616692) := by
    intro n
    have hd0 : 0 ≤ V 0 - V (μτ n) := by
      have := fastVar_anti (by norm_num : -(1 / 4 : ℝ) ≤ 0) (hτ0 n); linarith
    refine ⟨hd0, min_sqrt n hd0 (by positivity) (by norm_num) ?_ ?_⟩
    · have hl := abs_le.mp (fastVar_lip (by norm_num : -(1 / 4 : ℝ) ≤ 0) (by linarith [hτ0 n] : -(1 / 4) ≤ μτ n))
      have := hτup n
      have : |(0 : ℝ) - μτ n| = μτ n := by rw [zero_sub, abs_neg, abs_of_nonneg (hτ0 n)]
      nlinarith
    · have := fastVar_nonneg (μτ n); linarith
  have hdS : ∀ n, |V (μS n) - V 0| ≤ 2 ^ n * √(16 / 15 * γ * 0.396) := by
    intro n
    have hd := F.dom_S n
    have hl := fastVar_lip hd (by norm_num : -(1 / 4 : ℝ) ≤ 0)
    rw [sub_zero] at hl
    refine min_sqrt n (abs_nonneg _) (by positivity) (by norm_num) ?_ ?_
    · have := hSup n; nlinarith
    · rw [abs_le]
      have a := QEG.UnifN.fastVar_quarter hd
      have b := QEG.UnifN.fastVar_quarter (by norm_num : -(1 / 4 : ℝ) ≤ 0)
      have c := fastVar_nonneg (μS n)
      constructor <;> linarith
  set s := √(0.6 * ν * 0.35616692) with hs
  set t := √(16 / 15 * γ * 0.396) with ht
  have hs1 : s ≤ 7e-27 := by rw [hs, Real.sqrt_le_left (by norm_num)]; nlinarith
  have ht1 : t ≤ 2e-48 := by rw [ht, Real.sqrt_le_left (by norm_num)]; nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have heS : ∀ k, |(srcS (μτ k) (μS k) + rS k) - 10 * V 0| ≤ 2 ^ k * (3 * s + 7 * t) + 3.1e-90 := by
    intro k
    unfold srcS
    obtain ⟨d0, d1⟩ := hdτ k
    have w := abs_le.mp (hdS k)
    have hr := abs_le.mp (F.rem_S k)
    rw [abs_le]
    constructor <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  obtain ⟨-, wS⟩ := weighted_window (10 * V 0) (3 * s + 7 * t) 3.1e-90
    (fun k => (srcS (μτ k) (μS k) + rS k) - 10 * V 0) heS
  have eS : ∑' k, (1 / 4 : ℝ) ^ k * (10 * V 0 + ((srcS (μτ k) (μS k) + rS k) - 10 * V 0)) =
      ∑' k, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) := by
    congr 1; funext k; ring
  rw [eS] at wS
  set TS := ∑' k, (1 / 4 : ℝ) ^ k * (srcS (μτ k) (μS k) + rS k) with hTS
  have hlim := QEG.N.Gravity.Pole.trace_limit μS (gS γ μτ μS rS) (4 * γ) hgS
    (fun n => by unfold gS; exact F.flow_S n)
  have hgSsum : ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS rS k = γ * TS := by
    rw [hTS, ← tsum_mul_left]; congr 1; funext k; unfold gS; ring
  rw [hS0, zero_add, hgSsum] at hlim
  refine ⟨γ * TS, hlim, ?_, ?_⟩
  · rw [abs_le] at wS
    have TS1 : 4 / 3 * (10 * 0.35616691) - 1e-25 ≤ TS := by nlinarith
    have : 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) ≤ lam * TS :=
      mul_le_mul l1 TS1 (by norm_num) (by linarith)
    rw [hgnl, mul_assoc]
    have hν0 : 0 < ν := by linarith
    nlinarith [show (1.1324025e-43 : ℝ) < 2.38456239e-44 * (4 / 3 * (10 * 0.35616691) - 1e-25) by norm_num]
  · rw [abs_le] at wS
    have TS2 : TS ≤ 4 / 3 * (10 * 0.35616692) + 1e-25 := by nlinarith
    have : lam * TS ≤ 2.38456241e-44 * (4 / 3 * (10 * 0.35616692) + 1e-25) :=
      mul_le_mul l2 TS2 (by linarith) (by norm_num)
    rw [hgnl, mul_assoc]
    have hν0 : 0 < ν := by linarith
    nlinarith [show (2.38456241e-44 : ℝ) * (4 / 3 * (10 * 0.35616692) + 1e-25) < 1.1324035e-43 by norm_num]

/-- **The remainders realized at the running quartic coefficient.** At step `n` the higher-order part
is that of the fast block with the quartic coefficient `q n ∈ (0, 5.228·10⁻⁹⁶]` of that step
(`remaindersW_of_sources` with the coefficient depending on the step); the size `3.1·10⁻⁹⁰` and the
slope `1/10` do not depend on it. -/
theorem remaindersW_running (q : ℕ → ℝ) (hq : ∀ n, 0 < q n ∧ q n ≤ 5.228e-96) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    RemaindersW rτ rS := by
  have lip2 : ∀ r : ℕ → ℝ → ℝ → ℝ,
      (∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => r n a b) (Set.Ici (-(1 / 4)))) →
      (∀ n a, -(1 / 4) ≤ a → LineSources (q n) (fun b => r n a b) (Set.Icc (-(1 / 4)) (1 / 4))) →
      ∀ n a b a' b', InDom a b → InDom a' b' → |r n a b - r n a' b'| ≤ 0.1 * (|a - a'| + |b - b'|) := by
    intro r la lb n a b a' b' h h'
    have e1 := (la n b h.2.1 h.2.2).lip (convex_Ici _) (hq n).1 (hq n).2 (Set.mem_Ici.2 h.1) (Set.mem_Ici.2 h'.1)
    have e2 := (lb n a' h'.1).lip (convex_Icc _ _) (hq n).1 (hq n).2 ⟨h.2.1, h.2.2⟩ ⟨h'.2.1, h'.2.2⟩
    have t := abs_sub_le (r n a b) (r n a' b) (r n a' b')
    linarith
  refine ⟨fun n a b h => ((lτa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size (hq n).1 (hq n).2,
    fun n a b h => ((lSa n b h.2.1 h.2.2).pt a (Set.mem_Ici.2 h.1)).size (hq n).1 (hq n).2,
    lip2 rτ lτa lτb, lip2 rS lSa lSb⟩

/-- **Supp. Prop. S1.30 (i), (ii): exactly one pair of cell orbits obeys the two pole conditions**, with
the flow weight `γ₄ = gammaQEG`, the derived `ν = nuQEG`, and the higher-order parts realized at the
running quartic coefficient of each step. -/
theorem pole_orbit_running (q : ℕ → ℝ) (hq : ∀ n, 0 < q n ∧ q n ≤ 5.228e-96) (rτ rS : ℕ → ℝ → ℝ → ℝ)
    (lτa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rτ n a b) (Set.Ici (-(1 / 4))))
    (lτb : ∀ n a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rτ n a b) (Set.Icc (-(1 / 4)) (1 / 4)))
    (lSa : ∀ n b, -(1 / 4) ≤ b → b ≤ 1 / 4 → LineSources (q n) (fun a => rS n a b) (Set.Ici (-(1 / 4))))
    (lSb : ∀ n a, -(1 / 4) ≤ a → LineSources (q n) (fun b => rS n a b) (Set.Icc (-(1 / 4)) (1 / 4))) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlow QEG.N.Principle.gammaQEG μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μS 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS QEG.N.Principle.gammaQEG μτ μS (fun n => rS n (μτ n) (μS n)) k = 0 ∧
      μτ 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT QEG.N.Principle.gammaQEG μτ μS (fun n => rτ n (μτ n) (μS n)) k =
        3 * QEG.N.Principle.nuQEG ∧
      ∀ μτ' μS' : ℕ → ℝ,
        CellFlow QEG.N.Principle.gammaQEG μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μS' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS QEG.N.Principle.gammaQEG μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = 0 →
        μτ' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT QEG.N.Principle.gammaQEG μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k =
          3 * QEG.N.Principle.nuQEG →
        μτ' = μτ ∧ μS' = μS := by
  obtain ⟨ν1, -⟩ := QEG.N.Gravity.CarrierInputs.nu_range
  obtain ⟨g1, g2⟩ := QEG.N.Principle.gammaQEG_window
  exact pole_orbit_exists_unique_W (by unfold QEG.N.Principle.nuQEG; linarith) (by linarith) g2 rτ rS
    (remaindersW_running q hq rτ rS lτa lτb lSa lSb)

end QEG.PaperVN.PoleCells
