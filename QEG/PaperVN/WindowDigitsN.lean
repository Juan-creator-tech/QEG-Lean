module

public import Mathlib
public import QEG.PaperVN.PoleCellsN
public import QEG.PaperVN.WindowMargin
public import QEG.PaperIII.StorageChain

/-!
# Paper V, Supp. Props. S1.19, Thm. S1.24, Cor. S1.25: gaps, trial state and benchmarks

* `nu_fine`, `gamma_fine`: `ν = 1/(2πc⁶)` to eleven digits and `γ₄ = νλ` to eight.
* `nu_primitive`: at the primitive cone slope `(c⁽⁰⁾)⁻² = (5π/12)α_prim⁸`,
  `α_prim = 1/(16π√(12π/5))`, the cell ratio `1/(2π(c⁽⁰⁾)⁶)` is below `2.3·10⁻⁵²`.
* `BNcar_bounds`: the bound `B_N` between its leading term `K·3Y₂√(64(N+1)γ)/16` and that term plus
  `γK(Y₄/4 + Y₃u/√8)`, `u⁴ ≥ 64(N+1)/γ`.
* `benchmarks`: `B₀`, `B₁`, `B_{10⁶}` to the printed six digits for `9 ≤ K ≤ 9.0000001`.
* `K_window`: `9/s⁶ ∈ [9, 9.0000001]` for `1 − 10⁻⁹⁰ ≤ s ≤ 1`.
* `trial_energy`: the Gaussian trial state of width two in the six collective coordinates has energy
  below `1/5`.
* `fast_floor`: the fast frequencies `√(|σ| + νm_j)`, `m = (3a, b, …, b)`, are at least
  `√(1 + ν min{0, b})` on every nonzero character.
-/

@[expose] public section

open Real

namespace QEG.PaperVN.WindowDigits

theorem nu_fine : 2.1922794559e-52 ≤ QEG.N.Principle.nuQEG ∧
    QEG.N.Principle.nuQEG ≤ 2.1922794560e-52 := by
  unfold QEG.N.Principle.nuQEG QEG.N.Gravity.CarrierInputs.nu
  push_cast
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem gamma_fine : 5.2276271389e-96 ≤ QEG.N.Principle.gammaQEG ∧
    QEG.N.Principle.gammaQEG ≤ 5.2276271830e-96 := by
  obtain ⟨n1, n2⟩ := nu_fine
  obtain ⟨l1, l2⟩ := QEG.PaperVN.PoleCells.lambdaQEG_fine
  have hg : QEG.N.Principle.gammaQEG = QEG.N.Principle.nuQEG * QEG.N.Principle.lambdaQEG := rfl
  rw [hg]
  constructor
  · calc (5.2276271389e-96 : ℝ) ≤ 2.1922794559e-52 * 2.38456239e-44 := by norm_num
      _ ≤ _ := mul_le_mul n1 l1 (by norm_num) (by linarith)
  · calc _ ≤ (2.1922794560e-52 : ℝ) * 2.38456241e-44 := mul_le_mul n2 l2 (by linarith) (by norm_num)
      _ ≤ 5.2276271830e-96 := by norm_num

/-- **The cell ratio at the primitive cone slope.** -/
theorem nu_primitive {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdef : (c₀ ^ 2)⁻¹ = 5 * π / 12 * (1 / (16 * π * √(12 * π / 5))) ^ 8) :
    1 / (2 * π * c₀ ^ 6) < 2.3e-52 := by
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hπ : 0 < π := pi_pos
  set z := 1 / (16 * π * √(12 * π / 5)) with hz
  have hs1 : 2.7458 ≤ √(12 * π / 5) := Real.le_sqrt_of_sq_le (by linarith)
  have hz2 : z ≤ 0.007246 := by
    rw [hz, div_le_iff₀ (by positivity)]
    have hp1' : (3.1415926535 : ℝ) ≤ π := by linarith
    have : 16 * 3.1415926535 * 2.7458 ≤ 16 * π * √(12 * π / 5) := by gcongr
    linarith
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  -- `1/(2πc₀⁶) = (c₀²)⁻³/(2π) = ((5π/12)z⁸)³/(2π)`
  have e : 1 / (2 * π * c₀ ^ 6) = ((c₀ ^ 2)⁻¹) ^ 3 / (2 * π) := by
    field_simp
  rw [e, hdef]
  have hz8 : z ^ 8 ≤ 0.007246 ^ 8 := pow_le_pow_left₀ hz0 hz2 8
  have h1 : 5 * π / 12 * z ^ 8 ≤ 5 * 3.1415926536 / 12 * 0.007246 ^ 8 := by
    have : 5 * π / 12 ≤ 5 * 3.1415926536 / 12 := by linarith
    exact mul_le_mul this hz8 (by positivity) (by norm_num)
  have h0 : 0 ≤ 5 * π / 12 * z ^ 8 := by positivity
  have h3 : (5 * π / 12 * z ^ 8) ^ 3 ≤ (5 * 3.1415926536 / 12 * 0.007246 ^ 8) ^ 3 :=
    pow_le_pow_left₀ h0 h1 3
  rw [div_lt_iff₀ (by positivity)]
  have h4 : 2.3e-52 * (2 * 3.1415926535) ≤ 2.3e-52 * (2 * π) := by nlinarith
  calc (5 * π / 12 * z ^ 8) ^ 3 ≤ (5 * 3.1415926536 / 12 * 0.007246 ^ 8) ^ 3 := h3
    _ < 2.3e-52 * (2 * 3.1415926535) := by norm_num
    _ ≤ 2.3e-52 * (2 * π) := h4

/-- The quantities of `BNcar`. -/
noncomputable def Y2 : ℝ := (1 / 2) * √(42 * 44)
noncomputable def Y3 : ℝ := √(42 * 44 * 46 / 8)
noncomputable def Y4 : ℝ := (1 / 4) * √(42 * 44 * 46 * 48)

theorem Y2_bounds : 21.494185260 ≤ Y2 ∧ Y2 ≤ 21.494185261 := by
  unfold Y2
  have a : (42.98837052 : ℝ) ≤ √(42 * 44) := Real.le_sqrt_of_sq_le (by norm_num)
  have b : √(42 * 44) ≤ (42.988370522 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  constructor <;> linarith

theorem Y34_bounds : 0 ≤ Y3 ∧ Y3 ≤ 104 ∧ 0 ≤ Y4 ∧ Y4 ≤ 506 := by
  unfold Y3 Y4
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩, by positivity, ?_⟩
  have : √(42 * 44 * 46 * 48 : ℝ) ≤ 2024 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc (1 / 4 : ℝ) * √(42 * 44 * 46 * 48) ≤ 1 / 4 * 2024 := by gcongr
    _ ≤ 506 := by norm_num

/-- **The two sides of `B_N`.** -/
theorem BNcar_bounds {K γ N a b u : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) (hN : 0 ≤ N)
    (ha0 : 0 ≤ a) (ha : a ^ 2 ≤ 64 * (N + 1) * γ) (hb : 64 * (N + 1) * γ ≤ b ^ 2) (hb0 : 0 ≤ b)
    (hu0 : 0 ≤ u) (hu : 64 * (N + 1) / γ ≤ u ^ 4) :
    K * 3 * Y2 * a / 16 ≤ QEG.PaperVN.WindowMargin.BNcar K γ N ∧
      QEG.PaperVN.WindowMargin.BNcar K γ N ≤ K * 3 * Y2 * b / 16 + γ * K * (Y4 / 4 + Y3 * u / √8) := by
  have hY2 : 0 ≤ Y2 := by have := Y2_bounds; linarith
  obtain ⟨hY3, -, hY4, -⟩ := Y34_bounds
  set U := √(64 * (N + 1) / γ) with hU
  have hU0 : 0 ≤ U := Real.sqrt_nonneg _
  have hUsq : U ^ 2 = 64 * (N + 1) / γ := by rw [hU, Real.sq_sqrt (by positivity)]
  have hB : QEG.PaperVN.WindowMargin.BNcar K γ N =
      K * 3 * Y2 * (γ * U) / 16 + γ * K * (Y4 / 4 + Y3 * √U / √8) := by
    unfold QEG.PaperVN.WindowMargin.BNcar QEG.N.Gravity.Mixing.BN QEG.N.Gravity.Mixing.U2 Y2 Y3 Y4
    rw [one_div_one, one_mul, ← hU]
    push_cast; ring
  have hγU : γ * U = √(64 * (N + 1) * γ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ γ * U)]
    congr 1
    rw [mul_pow, hUsq]; field_simp
  have hlo : a ≤ γ * U := by rw [hγU]; exact Real.le_sqrt_of_sq_le ha
  have hhi : γ * U ≤ b := by
    rw [hγU]; exact Real.sqrt_le_iff.mpr ⟨hb0, hb⟩
  have hU2 : U ≤ u ^ 2 := by
    have : U ^ 2 ≤ (u ^ 2) ^ 2 := by rw [hUsq, ← pow_mul]; exact hu
    exact (pow_le_pow_iff_left₀ hU0 (by positivity) two_ne_zero).mp this
  have hsU : √U ≤ u := Real.sqrt_le_iff.mpr ⟨hu0, hU2⟩
  rw [hB]
  have hr0 : 0 ≤ γ * K * (Y4 / 4 + Y3 * √U / √8) := by positivity
  refine ⟨?_, ?_⟩
  · have : K * 3 * Y2 * a / 16 ≤ K * 3 * Y2 * (γ * U) / 16 := by gcongr
    linarith
  · have h1 : K * 3 * Y2 * (γ * U) / 16 ≤ K * 3 * Y2 * b / 16 := by gcongr
    have h3 : γ * K * (Y4 / 4 + Y3 * √U / √8) ≤ γ * K * (Y4 / 4 + Y3 * u / √8) := by gcongr
    linarith

/-- **The prefactor at the carrier point.** -/
theorem K_window {s : ℝ} (h1 : 1 - 1e-90 ≤ s) (h2 : s ≤ 1) : 9 ≤ 9 / s ^ 6 ∧ 9 / s ^ 6 ≤ 9.0000001 := by
  have hs0 : 0 < s := by linarith
  have hp : s ^ 6 ≤ 1 := pow_le_one₀ hs0.le h2
  have hq : (1 - 1e-90 : ℝ) ^ 6 ≤ s ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  have hpos : 0 < s ^ 6 := by positivity
  constructor
  · rw [le_div_iff₀ hpos]; linarith
  · rw [div_le_iff₀ hpos]
    calc (9 : ℝ) ≤ 9.0000001 * (1 - 1e-90) ^ 6 := by norm_num
      _ ≤ 9.0000001 * s ^ 6 := by gcongr

set_option maxHeartbeats 1000000 in
/-- **The three benchmarks** of Supp. Cor. S1.25 to the printed digits. -/
theorem benchmarks {K : ℝ} (hK1 : 9 ≤ K) (hK2 : K ≤ 9.0000001) :
    6.634475e-46 < QEG.PaperVN.WindowMargin.BNcar K QEG.N.Principle.gammaQEG 0 ∧
    QEG.PaperVN.WindowMargin.BNcar K QEG.N.Principle.gammaQEG 0 < 6.634485e-46 ∧
    9.382575e-46 < QEG.PaperVN.WindowMargin.BNcar K QEG.N.Principle.gammaQEG 1 ∧
    QEG.PaperVN.WindowMargin.BNcar K QEG.N.Principle.gammaQEG 1 < 9.382585e-46 ∧
    6.634485e-43 < QEG.PaperVN.WindowMargin.BNcar K QEG.N.Principle.gammaQEG 1e6 ∧
    QEG.PaperVN.WindowMargin.BNcar K QEG.N.Principle.gammaQEG 1e6 < 6.634495e-43 := by
  obtain ⟨g1, g2⟩ := gamma_fine
  set γ := QEG.N.Principle.gammaQEG
  have hγ : 0 < γ := by linarith
  obtain ⟨y1, y2⟩ := Y2_bounds
  obtain ⟨-, y3, -, y4⟩ := Y34_bounds
  have hs8 : 2.8 ≤ √(8 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hK0 : 0 ≤ K := by linarith
  -- tails
  have tail : ∀ u : ℝ, 0 ≤ u → u ≤ 1e26 → γ * K * (Y4 / 4 + Y3 * u / √8) ≤ 1e-60 := by
    intro u hu0 hu
    have : Y3 * u / √8 ≤ 104 * 1e26 / 2.8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : Y3 * u ≤ 104 * 1e26 := mul_le_mul y3 hu hu0 (by norm_num)
      nlinarith
    have hY4 : Y4 / 4 ≤ 506 / 4 := by linarith
    obtain ⟨hY3', -, hY4', -⟩ := Y34_bounds
    have hp : 0 ≤ Y4 / 4 + Y3 * u / √8 :=
      add_nonneg (div_nonneg hY4' (by norm_num)) (div_nonneg (mul_nonneg hY3' hu0) (Real.sqrt_nonneg _))
    calc γ * K * (Y4 / 4 + Y3 * u / √8) ≤ 5.2276271830e-96 * 9.0000001 * (506 / 4 + 104 * 1e26 / 2.8) := by
          gcongr
      _ ≤ 1e-60 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (BNcar_bounds (N := 0) (a := 1.8291203811e-47) (b := 1.8291203890e-47) (u := 1.9e24) hK0 hγ
      (le_refl 0) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ hγ]; norm_num; linarith)).1
    have : 9 * 3 * 21.494185260 * 1.8291203811e-47 / 16 ≤ K * 3 * Y2 * 1.8291203811e-47 / 16 := by gcongr
    linarith [show (6.634475e-46 : ℝ) < 9 * 3 * 21.494185260 * 1.8291203811e-47 / 16 by norm_num]
  · have h := (BNcar_bounds (N := 0) (a := 1.8291203811e-47) (b := 1.8291203890e-47) (u := 1.9e24) hK0 hγ
      (le_refl 0) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ hγ]; norm_num; linarith)).2
    have t := tail 1.9e24 (by norm_num) (by norm_num)
    have : K * 3 * Y2 * 1.8291203890e-47 / 16 ≤ 9.0000001 * 3 * 21.494185261 * 1.8291203890e-47 / 16 := by
      gcongr
    linarith [show (9.0000001 : ℝ) * 3 * 21.494185261 * 1.8291203890e-47 / 16 + 1e-60 < 6.634485e-46 by norm_num]
  · have h := (BNcar_bounds (N := 1) (a := 2.5867668502e-47) (b := 2.5867668613e-47) (u := 2.3e24) hK0 hγ
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ hγ]; norm_num; linarith)).1
    have : 9 * 3 * 21.494185260 * 2.5867668502e-47 / 16 ≤ K * 3 * Y2 * 2.5867668502e-47 / 16 := by gcongr
    linarith [show (9.382575e-46 : ℝ) < 9 * 3 * 21.494185260 * 2.5867668502e-47 / 16 by norm_num]
  · have h := (BNcar_bounds (N := 1) (a := 2.5867668502e-47) (b := 2.5867668613e-47) (u := 2.3e24) hK0 hγ
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ hγ]; norm_num; linarith)).2
    have t := tail 2.3e24 (by norm_num) (by norm_num)
    have : K * 3 * Y2 * 2.5867668613e-47 / 16 ≤ 9.0000001 * 3 * 21.494185261 * 2.5867668613e-47 / 16 := by
      gcongr
    linarith [show (9.0000001 : ℝ) * 3 * 21.494185261 * 2.5867668613e-47 / 16 + 1e-60 < 9.382585e-46 by norm_num]
  · have h := (BNcar_bounds (N := 1e6) (a := 1.8291212957e-44) (b := 1.8291213035e-44) (u := 6e25) hK0 hγ
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ hγ]; norm_num; linarith)).1
    have : 9 * 3 * 21.494185260 * 1.8291212957e-44 / 16 ≤ K * 3 * Y2 * 1.8291212957e-44 / 16 := by gcongr
    linarith [show (6.634485e-43 : ℝ) < 9 * 3 * 21.494185260 * 1.8291212957e-44 / 16 by norm_num]
  · have h := (BNcar_bounds (N := 1e6) (a := 1.8291212957e-44) (b := 1.8291213035e-44) (u := 6e25) hK0 hγ
      (by norm_num) (by norm_num) (by norm_num; linarith) (by norm_num; linarith) (by norm_num) (by norm_num)
      (by rw [div_le_iff₀ hγ]; norm_num; linarith)).2
    have t := tail 6e25 (by norm_num) (by norm_num)
    have : K * 3 * Y2 * 1.8291213035e-44 / 16 ≤ 9.0000001 * 3 * 21.494185261 * 1.8291213035e-44 / 16 := by
      gcongr
    linarith [show (9.0000001 : ℝ) * 3 * 21.494185261 * 1.8291213035e-44 / 16 + 1e-60 < 6.634495e-43 by norm_num]

/-- **The trial state.** A Gaussian of standard deviation two in each of the six collective
coordinates has kinetic energy `6 · 1/(8·4) = 3/16` and, with second moments `4` and the fourth
moments of the trace–shear quartic `E(3τ² + |S|²)² = 1472` (CITED, Gaussian moments), on-site energy
`6νa + 10νb + 46γ₄` per cell average, plus the fast-average terms `≤ 1000γ₄`; for `a ≤ 1`, `|b| ≤ 1`
the total is below `1/5`. -/
theorem trial_energy {a b : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb : |b| ≤ 1) :
    6 * (1 / (8 * 4)) + QEG.N.Principle.nuQEG * (6 * a + 10 * |b|) +
      QEG.N.Principle.gammaQEG * (1472 / 32 + 1000) < 1 / 5 := by
  obtain ⟨n1, n2⟩ := nu_fine
  obtain ⟨g1, g2⟩ := gamma_fine
  have hb0 := abs_nonneg b
  have : QEG.N.Principle.nuQEG * (6 * a + 10 * |b|) ≤ 2.1922794560e-52 * 16 := by
    have h0 : 0 ≤ 6 * a + 10 * |b| := by positivity
    have h1 : 6 * a + 10 * |b| ≤ 16 := by linarith
    calc _ ≤ 2.1922794560e-52 * (6 * a + 10 * |b|) := mul_le_mul_of_nonneg_right n2 h0
      _ ≤ _ := by gcongr
  have : QEG.N.Principle.gammaQEG * (1472 / 32 + 1000) ≤ 5.2276271830e-96 * (1472 / 32 + 1000) := by gcongr
  norm_num at *
  linarith

/-- **The fast frequency floor.** On a nonzero character `|σ| ≥ 1`, with the masses `νm_j`,
`m_j ∈ {3a, b}`, `a ≥ 0`: `√(|σ| + νm_j) ≥ √(1 + ν min{0, b})`. -/
theorem fast_floor {ν a b s m : ℝ} (hν : 0 ≤ ν) (ha : 0 ≤ a) (hs : 1 ≤ s) (hm : m = 3 * a ∨ m = b) :
    √(1 + ν * min 0 b) ≤ √(s + ν * m) := by
  apply Real.sqrt_le_sqrt
  rcases hm with h | h <;> subst h
  · have : ν * min 0 b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν (min_le_left _ _)
    nlinarith
  · have : ν * min 0 m ≤ ν * m := mul_le_mul_of_nonneg_left (min_le_right _ _) hν
    linarith

/-- **The retained trace frequency** `√(3ν) = 2.56453473·10⁻²⁶` to the printed digits. -/
theorem sqrt_three_nu : 2.564534725e-26 < √(3 * QEG.N.Principle.nuQEG) ∧
    √(3 * QEG.N.Principle.nuQEG) < 2.564534735e-26 := by
  obtain ⟨n1, n2⟩ := nu_fine
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by nlinarith)
  · rw [Real.sqrt_lt' (by norm_num)]; nlinarith

/-- **The carrier prefactor from the shear bound.** With `0 ≤ x = νb₋ ≤ 5γ₄` and `s² = ω_min = √(1 − x)`,
`K = 9/s⁶ = 9/(1 − x)^{3/2}` lies in `[9, 9.0000001]`. -/
theorem K_carrier {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 5 * QEG.N.Principle.gammaQEG) :
    9 ≤ 9 / (√(√(1 - x))) ^ 6 ∧ 9 / (√(√(1 - x))) ^ 6 ≤ 9.0000001 := by
  obtain ⟨-, g2⟩ := gamma_fine
  have hy : 1 - 1e-90 ≤ 1 - x := by linarith
  have hy1 : 1 - x ≤ 1 := by linarith
  have up : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ≤ √y ∧ √y ≤ 1 := fun y h0 h1 =>
    ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_one.mpr h1⟩
  obtain ⟨a1, a2⟩ := up (1 - x) (by linarith) hy1
  obtain ⟨b1, b2⟩ := up (√(1 - x)) (Real.sqrt_nonneg _) a2
  exact K_window (by linarith) b2

end QEG.PaperVN.WindowDigits
