module

public import QEG.PaperVN.TwoStepN
public import QEG.PaperVN.WindowDigitsN

/-!
# The two-step first-order nonlinear domain (Paper V, Supplement, Prop. S1.36)

With the tadpoles `A_τ(μ) = 3Θ + 18v_τ = 27v_τ + 15κv_S`, `A_S(μ) = κΘ + 2κ²v_S = 3κv_τ + 7κ²v_S` of Thm S1.29
(`v = 𝔳(μ)`), the one-step mass map is `μ ↦ μ⁽¹⁾ = 4(μ + γ₄A(μ))`. Then:

* `two_step_masses`: `μ⁽²⁾ = 16μ + 16γ₄A(μ) + 4γ₄A(4μ) + R` with `|R| ≤ C(κ)γ₄²` (the Lipschitz bound `0.2` of `𝔳`);
* `trace_exceeds`: the trace component of `μ⁽¹⁾` exceeds `4μ_τ`;
* `window_monotone`: the window bound `B_N = K(x)·B_N|_{K=1}` depends on the step only through the shear floor
  `x = −min(0, μ_S)`, with `K(x) = 9/(1 − x)^{3/2}`; for `0 ≤ x₀, x₁ ≤ 5γ₄` it changes by at most
  `315γ₄·√(N+1)·6.64·10⁻⁴⁶ ≤ 10⁵·√(N+1)·γ₄^{3/2}`, i.e. `B_N^{(1)} = B_N^{(0)} + O_N(γ₄^{3/2})`.
-/

@[expose] public section

namespace QEG.PaperVN.TwoStepNonlin

open QEG.N.Gravity.CanonicalStep

/-- the trace tadpole -/
noncomputable def tadT (κ μτ μS : ℝ) : ℝ := 27 * fastVar μτ + 15 * κ * fastVar μS
/-- the shear tadpole -/
noncomputable def tadS (κ μτ μS : ℝ) : ℝ := 3 * κ * fastVar μτ + 7 * κ ^ 2 * fastVar μS

theorem tadT_eq (κ μτ μS : ℝ) :
    tadT κ μτ μS = 3 * (3 * fastVar μτ + 5 * κ * fastVar μS) + 18 * fastVar μτ := by unfold tadT; ring
theorem tadS_eq (κ μτ μS : ℝ) :
    tadS κ μτ μS = κ * (3 * fastVar μτ + 5 * κ * fastVar μS) + 2 * κ ^ 2 * fastVar μS := by unfold tadS; ring

theorem var_bounds {μ : ℝ} (hμ : -(1 / 4) ≤ μ) : 0 ≤ fastVar μ ∧ fastVar μ ≤ 0.396 :=
  ⟨QEG.PaperVN.PoleCells.fastVar_nonneg μ, QEG.UnifN.fastVar_quarter hμ⟩

/-- **The two-step mass map through first order** (eq. `qeguvtwostepmassmap`). -/
theorem two_step_masses {κ γ μτ μS : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (hτ : -(1 / 16) ≤ μτ) (hS : -(1 / 16) ≤ μS) :
    let μτ1 := 4 * (μτ + γ * tadT κ μτ μS)
    let μS1 := 4 * (μS + γ * tadS κ μτ μS)
    let μτ2 := 4 * (μτ1 + γ * tadT κ μτ1 μS1)
    let μS2 := 4 * (μS1 + γ * tadS κ μτ1 μS1)
    |μτ2 - (16 * μτ + 16 * γ * tadT κ μτ μS + 4 * γ * tadT κ (4 * μτ) (4 * μS))| ≤
        γ ^ 2 * (0.8 * (27 * (4 * 0.396 * (27 + 15 * κ)) + 15 * κ * (4 * 0.396 * (3 * κ + 7 * κ ^ 2)))) ∧
      |μS2 - (16 * μS + 16 * γ * tadS κ μτ μS + 4 * γ * tadS κ (4 * μτ) (4 * μS))| ≤
        γ ^ 2 * (0.8 * (3 * κ * (4 * 0.396 * (27 + 15 * κ)) + 7 * κ ^ 2 * (4 * 0.396 * (3 * κ + 7 * κ ^ 2)))) := by
  intro μτ1 μS1 μτ2 μS2
  obtain ⟨vt0, vt1⟩ := var_bounds (show -(1 / 4) ≤ μτ by linarith)
  obtain ⟨vs0, vs1⟩ := var_bounds (show -(1 / 4) ≤ μS by linarith)
  have hAT0 : 0 ≤ tadT κ μτ μS := by unfold tadT; positivity
  have hAS0 : 0 ≤ tadS κ μτ μS := by unfold tadS; positivity
  have hAT1 : tadT κ μτ μS ≤ 0.396 * (27 + 15 * κ) := by unfold tadT; nlinarith
  have hAS1 : tadS κ μτ μS ≤ 0.396 * (3 * κ + 7 * κ ^ 2) := by unfold tadS; nlinarith
  -- the displacement of the second argument
  have dτ : |μτ1 - 4 * μτ| ≤ 4 * γ * (0.396 * (27 + 15 * κ)) := by
    rw [show μτ1 - 4 * μτ = 4 * γ * tadT κ μτ μS by simp only [μτ1]; ring, abs_of_nonneg (by positivity)]
    gcongr
  have dS : |μS1 - 4 * μS| ≤ 4 * γ * (0.396 * (3 * κ + 7 * κ ^ 2)) := by
    rw [show μS1 - 4 * μS = 4 * γ * tadS κ μτ μS by simp only [μS1]; ring, abs_of_nonneg (by positivity)]
    gcongr
  have h4τ : -(1 / 4) ≤ 4 * μτ := by linarith
  have h4S : -(1 / 4) ≤ 4 * μS := by linarith
  have h1τ : -(1 / 4) ≤ μτ1 := by simp only [μτ1]; nlinarith
  have h1S : -(1 / 4) ≤ μS1 := by simp only [μS1]; nlinarith
  have lτ := QEG.UnifN.fastVar_lip h1τ h4τ
  have lS := QEG.UnifN.fastVar_lip h1S h4S
  have eT : μτ2 - (16 * μτ + 16 * γ * tadT κ μτ μS + 4 * γ * tadT κ (4 * μτ) (4 * μS)) =
      4 * γ * (27 * (fastVar μτ1 - fastVar (4 * μτ)) + 15 * κ * (fastVar μS1 - fastVar (4 * μS))) := by
    simp only [μτ2, μτ1, tadT]; ring
  have eS : μS2 - (16 * μS + 16 * γ * tadS κ μτ μS + 4 * γ * tadS κ (4 * μτ) (4 * μS)) =
      4 * γ * (3 * κ * (fastVar μτ1 - fastVar (4 * μτ)) + 7 * κ ^ 2 * (fastVar μS1 - fastVar (4 * μS))) := by
    simp only [μS2, μS1, μτ1, tadS]; ring
  have k1 : |fastVar μτ1 - fastVar (4 * μτ)| ≤ 0.2 * (4 * γ * (0.396 * (27 + 15 * κ))) :=
    lτ.trans (by gcongr)
  have k2 : |fastVar μS1 - fastVar (4 * μS)| ≤ 0.2 * (4 * γ * (0.396 * (3 * κ + 7 * κ ^ 2))) :=
    lS.trans (by gcongr)
  constructor
  · rw [eT, abs_mul, abs_of_nonneg (by positivity)]
    have t := abs_add_le (27 * (fastVar μτ1 - fastVar (4 * μτ))) (15 * κ * (fastVar μS1 - fastVar (4 * μS)))
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 27), abs_of_nonneg (by positivity : 0 ≤ 15 * κ)] at t
    have t2 : 27 * |fastVar μτ1 - fastVar (4 * μτ)| + 15 * κ * |fastVar μS1 - fastVar (4 * μS)| ≤
        27 * (0.2 * (4 * γ * (0.396 * (27 + 15 * κ)))) + 15 * κ * (0.2 * (4 * γ * (0.396 * (3 * κ + 7 * κ ^ 2)))) := by
      gcongr
    calc 4 * γ * |27 * (fastVar μτ1 - fastVar (4 * μτ)) + 15 * κ * (fastVar μS1 - fastVar (4 * μS))|
        ≤ 4 * γ * (27 * (0.2 * (4 * γ * (0.396 * (27 + 15 * κ)))) +
          15 * κ * (0.2 * (4 * γ * (0.396 * (3 * κ + 7 * κ ^ 2))))) := by gcongr; linarith
      _ = _ := by ring
  · rw [eS, abs_mul, abs_of_nonneg (by positivity)]
    have t := abs_add_le (3 * κ * (fastVar μτ1 - fastVar (4 * μτ))) (7 * κ ^ 2 * (fastVar μS1 - fastVar (4 * μS)))
    have a1 : |3 * κ * (fastVar μτ1 - fastVar (4 * μτ))| = 3 * κ * |fastVar μτ1 - fastVar (4 * μτ)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * κ)]
    have a2 : |7 * κ ^ 2 * (fastVar μS1 - fastVar (4 * μS))| = 7 * κ ^ 2 * |fastVar μS1 - fastVar (4 * μS)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 7 * κ ^ 2)]
    rw [a1, a2] at t
    have t2 : 3 * κ * |fastVar μτ1 - fastVar (4 * μτ)| + 7 * κ ^ 2 * |fastVar μS1 - fastVar (4 * μS)| ≤
        3 * κ * (0.2 * (4 * γ * (0.396 * (27 + 15 * κ)))) +
          7 * κ ^ 2 * (0.2 * (4 * γ * (0.396 * (3 * κ + 7 * κ ^ 2)))) := by
      gcongr
    calc 4 * γ * |3 * κ * (fastVar μτ1 - fastVar (4 * μτ)) + 7 * κ ^ 2 * (fastVar μS1 - fastVar (4 * μS))|
        ≤ 4 * γ * (3 * κ * (0.2 * (4 * γ * (0.396 * (27 + 15 * κ)))) +
          7 * κ ^ 2 * (0.2 * (4 * γ * (0.396 * (3 * κ + 7 * κ ^ 2))))) := by gcongr; linarith
      _ = _ := by ring

/-- **The trace component of `μ⁽¹⁾` exceeds `4μ_τ`**: the fast variances are positive. -/
theorem trace_exceeds {κ γ μτ μS : ℝ} (hκ : 0 ≤ κ) (hγ : 0 < γ) (hτ : -1 < μτ) (hS : -1 < μS) :
    4 * μτ < 4 * (μτ + γ * tadT κ μτ μS) := by
  have h1 := fastVar_pos hτ
  have h2 : 0 ≤ fastVar μS := (fastVar_pos hS).le
  have : 0 < tadT κ μτ μS := by unfold tadT; positivity
  nlinarith

/-- the prefactor of the window bound at the shear floor `x` -/
noncomputable def Kf (x : ℝ) : ℝ := 9 / (Real.sqrt (Real.sqrt (1 - x))) ^ 6

theorem Kf_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1e-90) : 9 ≤ Kf x ∧ Kf x ≤ 9 + 63 * x := by
  unfold Kf
  have hy0 : 0 ≤ 1 - x := by linarith
  have hy1 : 1 - x ≤ 1 := by linarith
  have up : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ≤ Real.sqrt y ∧ Real.sqrt y ≤ 1 := fun y h0 h1 =>
    ⟨Real.le_sqrt_of_sq_le (by nlinarith), Real.sqrt_le_one.mpr h1 |>.trans le_rfl⟩
  obtain ⟨a1, a2⟩ := up (1 - x) hy0 hy1
  obtain ⟨b1, b2⟩ := up (Real.sqrt (1 - x)) (Real.sqrt_nonneg _) a2
  set s := Real.sqrt (Real.sqrt (1 - x))
  have hs1 : 1 - x ≤ s := a1.trans b1
  have hs0 : 0 < s := by linarith
  have hp : s ^ 6 ≤ 1 := pow_le_one₀ hs0.le b2
  have hq : 1 - 6 * x ≤ s ^ 6 := by
    have h6 := pow_le_pow_left₀ hy0 hs1 6
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -x by linarith) 6
    push_cast at hb
    linarith [show (1 + -x) = 1 - x by ring, hb, h6]
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_iff₀ (by positivity)]
    have hk : (9 + 63 * x) * (1 - 6 * x) ≤ (9 + 63 * x) * s ^ 6 := mul_le_mul_of_nonneg_left hq (by positivity)
    nlinarith

/-- **Window monotonicity** (eq. `qeguvwindowmonotonicity`): the window bound depends on the step only through the
shear floor; for `0 ≤ x₀, x₁ ≤ 5γ₄` it changes by at most `10⁵·√(N+1)·γ₄^{3/2}`. -/
theorem window_monotone {γ N x₀ x₁ : ℝ} (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96) (hN : 0 ≤ N)
    (h0 : 0 ≤ x₀) (h0' : x₀ ≤ 5 * γ) (h1 : 0 ≤ x₁) (h1' : x₁ ≤ 5 * γ) :
    |QEG.PaperVN.WindowMargin.BNcar (Kf x₁) γ N - QEG.PaperVN.WindowMargin.BNcar (Kf x₀) γ N| ≤
      1e5 * Real.sqrt (N + 1) * (γ * Real.sqrt γ) := by
  have lin : ∀ K, QEG.PaperVN.WindowMargin.BNcar K γ N = K * QEG.PaperVN.WindowMargin.BNcar 1 γ N := by
    intro K; unfold QEG.PaperVN.WindowMargin.BNcar QEG.N.Gravity.Mixing.BN; ring
  have hB1 := ((QEG.PaperVN.WindowMargin.window_margin γ 1 hγ1 hγ2 (by norm_num) (by norm_num)).2.2.2)
  have hsc : QEG.PaperVN.WindowMargin.BNcar 1 γ N ≤ Real.sqrt (N + 1) * 6.64e-46 := by
    -- the scaling in `N` of `window_margin`
    have h := QEG.PaperVN.WindowMargin.BN_scale (K := 1) (Y2 := (1 / 2) * Real.sqrt (42 * 44))
      (Y3 := Real.sqrt (42 * 44 * 46 / 8)) (Y4 := (1 / 4) * Real.sqrt (42 * 44 * 46 * 48))
      (c := 1) (nN := 64) (g := γ) (t := N + 1) (by norm_num) (by positivity) (by positivity)
      (by positivity) one_pos (by norm_num) (by linarith) (by linarith)
    have h0 := (QEG.PaperVN.WindowMargin.window_margin γ 1 hγ1 hγ2 (by norm_num) (by norm_num)).1
    unfold QEG.PaperVN.WindowMargin.BNcar at h0 ⊢
    calc _ ≤ _ := h
      _ ≤ Real.sqrt (N + 1) * 6.64e-46 := by gcongr; simpa using h0
  have hB0 : 0 ≤ QEG.PaperVN.WindowMargin.BNcar 1 γ N := by
    have hγ0 : 0 ≤ γ := by linarith
    unfold QEG.PaperVN.WindowMargin.BNcar QEG.N.Gravity.Mixing.BN QEG.N.Gravity.Mixing.U2; positivity
  obtain ⟨k0, k0'⟩ := Kf_bounds h0 (by linarith)
  obtain ⟨k1, k1'⟩ := Kf_bounds h1 (by linarith)
  have hK : |Kf x₁ - Kf x₀| ≤ 315 * γ := by
    have e1 : 63 * x₁ ≤ 315 * γ := by linarith
    have e0 : 63 * x₀ ≤ 315 * γ := by linarith
    rw [abs_le]; constructor <;> linarith
  have hsg : (2.28e-48 : ℝ) ≤ Real.sqrt γ := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [lin (Kf x₁), lin (Kf x₀), ← sub_mul, abs_mul, abs_of_nonneg hB0]
  have hN1 : 0 ≤ Real.sqrt (N + 1) := Real.sqrt_nonneg _
  calc |Kf x₁ - Kf x₀| * QEG.PaperVN.WindowMargin.BNcar 1 γ N ≤ (315 * γ) * (Real.sqrt (N + 1) * 6.64e-46) :=
        mul_le_mul hK hsc hB0 (by positivity)
    _ ≤ 1e5 * Real.sqrt (N + 1) * (γ * Real.sqrt γ) := by
        have hγ0 : 0 ≤ γ := by linarith
        have : 315 * 6.64e-46 ≤ 1e5 * Real.sqrt γ := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hγ0 hN1)]

end QEG.PaperVN.TwoStepNonlin
