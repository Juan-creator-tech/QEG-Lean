module

public import QEG.PaperV.HigherOrder
public import QEG.Unification.Chain.QGPoleOrbit

/-!
# The higher-order parts of the cell flow, cell by cell (Paper V, Supplement, proof of Prop. «Pole conditions fix the
cell quadratic coefficients», step «Higher-order parts»)

Transcription of the text's estimate. In each of the eight cells the fast spatial components `y_c` enter the
derivatives of the cell quartic through `|A_c| ≤ 9|y_c|³` (first derivative), `|B_c| ≤ (27/2)|y_c|²` (second) and
`C_c ≤ 9|y_c|⁴` (the quartic at `X = 0`); the retained coordinate enters with weight `2^{-3/2}`. With the Gaussian cell
moments `⟨|y_c|^{2k}⟩ = 6·8⋯(4+2k) 𝔳^k` (Isserlis, cited) and `𝔳 ≤ 0.396` on the flow domain (`fastVar_quarter`):
* `H1_sq_le`, `H2_sq_le`, `V0_sq_le`: `‖H′Ω₀‖² ≤ 648γ²M₆`, `‖H″Ω₀‖² ≤ 729γ²M₄`, `‖VΩ₀‖² ≤ 324γ²M₈`;
* `remainder_cells`: from the second-order estimate of a gapped nondegenerate ground state (cited),
  `|r| ≤ γ(10368 M₆ + 3888 √(M₄M₈))/Δ`;
* `remainder_flow_domain`: with `𝔳 ≤ 0.396`, the fast gap `Δ ≥ 0.86` and `γ ≤ 5.228·10⁻⁹⁶`, `|r| < 3.1·10⁻⁹⁰`.
-/

@[expose] public section

namespace QEG.Unification.Chain

open MeasureTheory Matrix QEG.PaperV.FastSector QEG.PaperV.Partials

/-- the squared norm of the fast components of a cell -/
def cellSq (v : Fin 6 → ℝ) : ℝ := v ⬝ᵥ v

theorem cellSq_nonneg (v : Fin 6 → ℝ) : 0 ≤ cellSq v := dot_self_nonneg v

/-- **Pointwise envelope of the first derivative, cell by cell**: `H₁² ≤ 81γ² Σ_c |y_c|⁶`. -/
theorem H1_sq_pt (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (y : Fin 8 → Fin 6 → ℝ) : H1 κ γ e y ^ 2 ≤ 81 * γ ^ 2 * ∑ c, cellSq (y c) ^ 3 := by
  unfold H1
  set A : Fin 8 → ℝ := fun c => (y c ⬝ᵥ (weightC κ *ᵥ y c)) * (e ⬝ᵥ (weightC κ *ᵥ y c))
  have hA : ∀ c, A c ^ 2 ≤ 81 * cellSq (y c) ^ 3 := by
    intro c
    have h1 := weightC_diag κ h0 h3 (y c)
    have h2 := weightC_cs κ h0 h3 e (y c)
    rw [he, mul_one] at h2
    have hn := cellSq_nonneg (y c)
    unfold cellSq at hn ⊢
    have hq : (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ (3 * (y c ⬝ᵥ y c)) ^ 2 := pow_le_pow_left₀ h1.1 h1.2 2
    show ((y c ⬝ᵥ (weightC κ *ᵥ y c)) * (e ⬝ᵥ (weightC κ *ᵥ y c))) ^ 2 ≤ _
    rw [mul_pow]
    calc (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 * (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2
        ≤ (3 * (y c ⬝ᵥ y c)) ^ 2 * (9 * (y c ⬝ᵥ y c)) :=
          mul_le_mul hq h2 (sq_nonneg _) (sq_nonneg _)
      _ = 81 * (y c ⬝ᵥ y c) ^ 3 := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := A)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  rw [mul_pow, div_pow, h8]
  have hs : ∑ c, A c ^ 2 ≤ 81 * ∑ c, cellSq (y c) ^ 3 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hA c
  have hg := sq_nonneg γ
  calc γ ^ 2 / 8 * (∑ c, A c) ^ 2 ≤ γ ^ 2 / 8 * (8 * ∑ c, A c ^ 2) := by gcongr; exact_mod_cast hcs
    _ = γ ^ 2 * ∑ c, A c ^ 2 := by ring
    _ ≤ γ ^ 2 * (81 * ∑ c, cellSq (y c) ^ 3) := by gcongr
    _ = _ := by ring

/-- **Pointwise envelope of the second derivative**: `H₂² ≤ (729/8)γ² Σ_c |y_c|⁴`. -/
theorem H2_sq_pt (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (y : Fin 8 → Fin 6 → ℝ) : H2 κ γ e y ^ 2 ≤ 729 / 8 * γ ^ 2 * ∑ c, cellSq (y c) ^ 2 := by
  unfold H2
  set B : Fin 8 → ℝ := fun c => (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
    (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2
  have he3 := weightC_diag κ h0 h3 e
  rw [he] at he3
  have hB : ∀ c, B c ^ 2 ≤ (27 / 2) ^ 2 * cellSq (y c) ^ 2 := by
    intro c
    have h1 := weightC_diag κ h0 h3 (y c)
    have h2 := weightC_cs κ h0 h3 e (y c)
    rw [he] at h2
    have hn : 0 ≤ B c := by
      show 0 ≤ (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 + (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2
      have := mul_nonneg he3.1 h1.1; positivity
    have hle : B c ≤ 27 / 2 * cellSq (y c) := by
      show (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 + (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2 ≤ _
      unfold cellSq
      nlinarith [mul_le_mul he3.2 h1.2 h1.1 (by norm_num)]
    calc B c ^ 2 ≤ (27 / 2 * cellSq (y c)) ^ 2 := pow_le_pow_left₀ hn hle 2
      _ = _ := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := B)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hs : ∑ c, B c ^ 2 ≤ (27 / 2) ^ 2 * ∑ c, cellSq (y c) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hB c
  have hg := sq_nonneg γ
  rw [mul_pow, div_pow]
  calc γ ^ 2 / 4 ^ 2 * (∑ c, B c) ^ 2 ≤ γ ^ 2 / 4 ^ 2 * (8 * ∑ c, B c ^ 2) := by gcongr; exact_mod_cast hcs
    _ ≤ γ ^ 2 / 4 ^ 2 * (8 * ((27 / 2) ^ 2 * ∑ c, cellSq (y c) ^ 2)) := by gcongr
    _ = _ := by ring

/-- **Pointwise envelope of the quartic at `X = 0`**: `V₀² ≤ (81/2)γ² Σ_c |y_c|⁸`. -/
theorem V0_sq_pt (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (y : Fin 8 → Fin 6 → ℝ) :
    V0 κ γ y ^ 2 ≤ 81 / 2 * γ ^ 2 * ∑ c, cellSq (y c) ^ 4 := by
  unfold V0
  set C : Fin 8 → ℝ := fun c => (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2
  have hC : ∀ c, C c ^ 2 ≤ 81 * cellSq (y c) ^ 4 := by
    intro c
    have h1 := weightC_diag κ h0 h3 (y c)
    have hq : (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ (3 * cellSq (y c)) ^ 2 := pow_le_pow_left₀ h1.1 h1.2 2
    calc C c ^ 2 ≤ ((3 * cellSq (y c)) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hq 2
      _ = _ := by ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := C)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hs : ∑ c, C c ^ 2 ≤ 81 * ∑ c, cellSq (y c) ^ 4 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hC c
  have hg := sq_nonneg γ
  rw [mul_pow, div_pow]
  calc γ ^ 2 / 4 ^ 2 * (∑ c, C c) ^ 2 ≤ γ ^ 2 / 4 ^ 2 * (8 * ∑ c, C c ^ 2) := by gcongr; exact_mod_cast hcs
    _ ≤ γ ^ 2 / 4 ^ 2 * (8 * (81 * ∑ c, cellSq (y c) ^ 4)) := by gcongr
    _ = _ := by ring

/-- the integral of a pointwise-dominated nonnegative function by an integrable sum of cell moments -/
theorem integral_le_cells {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (g : Ω → Fin 8 → ℝ) (hF : ∀ ω, F ω ≤ K * ∑ c, g ω c) (hF0 : ∀ ω, 0 ≤ F ω)
    (hg : ∀ c, Integrable (fun ω => g ω c) P) (M : ℝ) (hM : ∀ c, ∫ ω, g ω c ∂P ≤ M) :
    ∫ ω, F ω ∂P ≤ 8 * K * M := by
  have hint : Integrable (fun ω => K * ∑ c, g ω c) P := (integrable_finsetSum _ fun c _ => hg c).const_mul K
  calc ∫ ω, F ω ∂P ≤ ∫ ω, K * ∑ c, g ω c ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) hint (Filter.Eventually.of_forall hF)
    _ = K * ∑ c, ∫ ω, g ω c ∂P := by rw [integral_const_mul, integral_finsetSum _ fun c _ => hg c]
    _ ≤ K * ∑ _c : Fin 8, M := by gcongr with c; exact hM c
    _ = 8 * K * M := by simp; ring

/-- **The higher-order part, cell by cell** (Paper V, step «Higher-order parts»): with the second-order estimate of a
gapped nondegenerate ground state (cited) and per-cell moments `⟨|y_c|^{2k}⟩ ≤ M_{2k}`,
`|r| ≤ γ(10368 M₆ + 3888 √(M₄ M₈))/Δ`. -/
theorem remainder_cells {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (y : Ω → Fin 8 → Fin 6 → ℝ)
    (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 < γ) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (M₄ M₆ M₈ : ℝ) (h4 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 2) P)
    (h6 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 3) P) (h8 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 4) P)
    (hM4 : ∀ c, ∫ ω, cellSq (y ω c) ^ 2 ∂P ≤ M₄) (hM6 : ∀ c, ∫ ω, cellSq (y ω c) ^ 3 ∂P ≤ M₆)
    (hM8 : ∀ c, ∫ ω, cellSq (y ω c) ^ 4 ∂P ≤ M₈) (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ)
    (hpert : γ * |r| ≤ (16 * √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 +
      8 * √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P)) / Δ) :
    |r| ≤ γ * (10368 * M₆ + 3888 * √(M₄ * M₈)) / Δ := by
  have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  have i1 : ∫ ω, H1 κ γ e (y ω) ^ 2 ∂P ≤ 648 * γ ^ 2 * M₆ := by
    have := integral_le_cells P (fun ω => H1 κ γ e (y ω) ^ 2) (81 * γ ^ 2) (by positivity)
      (fun ω c => cellSq (y ω c) ^ 3) (fun ω => H1_sq_pt κ γ h0 h3 e he (y ω)) (fun ω => sq_nonneg _) h6 M₆ hM6
    linarith
  have i2 : ∫ ω, H2 κ γ e (y ω) ^ 2 ∂P ≤ 729 * γ ^ 2 * M₄ := by
    have := integral_le_cells P (fun ω => H2 κ γ e (y ω) ^ 2) (729 / 8 * γ ^ 2) (by positivity)
      (fun ω c => cellSq (y ω c) ^ 2) (fun ω => H2_sq_pt κ γ h0 h3 e he (y ω)) (fun ω => sq_nonneg _) h4 M₄ hM4
    linarith
  have i3 : ∫ ω, V0 κ γ (y ω) ^ 2 ∂P ≤ 324 * γ ^ 2 * M₈ := by
    have := integral_le_cells P (fun ω => V0 κ γ (y ω) ^ 2) (81 / 2 * γ ^ 2) (by positivity)
      (fun ω c => cellSq (y ω c) ^ 4) (fun ω => V0_sq_pt κ γ h0 h3 (y ω)) (fun ω => sq_nonneg _) h8 M₈ hM8
    linarith
  have p1 : 0 ≤ ∫ ω, H1 κ γ e (y ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
  have s1 : √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 ≤ 648 * γ ^ 2 * M₆ := by rw [Real.sq_sqrt p1]; exact i1
  have s23 : √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P) ≤ 486 * γ ^ 2 * √(M₄ * M₈) := by
    rw [← Real.sqrt_mul (integral_nonneg fun ω => sq_nonneg _)]
    calc √((∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * ∫ ω, V0 κ γ (y ω) ^ 2 ∂P)
        ≤ √((729 * γ ^ 2 * M₄) * (324 * γ ^ 2 * M₈)) :=
          Real.sqrt_le_sqrt (mul_le_mul i2 i3 (integral_nonneg fun ω => sq_nonneg _)
            (le_trans (integral_nonneg fun ω => sq_nonneg _) i2))
      _ = 486 * γ ^ 2 * √(M₄ * M₈) := by
          rw [show (729 * γ ^ 2 * M₄) * (324 * γ ^ 2 * M₈) = (486 * γ ^ 2) ^ 2 * (M₄ * M₈) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have key : γ * |r| ≤ γ * (γ * (10368 * M₆ + 3888 * √(M₄ * M₈)) / Δ) := by
    refine hpert.trans ?_
    rw [div_le_iff₀ hΔ, mul_div_assoc', div_mul_cancel₀ _ hΔ.ne']
    nlinarith
  exact le_of_mul_le_mul_left key hγ

/-- **The bound on the flow domain** (Paper V: `|r_{A,n}| < 3.1·10⁻⁹⁰`): with the Gaussian cell moments
`M₄ = 48𝔳²`, `M₆ = 480𝔳³`, `M₈ = 5760𝔳⁴`, `0 ≤ 𝔳 ≤ 0.396`, a fast gap `Δ ≥ 0.86` and `γ ≤ 5.228·10⁻⁹⁶`. -/
theorem remainder_flow_domain {γ v Δ r : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (hv0 : 0 ≤ v) (hv : v ≤ 0.396)
    (hΔ : 0.86 ≤ Δ)
    (hr : |r| ≤ γ * (10368 * (480 * v ^ 3) + 3888 * √((48 * v ^ 2) * (5760 * v ^ 4))) / Δ) :
    |r| ≤ 3.1e-90 := by
  have hs : √((48 * v ^ 2) * (5760 * v ^ 4)) ≤ 526 * v ^ 3 := by
    rw [show (48 * v ^ 2) * (5760 * v ^ 4) = 276480 * (v ^ 3) ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    have : √(276480 : ℝ) ≤ 526 := by
      rw [show (526 : ℝ) = √(526 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hv3 : v ^ 3 ≤ 0.0621 := by
    have := pow_le_pow_left₀ hv0 hv 3; norm_num at this ⊢; linarith
  have hΔ0 : 0 < Δ := by linarith
  have hnum : 10368 * (480 * v ^ 3) + 3888 * √((48 * v ^ 2) * (5760 * v ^ 4)) ≤ 437000 := by
    nlinarith [pow_nonneg hv0 3]
  refine hr.trans ?_
  rw [div_le_iff₀ hΔ0]
  have h1 : γ * (10368 * (480 * v ^ 3) + 3888 * √((48 * v ^ 2) * (5760 * v ^ 4))) ≤ 5.228e-96 * 437000 :=
    mul_le_mul hγ1 hnum (by positivity) (by norm_num)
  nlinarith

/-- **The fast gap on the flow domain**: the least fast frequency `√(1 + μ)` is at least `0.86` for `μ ≥ −1/4`. -/
theorem flow_gap {μ : ℝ} (hμ : -(1 / 4) ≤ μ) : 0.86 ≤ Real.sqrt (1 + μ) := by
  rw [show (0.86 : ℝ) = Real.sqrt (0.86 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num; linarith)

/-- **The higher-order part on the flow domain, from its sources** (Paper V, step «Higher-order parts»): at the least
mass `m ≥ −1/4` of the block, with fast variances at most `𝔳(m)`, the Gaussian cell moments (Isserlis, cited) and the
second-order estimate (cited) with `Δ₂ = 1`, which applies because the fast gap `√(1+m) ≥ 0.86` is at least `Δ₂/2`
(`flow_gap`), give `|r| ≤ 3.1·10⁻⁹⁰`. -/
theorem remainder_bd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (y : Ω → Fin 8 → Fin 6 → ℝ)
    (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {m v : ℝ} (hm : -(1 / 4) ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ QEG.Gravity.CanonicalStep.fastVar m)
    (h4 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 2) P)
    (h6 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 3) P) (h8 : ∀ c, Integrable (fun ω => cellSq (y ω c) ^ 4) P)
    (hM4 : ∀ c, ∫ ω, cellSq (y ω c) ^ 2 ∂P = 48 * v ^ 2) (hM6 : ∀ c, ∫ ω, cellSq (y ω c) ^ 3 ∂P = 480 * v ^ 3)
    (hM8 : ∀ c, ∫ ω, cellSq (y ω c) ^ 4 ∂P = 5760 * v ^ 4) (r : ℝ)
    (hpert : γ * |r| ≤ (16 * √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 +
      8 * √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P)) / 1) :
    |r| ≤ 3.1e-90 := by
  have _hgap : (1 : ℝ) / 2 ≤ Real.sqrt (1 + m) := le_trans (by norm_num) (flow_gap hm)
  have hc := remainder_cells P y κ γ h0 h3 hγ e he _ _ _ h4 h6 h8 (fun c => (hM4 c).le) (fun c => (hM6 c).le)
    (fun c => (hM8 c).le) _ one_pos r hpert
  exact remainder_flow_domain hγ hγ1 hv0 (hv.trans (fastVar_quarter hm)) (by norm_num) hc

open Metric in
/-- **Cauchy's estimate along a real segment** (Paper V: «Cauchy's estimate on the disc of radius `1/8` then bounds the
mass derivatives»): if `f` is holomorphic on the closed disc of radius `R` around every point of the segment `[x, y]`
and bounded by `B` on the circles, then `‖f y − f x‖ ≤ (B/R)|y − x|`. -/
theorem cauchy_lipschitz {f : ℂ → ℂ} {R B : ℝ} (hR : 0 < R) {x y : ℂ}
    (hd : ∀ z ∈ segment ℝ x y, DiffContOnCl ℂ f (ball z R))
    (hB : ∀ z ∈ segment ℝ x y, ∀ w ∈ sphere z R, ‖f w‖ ≤ B) :
    ‖f y - f x‖ ≤ B / R * ‖y - x‖ :=
  (convex_segment x y).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt isOpen_ball (mem_ball_self hR))
    (fun z hz => Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR (hd z hz) (hB z hz))
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

end QEG.Unification.Chain
