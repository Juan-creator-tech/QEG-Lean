module

public import Mathlib
public import QEG.PaperVN.OperatorInputs

/-!
# Paper V: the higher-order parts of the coefficient maps

Supp. Prop. `prop:qeguvpoleconditions` (higher-order parts) bounds the part `r_n` of the trace and
shear coefficient maps beyond the Gaussian expectation by second-order perturbation theory of the
gapped fast ground state:

* `H1`, `H2`, `V0`, `quartic_expansion`: the first and second derivatives of the cell quartic along
  a retained direction at `X = 0`, read off the exact expansion in `X`;
* `H1_bound`, `H2_bound`, `V0_bound`: their envelopes `(9γ/√8)|y|³`, `(27γ/8)|y|²`, `(9γ/4)|y|⁴`;
* `remainder_bound`: from the second-order estimate `γ|r| ≤ (16‖H₁Ω₀‖² + 8‖H₂Ω₀‖‖V₀Ω₀‖)/Δ` and the
  fast moments, `|r| ≤ γ(162m₃² + (243/4)m₂m₄)/Δ`;
* `sCell_half`, `remainder_numeric`: at the carrier point `|r_n| ≤ 6.2·10⁸ γ ≤ 1`;
* `master_flow_carrier_final`: the RG closure with the higher-order parts derived.
-/

open Matrix MeasureTheory

@[expose] public section

namespace QEG.PaperVN.FastSector

open QEG.PaperV.Partials

/-- First derivative of the cell quartic along a retained direction `e` at `X = 0`. -/
noncomputable def H1 (κ γ : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  γ / √8 * ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) * (e ⬝ᵥ (weightC κ *ᵥ y c))

/-- Second derivative of the cell quartic along `e` at `X = 0`. -/
noncomputable def H2 (κ γ : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  γ / 4 * ∑ c, ((e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
    (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2)

/-- The cell quartic at `X = 0`. -/
noncomputable def V0 (κ γ : ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  γ / 4 * ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2

theorem weightC_symm (κ : ℝ) (v w : Fin 6 → ℝ) :
    v ⬝ᵥ (weightC κ *ᵥ w) = w ⬝ᵥ (weightC κ *ᵥ v) := by
  rw [weightC_apply, weightC_apply]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **Expansion of the cell quartic along a retained direction**: with `ξ_c = Xe/√8 + y_c`,
`(γ/4)Σ_c(ξ_cᵀCξ_c)² = V₀ + X H₁ + (X²/2) H₂ + O(X³)`, so `H₁`, `H₂` are the first and second
derivatives at `X = 0` (the cubic and quartic terms are explicit). -/
theorem quartic_expansion (κ γ X : ℝ) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    γ / 4 * ∑ c : Fin 8, (((X / √8) • e + y c) ⬝ᵥ (weightC κ *ᵥ ((X / √8) • e + y c))) ^ 2 =
      V0 κ γ y + X * H1 κ γ e y + X ^ 2 / 2 * H2 κ γ e y +
        X ^ 3 * (γ / 4 * ∑ c, 4 * ((e ⬝ᵥ (weightC κ *ᵥ y c)) / √8) *
          ((e ⬝ᵥ (weightC κ *ᵥ e)) / 8)) +
        X ^ 4 * (γ / 4 * ∑ _c : Fin 8, ((e ⬝ᵥ (weightC κ *ᵥ e)) / 8) ^ 2) := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / √8 := ⟨_, rfl⟩
  have hs : w ^ 2 = 1 / 8 := by rw [hw, div_pow, h8]; norm_num
  have hd : ∀ a : ℝ, a / √8 = a * w := fun a => by rw [hw, mul_one_div]
  have hq : ∀ c, ((X / √8) • e + y c) ⬝ᵥ (weightC κ *ᵥ ((X / √8) • e + y c)) =
      y c ⬝ᵥ (weightC κ *ᵥ y c) + 2 * X * ((e ⬝ᵥ (weightC κ *ᵥ y c)) / √8) +
        X ^ 2 * ((e ⬝ᵥ (weightC κ *ᵥ e)) / 8) := by
    intro c
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [weightC_symm κ (y c) e]
    simp only [hd]
    linear_combination (X ^ 2 * (e ⬝ᵥ (weightC κ *ᵥ e))) * hs
  simp only [hq, H1, H2, V0]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hd]
  linear_combination (γ * X ^ 2 * (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2) * hs

theorem sum_pow32_le (a : Fin 8 → ℝ) (ha : ∀ c, 0 ≤ a c) :
    ∑ c, a c * √(a c) ≤ (∑ c, a c) * √(∑ c, a c) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (ha c)
  exact Finset.single_le_sum (f := a) (fun c _ => ha c) (Finset.mem_univ c)

theorem dir_bound (κ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (e v : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1) :
    |e ⬝ᵥ (weightC κ *ᵥ v)| ≤ 3 * √(v ⬝ᵥ v) := by
  have h := weightC_cs κ h0 h3 e v
  rw [he, mul_one] at h
  have hv := dot_self_nonneg v
  rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, show 3 * √(v ⬝ᵥ v) = √(9 * (v ⬝ᵥ v)) by
    rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h

/-- Envelope of the first derivative: `|H₁| ≤ (9γ/√8)|y|³`. -/
theorem H1_bound (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ)
    (he : e ⬝ᵥ e = 1) (y : Fin 8 → Fin 6 → ℝ) :
    |H1 κ γ e y| ≤ 9 * γ / √8 * (Ysq y * √(Ysq y)) := by
  unfold H1
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / √8)]
  have hc : ∀ c, |(y c ⬝ᵥ (weightC κ *ᵥ y c)) * (e ⬝ᵥ (weightC κ *ᵥ y c))| ≤
      9 * ((y c ⬝ᵥ y c) * √(y c ⬝ᵥ y c)) := by
    intro c
    rw [abs_mul]
    have h1 := weightC_diag κ h0 h3 (y c)
    rw [abs_of_nonneg h1.1]
    have := mul_le_mul h1.2 (dir_bound κ h0 h3 e (y c) he) (abs_nonneg _) (by
      have := dot_self_nonneg (y c); positivity)
    linarith
  have hs := Finset.abs_sum_le_sum_abs (fun c => (y c ⬝ᵥ (weightC κ *ᵥ y c)) *
    (e ⬝ᵥ (weightC κ *ᵥ y c))) Finset.univ
  have h2 : ∑ c, |(y c ⬝ᵥ (weightC κ *ᵥ y c)) * (e ⬝ᵥ (weightC κ *ᵥ y c))| ≤
      9 * (Ysq y * √(Ysq y)) := by
    refine (Finset.sum_le_sum fun c _ => hc c).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_pow32_le _ fun c => dot_self_nonneg _) (by norm_num)
  have := mul_le_mul_of_nonneg_left (hs.trans h2) (by positivity : 0 ≤ γ / √8)
  calc γ / √8 * |∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) * (e ⬝ᵥ (weightC κ *ᵥ y c))|
      ≤ γ / √8 * (9 * (Ysq y * √(Ysq y))) := this
    _ = _ := by ring

/-- Envelope of the second derivative: `|H₂| ≤ (27γ/8)|y|²`. -/
theorem H2_bound (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ)
    (he : e ⬝ᵥ e = 1) (y : Fin 8 → Fin 6 → ℝ) :
    |H2 κ γ e y| ≤ 27 * γ / 8 * Ysq y := by
  unfold H2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / 4)]
  have he3 := weightC_diag κ h0 h3 e
  rw [he] at he3
  have hc : ∀ c, |(e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
      (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2| ≤ 27 / 2 * (y c ⬝ᵥ y c) := by
    intro c
    have h1 := weightC_diag κ h0 h3 (y c)
    have h2 := weightC_cs κ h0 h3 e (y c)
    rw [he] at h2
    have hn : 0 ≤ (e ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 +
        (e ⬝ᵥ (weightC κ *ᵥ e)) * (y c ⬝ᵥ (weightC κ *ᵥ y c)) / 2 := by
      have := mul_nonneg he3.1 h1.1; positivity
    rw [abs_of_nonneg hn]
    nlinarith [mul_le_mul he3.2 h1.2 h1.1 (by norm_num)]
  have := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun c _ => hc c)
  rw [← Finset.mul_sum] at this
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ γ / 4)
  unfold Ysq
  linarith

/-- Envelope of the quartic at `X = 0`: `|V₀| ≤ (9γ/4)|y|⁴`. -/
theorem V0_bound (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (y : Fin 8 → Fin 6 → ℝ) :
    |V0 κ γ y| ≤ 9 * γ / 4 * Ysq y ^ 2 := by
  unfold V0
  have hn : 0 ≤ ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  rw [abs_of_nonneg (by positivity)]
  have hc : ∀ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ 9 * ((y c ⬝ᵥ y c) * Ysq y) := by
    intro c
    have h1 := weightC_diag κ h0 h3 (y c)
    have hq : y c ⬝ᵥ y c ≤ Ysq y := Finset.single_le_sum (f := fun c => y c ⬝ᵥ y c)
      (fun c _ => dot_self_nonneg _) (Finset.mem_univ c)
    have hp := dot_self_nonneg (y c)
    have hsq : (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 ≤ (3 * (y c ⬝ᵥ y c)) ^ 2 :=
      pow_le_pow_left₀ h1.1 h1.2 2
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 9 * (y c ⬝ᵥ y c))
    nlinarith
  have := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hc c
  rw [← Finset.mul_sum, ← Finset.sum_mul] at this
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ γ / 4)
  unfold Ysq at this ⊢
  nlinarith

/-- `‖F‖_{L²} ≤ ‖G‖_{L²}` under a pointwise bound `|F| ≤ G` with `G²` integrable. -/
theorem L2_le_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℝ}
    (hFG : ∀ a, |F a| ≤ G a) (hG : Integrable (fun a => G a ^ 2) μ) :
    √(∫ a, F a ^ 2 ∂μ) ≤ √(∫ a, G a ^ 2 ∂μ) := by
  apply Real.sqrt_le_sqrt
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun a => sq_nonneg _) hG
    (Filter.Eventually.of_forall fun a => ?_)
  show F a ^ 2 ≤ G a ^ 2
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hFG a) 2

/-- **The higher-order part of the coefficient map** (Supp. Prop. `prop:qeguvpoleconditions`,
higher-order parts): with the second-order estimate of a nondegenerate gapped ground state
`γ|r| ≤ (16‖H₁Ω₀‖² + 8‖H₂Ω₀‖‖V₀Ω₀‖)/Δ` and the fast moments `m_k ≥ ‖|y|^k‖`,
`|r| ≤ γ(162 m₃² + (243/4) m₂m₄)/Δ`. -/
theorem remainder_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (y : Ω → Fin 8 → Fin 6 → ℝ) (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 < γ)
    (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (hY2 : Integrable (fun ω => Ysq (y ω) ^ 2) P) (hY3 : Integrable (fun ω => Ysq (y ω) ^ 3) P)
    (hY4 : Integrable (fun ω => Ysq (y ω) ^ 4) P) (Δ m2 m3 m4 : ℝ) (hΔ : 0 < Δ)
    (hm2 : √(∫ ω, Ysq (y ω) ^ 2 ∂P) ≤ m2) (hm3 : √(∫ ω, Ysq (y ω) ^ 3 ∂P) ≤ m3)
    (hm4 : √(∫ ω, Ysq (y ω) ^ 4 ∂P) ≤ m4) (r : ℝ)
    (hpert : γ * |r| ≤ (16 * √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 +
      8 * √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P)) / Δ) :
    |r| ≤ γ * (162 * m3 ^ 2 + 243 / 4 * (m2 * m4)) / Δ := by
  have h8 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hY : ∀ ω, 0 ≤ Ysq (y ω) := fun ω => Ysq_nonneg _
  -- the three vacuum vectors
  have e1 : √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ≤ 9 * γ / √8 * √(∫ ω, Ysq (y ω) ^ 3 ∂P) := by
    have hG : Integrable (fun ω => (9 * γ / √8 * (Ysq (y ω) * √(Ysq (y ω)))) ^ 2) P := by
      have : (fun ω => (9 * γ / √8 * (Ysq (y ω) * √(Ysq (y ω)))) ^ 2) =
          fun ω => (9 * γ / √8) ^ 2 * Ysq (y ω) ^ 3 := by
        funext ω; rw [mul_pow, mul_pow, Real.sq_sqrt (hY ω)]; ring
      rw [this]; exact hY3.const_mul _
    refine (L2_le_of_abs_le (fun ω => H1_bound κ γ h0 h3 hγ.le e he (y ω)) hG).trans (le_of_eq ?_)
    have : (fun ω => (9 * γ / √8 * (Ysq (y ω) * √(Ysq (y ω)))) ^ 2) =
        fun ω => (9 * γ / √8) ^ 2 * Ysq (y ω) ^ 3 := by
      funext ω; rw [mul_pow, mul_pow, Real.sq_sqrt (hY ω)]; ring
    rw [this, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have e2 : √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) ≤ 27 * γ / 8 * √(∫ ω, Ysq (y ω) ^ 2 ∂P) := by
    have hG : Integrable (fun ω => (27 * γ / 8 * Ysq (y ω)) ^ 2) P := by
      simp_rw [mul_pow]; exact hY2.const_mul _
    refine (L2_le_of_abs_le (fun ω => H2_bound κ γ h0 h3 hγ.le e he (y ω)) hG).trans (le_of_eq ?_)
    simp_rw [mul_pow]
    rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have e3 : √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P) ≤ 9 * γ / 4 * √(∫ ω, Ysq (y ω) ^ 4 ∂P) := by
    have hG : Integrable (fun ω => (9 * γ / 4 * Ysq (y ω) ^ 2) ^ 2) P := by
      have : (fun ω => (9 * γ / 4 * Ysq (y ω) ^ 2) ^ 2) = fun ω => (9 * γ / 4) ^ 2 * Ysq (y ω) ^ 4 := by
        funext ω; ring
      rw [this]; exact hY4.const_mul _
    refine (L2_le_of_abs_le (fun ω => V0_bound κ γ h0 h3 hγ.le (y ω)) hG).trans (le_of_eq ?_)
    have : (fun ω => (9 * γ / 4 * Ysq (y ω) ^ 2) ^ 2) = fun ω => (9 * γ / 4) ^ 2 * Ysq (y ω) ^ 4 := by
      funext ω; ring
    rw [this, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have p1 := Real.sqrt_nonneg (∫ ω, H1 κ γ e (y ω) ^ 2 ∂P)
  have p2 := Real.sqrt_nonneg (∫ ω, H2 κ γ e (y ω) ^ 2 ∂P)
  have p3 := Real.sqrt_nonneg (∫ ω, V0 κ γ (y ω) ^ 2 ∂P)
  have q2 := Real.sqrt_nonneg (∫ ω, Ysq (y ω) ^ 2 ∂P)
  have q3 := Real.sqrt_nonneg (∫ ω, Ysq (y ω) ^ 3 ∂P)
  have q4 := Real.sqrt_nonneg (∫ ω, Ysq (y ω) ^ 4 ∂P)
  have f1 : √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 ≤ 81 * γ ^ 2 / 8 * m3 ^ 2 := by
    have := pow_le_pow_left₀ p1 (e1.trans (mul_le_mul_of_nonneg_left hm3 (by positivity))) 2
    rw [mul_pow, div_pow, h8] at this; linarith
  have f2 : √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P) ≤
      (27 * γ / 8 * m2) * (9 * γ / 4 * m4) :=
    mul_le_mul (e2.trans (mul_le_mul_of_nonneg_left hm2 (by positivity)))
      (e3.trans (mul_le_mul_of_nonneg_left hm4 (by positivity))) p3
      (by have := q2.trans hm2; positivity)
  have hnum : (16 * √(∫ ω, H1 κ γ e (y ω) ^ 2 ∂P) ^ 2 +
      8 * √(∫ ω, H2 κ γ e (y ω) ^ 2 ∂P) * √(∫ ω, V0 κ γ (y ω) ^ 2 ∂P)) / Δ ≤
      γ * (γ * (162 * m3 ^ 2 + 243 / 4 * (m2 * m4)) / Δ) := by
    rw [show γ * (γ * (162 * m3 ^ 2 + 243 / 4 * (m2 * m4)) / Δ) =
      (16 * (81 * γ ^ 2 / 8 * m3 ^ 2) + 8 * ((27 * γ / 8 * m2) * (9 * γ / 4 * m4))) / Δ by ring]
    apply div_le_div_of_nonneg_right _ hΔ.le
    nlinarith
  have := hpert.trans hnum
  exact le_of_mul_le_mul_left this hγ

end QEG.PaperVN.FastSector

namespace QEG.PaperVN.FastSector

theorem sCell_half {z : ℝ} (hz : |z| ≤ 1 / 4) : 1 / 2 ≤ QEG.PaperVN.ShearCell.sCell z := by
  unfold QEG.PaperVN.ShearCell.sCell
  have hb : 1 / 16 ≤ 1 - max (-z) 0 := by
    have : max (-z) 0 ≤ 1 / 4 := max_le (by linarith [neg_abs_le z]) (by norm_num)
    linarith
  calc (1 / 2 : ℝ) = (1 / 16 : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [show (1 / 16 : ℝ) = (1 / 2) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ (1 - max (-z) 0) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) hb (by norm_num)

/-- The higher-order part at the carrier point is below one: with `s ≥ 1/2`, `Δ ≥ s²` and the
chi-square moments of the fast vacuum, `γ(162m₃² + (243/4)m₂m₄)/Δ ≤ 6.2·10⁸ γ ≤ 1`. -/
theorem remainder_numeric {t Δ γ : ℝ} (ht : 1 / 2 ≤ t) (hΔ : t ^ 2 ≤ Δ) (hγ : 0 < γ)
    (hγ1 : γ ≤ 5.228e-96) :
    γ * (162 * (√(42 * 44 * 46 / 8) / t ^ 3) ^ 2 +
      243 / 4 * ((1 / 2) * √(42 * 44) / t ^ 2 * ((1 / 4) * √(42 * 44 * 46 * 48) / t ^ 4))) / Δ ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have hΔ0 : 1 / 4 ≤ Δ := by nlinarith
  have h6 : 1 / 64 ≤ t ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) ht 6; norm_num at this ⊢; linarith
  have s1 : √(42 * 44 : ℝ) ≤ 43 := by
    rw [show (43 : ℝ) = √(43 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have s2 : √(42 * 44 * 46 * 48 : ℝ) ≤ 2020 := by
    rw [show (2020 : ℝ) = √(2020 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have s3 : (√(42 * 44 * 46 / 8 : ℝ)) ^ 2 = 10626 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hb : 162 * (√(42 * 44 * 46 / 8) / t ^ 3) ^ 2 +
      243 / 4 * ((1 / 2) * √(42 * 44) / t ^ 2 * ((1 / 4) * √(42 * 44 * 46 * 48) / t ^ 4)) ≤
      2400000 / t ^ 6 := by
    rw [div_pow, s3, show (t ^ 3) ^ 2 = t ^ 6 by ring]
    have e : (1 / 2) * √(42 * 44) / t ^ 2 * ((1 / 4) * √(42 * 44 * 46 * 48) / t ^ 4) =
        √(42 * 44) * √(42 * 44 * 46 * 48) / 8 / t ^ 6 := by field_simp; ring
    rw [e]
    have hp : √(42 * 44 : ℝ) * √(42 * 44 * 46 * 48) ≤ 43 * 2020 :=
      mul_le_mul s1 s2 (Real.sqrt_nonneg _) (by norm_num)
    have : 162 * (10626 / t ^ 6) + 243 / 4 * (√(42 * 44) * √(42 * 44 * 46 * 48) / 8 / t ^ 6) =
        (162 * 10626 + 243 / 4 * (√(42 * 44) * √(42 * 44 * 46 * 48) / 8)) / t ^ 6 := by
      field_simp
    rw [this]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hq : 243 / 4 * (√(42 * 44 : ℝ) * √(42 * 44 * 46 * 48) / 8) ≤ 243 / 4 * (43 * 2020 / 8) := by
      gcongr
    norm_num at hq ⊢
    linarith
  have hb2 : 2400000 / t ^ 6 ≤ 2400000 * 64 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hbr : 0 ≤ 162 * (√(42 * 44 * 46 / 8) / t ^ 3) ^ 2 +
      243 / 4 * ((1 / 2) * √(42 * 44) / t ^ 2 * ((1 / 4) * √(42 * 44 * 46 * 48) / t ^ 4)) := by
    positivity
  rw [div_le_one (by linarith)]
  nlinarith

end QEG.PaperVN.FastSector

namespace QEG.PaperVN.Blocking

variable {Ω : Type*} [MeasurableSpace Ω]

open MeasureTheory Matrix Filter Topology QEG.N.Gravity.QuarticBeta QEG.PaperVN.LadderRemainder
  QEG.PaperVN.QuarticStep QEG.PaperVN.SchurExtraction

/-- **The RG closure at the carrier point with the higher-order parts derived**: as
`master_flow_carrier_operator`, with the higher-order parts of the trace and shear coefficient
maps bounded by the second-order estimate of the gapped fast ground state
(`γ|r| ≤ (16‖H₁Ω₀‖² + 8‖H₂Ω₀‖‖V₀Ω₀‖)/Δ`, Supp. Prop. `prop:qeguvpoleconditions`), whose vacuum
vectors are bounded through the envelopes and the fast chi-square moments
(`remainder_bound`, `remainder_numeric`: `|r_n| ≤ 6.2·10⁸ γ ≤ 1`). -/
theorem master_flow_carrier_final
    (u : Fin 3 → ℕ → ℝ)
    (hu0 : u 0 0 = 9 * QEG.N.Principle.gammaQEG) (hu1 : u 1 0 = 6 * QEG.N.Principle.gammaQEG)
    (hu2 : u 2 0 = QEG.N.Principle.gammaQEG)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (μ μS s : ℕ → ℝ) (hm : ∀ n, 0 ≤ μ n ∧ 0 ≤ μS n)
    (yS r : ℕ → ℝ) (y : ℕ → ℝ) (hy0 : y 0 = μ 0)
    (hS14 : ∀ n, |yS n| ≤ 1 / 4)
    (hy : ∀ n, y (n + 1) = 4 * (y n + QEG.N.Principle.gammaQEG *
      (QEG.N.Principle.tadTrace κ (y n) (yS n) + r n)))
    (hlim : Tendsto (fun n => (1 / 4 : ℝ) ^ n * y n) atTop
      (𝓝 (3 * QEG.N.Gravity.CarrierInputs.nu 299792458)))
    (hzp : ∀ n X, 1 / 24 * Qf (Lam (u 0 (n + 1)) (u 1 (n + 1)) (u 2 (n + 1))) X =
      1 / 24 * Qf (Lam (u 0 n) (u 1 n) (u 2 n)) X + zp (u 0 n) (u 1 n) (u 2 n) (μ n) (μS n) X +
      1 / 24 * Qf (Lam
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 0)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 1)
        (rho (u 0 n) (u 1 n) (u 2 n) (QEG.N.Gravity.Shell.shell (μ n) (μ n))
          (QEG.N.Gravity.Shell.shell (μ n) (μS n)) (QEG.N.Gravity.Shell.shell (μS n) (μS n)) 2)) X)
    (rS : ℕ → ℝ)
    (hyS : ∀ n, yS (n + 1) = 4 * (yS n + QEG.N.Principle.gammaQEG *
      (QEG.PaperVN.ShearCell.tadShear κ (y n) (yS n) + rS n)))
    (Pn : ℕ → Measure Ω) (hP : ∀ n, IsProbabilityMeasure (Pn n))
    (Y : ℕ → Ω → Fin 8 → Fin 6 → ℝ) (hsum : ∀ n ω, ∑ j, Y n ω j = 0)
    (hW : ∀ n j, WickMoments (Pn n) (fun ω => Y n ω j)
      (diagonal (kvec (QEG.N.Principle.vfast (μ n)) (QEG.N.Principle.vfast (μS n)))))
    (hflowB : ∀ n, μ (n + 1) = (2 : ℝ) ^ (3 + 1 - 1 * (3 - 1)) *
      massCoeff (blockedPotential (Pn n) (Y n) (μ n) (μS n) QEG.N.Principle.gammaQEG κ) + 4 * s n)
    {ι : Type*} [Fintype ι] (R : ℕ → ι → ℝ) (J : ι → ℝ) (rk : ι → ℕ) (hrk : ∀ k, 3 ≤ rk k)
    (hJdef : ∀ k, J k = (2 : ℝ) ^ (4 : ℤ) / 2 ^ (2 * rk k))
    (G : ℕ → ι → ℝ) (hR : ∀ n, R (n + 1) = (fun k => J k * R n k) + G n)
    {m nf : Type*} [Fintype m] [Fintype nf] [DecidableEq nf]
    (W : ℕ → Matrix nf m ℝ) (A A₀ : ℕ → Matrix nf nf ℝ) (hA : ∀ n, (A n).PosDef)
    (hle : ∀ n, (A n - A₀ n).PosSemidef) (Δ : ℝ)
    {κs : Type*} [Fintype κs] (ω : ℕ → κs → ℝ) (occ : ℕ → nf → κs → ℕ) (Vq : ℕ → nf → ℝ)
    (hA₀def : ∀ n, A₀ n = diagonal (fun i => ∑ k, ω n k * occ n i k + Vq n i))
    (hω : ∀ n k, Δ ≤ ω n k) (hocc : ∀ n i, occ n i ≠ 0) (hVq : ∀ n i, 0 ≤ Vq n i) (hΔ : (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2 ≤ Δ)
    (eτ eS : Fin 6 → ℝ) (heτ : eτ ⬝ᵥ eτ = 1) (heS : eS ⬝ᵥ eS = 1)
    (hpert : ∀ n, QEG.N.Principle.gammaQEG * |r n| ≤
      (16 * √(∫ ω, FastSector.H1 κ QEG.N.Principle.gammaQEG eτ (Y n ω) ^ 2 ∂(Pn n)) ^ 2 +
        8 * √(∫ ω, FastSector.H2 κ QEG.N.Principle.gammaQEG eτ (Y n ω) ^ 2 ∂(Pn n)) *
          √(∫ ω, FastSector.V0 κ QEG.N.Principle.gammaQEG (Y n ω) ^ 2 ∂(Pn n))) / Δ)
    (hpertS : ∀ n, QEG.N.Principle.gammaQEG * |rS n| ≤
      (16 * √(∫ ω, FastSector.H1 κ QEG.N.Principle.gammaQEG eS (Y n ω) ^ 2 ∂(Pn n)) ^ 2 +
        8 * √(∫ ω, FastSector.H2 κ QEG.N.Principle.gammaQEG eS (Y n ω) ^ 2 ∂(Pn n)) *
          √(∫ ω, FastSector.V0 κ QEG.N.Principle.gammaQEG (Y n ω) ^ 2 ∂(Pn n))) / Δ)
    (Pr : ℕ → Measure (Fin 6 → ℝ)) [hPr : ∀ n, IsFiniteMeasure (Pr n)]
    (hYm : ∀ n, Measurable (Y n))
    (hY2 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 2) (Pn n))
    (hY3 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 3) (Pn n))
    (hY4 : ∀ n, Integrable (fun ω => FastSector.Ysq (Y n ω) ^ 4) (Pn n))
    (hm2 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 2 ∂(Pn n)) ≤
      (1 / 2) * Real.sqrt (42 * 44) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 2)
    (hm3 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 3 ∂(Pn n)) ≤
      Real.sqrt (42 * 44 * 46 / 8) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 3)
    (hm4 : ∀ n, √(∫ ω, FastSector.Ysq (Y n ω) ^ 4 ∂(Pn n)) ≤
      (1 / 4) * Real.sqrt (42 * 44 * 46 * 48) / (QEG.PaperVN.ShearCell.sCell (yS 0)) ^ 4)
    (V : ℕ → (Fin 6 → ℝ) × Ω → ℝ) (hVm : ∀ n, Measurable (V n))
    (hV : ∀ n p, |V n p| ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n / 4 * 9 *
      FastSector.vbound p.1 (Y n p.2))
    (f : ℕ → nf → (Fin 6 → ℝ) × Ω → ℝ) (hfm : ∀ n i, Measurable (f n i))
    (hfi : ∀ n i k, Integrable (fun p => f n i p * f n k p) ((Pr n).prod (Pn n)))
    (hfo : ∀ n i k, ∫ p, f n i p * f n k p ∂((Pr n).prod (Pn n)) = if i = k then 1 else 0)
    [DecidableEq m] (g : ℕ → m → (Fin 6 → ℝ) → ℝ) (hgm : ∀ n j, Measurable (g n j))
    (hg0 : ∀ n j k, Integrable (fun u => g n j u * g n k u * 1) (Pr n))
    (hg1 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u)) (Pr n))
    (hg2 : ∀ n j k, Integrable (fun u => g n j u * g n k u * (u ⬝ᵥ u) ^ 2) (Pr n))
    (hgo : ∀ n j k, ∫ u, g n j u * g n k u ∂(Pr n) = if j = k then 1 else 0)
    (hWdef : ∀ n, W n = FastSector.Wmix ((Pr n).prod (Pn n)) (f n) (g n) (V n))
    (ν lam b : ℕ → ℝ) (hν : ∀ n, 0 < ν n) (hlam : ∀ n, 0 < lam n) (hb : ∀ n, 0 ≤ b n)
    (hwin8 : ∀ n, 8 * ν n * b n ^ 2 ≤ lam n * 1 ^ 2)
    (Q : ℕ → (Fin 6 → ℝ) → ℝ) (hQ : ∀ n u, 1 * (u ⬝ᵥ u) ≤ Q n u)
    (hgQ : ∀ n j k, Integrable (fun u => g n j u * g n k u * Q n u ^ 2) (Pr n))
    (hE : ∀ n x, ∫ u, FastSector.Gx (g n) x u ^ 2 *
      (ν n * lam n * Q n u ^ 2 / (4 * 8) - ν n * b n / 2 * (u ⬝ᵥ u)) ∂(Pr n) ≤
        (0 + 1 / 2) * ∫ u, FastSector.Gx (g n) x u ^ 2 ∂(Pr n))
    (hγ4 : ∀ n, 0 ≤ QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n →
      0 < QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ∧
        QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n ≤ ν n * lam n)
    [Nonempty m] (Ls : ℕ → Matrix m m ℝ → ℝ) (Ks : ℝ) (cs : ℕ → m → m → ℝ)
    (hLsdef : ∀ n S, Ls n S = ∑ i, ∑ j, cs n i j * ((S i j + S j i) / 2))
    (hcs : ∀ n, ∑ i, ∑ j, |cs n i j| ≤ Ks)
    (hKs0 : 0 ≤ Ks * Δ) (hKs : Ks * Δ ≤ 1e30)
    (hsS : ∀ n, s n = -Ls n ((W n)ᵀ * (A n)⁻¹ * W n))
    (Lg : ℕ → Matrix m m ℝ → (ι → ℝ)) (Cg : ℝ) (cg : ℕ → ι → m → m → ℝ)
    (hLgdef : ∀ n S k, Lg n S k = ∑ i, ∑ j, cg n k i j * ((S i j + S j i) / 2))
    (hcg : ∀ n k, ∑ i, ∑ j, |cg n k i j| ≤ Cg)
    (hCg : 0 ≤ Cg * Δ) (hGS : ∀ n, G n = Lg n ((W n)ᵀ * (A n)⁻¹ * W n)) :
    ∃ M : ℕ, 143 ≤ M ∧
      (∀ n ≤ M, ∀ i, u i 0 / 2 ≤ u i n ∧ u i n ≤ 11 / 10 * u i 0) ∧
      (∀ n ≤ M, BNrun (QEG.PaperVN.ShearCell.kpShear (yS 0)) (QEG.N.Gravity.Master.gUp u QEG.N.Principle.gammaQEG n)
        (QEG.N.Gravity.Master.gLo u QEG.N.Principle.gammaQEG n) ≤
          2 * QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0) ∧
      (∀ n ≤ M, 3 ^ n * μ 0 ≤ μ n) ∧
      (∀ n ≤ M, ‖R n‖ ≤ ‖R 0‖ / 4 ^ n + 80 / 9 * (Cg * Δ) *
        QEG.PaperVN.WindowMargin.BNcar (QEG.PaperVN.ShearCell.kpShear (yS 0)) QEG.N.Principle.gammaQEG 0 ^ 2)  := by
  have hsc : 1 / 2 ≤ QEG.PaperVN.ShearCell.sCell (yS 0) := FastSector.sCell_half (hS14 0)
  have hγ := QEG.N.Principle.gammaQEG_pos
  have hγ1 := QEG.N.Principle.gammaQEG_window.2
  have hκ3 : κ ≤ 3 := by linarith
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have hnum := FastSector.remainder_numeric hsc hΔ hγ hγ1
  have hr : ∀ n, |r n| ≤ 1 := fun n =>
    (FastSector.remainder_bound (Pn n) (Y n) κ _ hκ hκ3 hγ eτ heτ (hY2 n) (hY3 n) (hY4 n) Δ _ _ _
      hΔ0 (hm2 n) (hm3 n) (hm4 n) (r n) (hpert n)).trans hnum
  have hrS : ∀ n, |rS n| ≤ 1 := fun n =>
    (FastSector.remainder_bound (Pn n) (Y n) κ _ hκ hκ3 hγ eS heS (hY2 n) (hY3 n) (hY4 n) Δ _ _ _
      hΔ0 (hm2 n) (hm3 n) (hm4 n) (rS n) (hpertS n)).trans hnum
  exact master_flow_carrier_operator u hu0 hu1 hu2 κ hκ hκ1 μ μS s hm yS r y hy0 hS14 hr hy hlim
    hzp rS hrS hyS Pn hP Y hsum hW hflowB R J rk hrk hJdef G hR W A A₀ hA hle Δ ω occ Vq hA₀def hω
    hocc hVq hΔ Pr hYm hY2 hY3 hY4 hm2 hm3 hm4 V hVm hV f hfm hfi hfo g hgm hg0 hg1 hg2 hgo hWdef ν
    lam b hν hlam hb hwin8 Q hQ hgQ hE hγ4 Ls Ks cs hLsdef hcs hKs0 hKs hsS Lg Cg cg hLgdef hcg hCg
    hGS

end QEG.PaperVN.Blocking
