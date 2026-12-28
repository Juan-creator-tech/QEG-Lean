module

public import Mathlib
public import QEG.N.Gravity.SchurSandwich

/-!
# Paper V: the explicit first-block relative-form bound and the open Einstein basin

Supplemental Theorem `qeguvrelativederivation` bounds the retained–fast mixing of the quartic
vacuum fluctuation by the explicit `B_N` of eq. `qeguvBN`, which is the quantity `Mixing.BN` that
drives the uniform iteration of `QEG.N.Gravity.Master.master_flow_v3`. This file derives the bound:

* `quartic_decomposition`: with `ξ_c = u/√n + y_c`, `Σ_c y_c = 0`, the quartic
  `Σ_c (ξ_cᵀCξ_c)²` splits as `A²/n + Σ D_c² + (2A/n) Σ D_c + (4/n) Σ B_c² + (4/√n) Σ B_c D_c`;
* `quartic_remainder_bound`: the part of `¼ Σ_c (ξ_cᵀCξ_c)²` that is not purely retained is
  bounded pointwise by `C_*²[Y⁴/4 + (3/(2n))‖u‖²Y² + ‖u‖Y³/√n]` (eq. `qeguvpolynomialbound`;
  `1/4`, `3/16`, `1/√8` at `n = 8`);
* `retained_lower`, `slow_moments`: on the retained window the collective potential confines
  `Q(u)² ≤ 8n(N+1)/γ₄`, so `‖u‖² ≤ U₂(N)` and `‖u‖ ≤ U₁(N)` (eq. `qeguvslowmoments`), using
  `8 ν b₋² ≤ λ_QEG c_*²`;
* `relative_form_bound`: with fast Gaussian moments `m_k ≤ ω^{-k/2} Y_k` and fast gap `≥ ω`,
  `η_{2,N} ≤ B_N` with prefactor `C_*²/(1 - ν b₋)^{3/2}` — exactly `Mixing.BN`;
* `strict_persist`, `open_einstein_basin`, `floor_gap_continuous`: Supp. Cor. `qegopenUVbasin`:
  strict inequalities `δ_kin > 0`, `Δ > 0`, `ε < 1` at the printed point persist on an open
  neighbourhood of the finite coefficient vector; the kinetic floor `min{1, g²}` and the fast gap
  `√(1 + ν min{0, b})` are continuous in the cell coefficients.

The Gaussian moments `‖|y|^k Ω_f‖ = Y_k` of the isotropic fast vacuum (chi-square moments in
`D = 42` dimensions) enter as hypotheses of `relative_form_bound`.
-/

@[expose] public section

namespace QEG.PaperVN.RelativeForm

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic form `ξᵀ C ξ` evaluated on a collective plus fast decomposition. -/
theorem quad_expand (β : LinearMap.BilinForm ℝ E) (hs : ∀ v w, β v w = β w v) (s : ℝ) (u y : E) :
    β (s • u + y) (s • u + y) = s ^ 2 * β u u + 2 * s * β u y + β y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs y u]
  ring

/-- **Quartic decomposition** (Supp. eq. `qeguvquarticdecomposition`): with
`ξ_c = u/√n + y_c` and `Σ_c y_c = 0`,
`Σ_c (ξ_cᵀCξ_c)² = A²/n + Σ D_c² + (2A/n) Σ D_c + (4/n) Σ B_c² + (4/√n) Σ B_c D_c`,
where `A = uᵀCu`, `B_c = uᵀCy_c`, `D_c = y_cᵀCy_c`. -/
theorem quartic_decomposition (β : LinearMap.BilinForm ℝ E) (hs : ∀ v w, β v w = β w v)
    {n : ℕ} (hn : 0 < n) (u : E) (y : Fin n → E) (hy : ∑ c, y c = 0) :
    ∑ c, (β ((Real.sqrt n)⁻¹ • u + y c) ((Real.sqrt n)⁻¹ • u + y c)) ^ 2
      = (β u u) ^ 2 / n + ∑ c, (β (y c) (y c)) ^ 2 + 2 * β u u / n * ∑ c, β (y c) (y c)
        + 4 / n * ∑ c, (β u (y c)) ^ 2 + 4 / Real.sqrt n * ∑ c, β u (y c) * β (y c) (y c) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hnr.le
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  have hB : ∑ c, β u (y c) = 0 := by rw [← map_sum, hy, map_zero]
  simp only [quad_expand β hs]
  set s := (Real.sqrt n)⁻¹
  have hs2 : s ^ 2 = 1 / n := by rw [inv_pow, hsq, one_div]
  have hexp : ∀ c, (s ^ 2 * β u u + 2 * s * β u (y c) + β (y c) (y c)) ^ 2
      = s ^ 4 * (β u u) ^ 2 + (β (y c) (y c)) ^ 2 + 2 * s ^ 2 * β u u * β (y c) (y c)
        + 4 * s ^ 2 * (β u (y c)) ^ 2 + 4 * s * (β u (y c) * β (y c) (y c))
        + 4 * s ^ 3 * β u u * β u (y c) := fun c => by ring
  simp only [hexp, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, hB, mul_zero, add_zero]
  have h4 : s ^ 4 = 1 / n ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]; ring
  have h1 : s = 1 / Real.sqrt n := by rw [one_div]
  rw [h4, hs2, h1]
  field_simp

/-- **Pointwise remainder bound** (Supp. eq. `qeguvpolynomialbound`): if `0 ≤ vᵀCv` and
`|vᵀCw| ≤ K‖v‖‖w‖`, the quartic potential `¼ Σ_c (ξ_cᵀCξ_c)²` minus its purely retained part
`A²/(4n)` is bounded by `K²[Y⁴/4 + (3/(2n))‖u‖²Y² + ‖u‖Y³/√n]`, `Y² = Σ_c‖y_c‖²`. At `n = 8`
the coefficients are `1/4`, `3/16` and `1/√8`. -/
theorem quartic_remainder_bound (β : LinearMap.BilinForm ℝ E) (hs : ∀ v w, β v w = β w v)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ v w, |β v w| ≤ K * ‖v‖ * ‖w‖) (hpos : ∀ v, 0 ≤ β v v)
    {n : ℕ} (hn : 0 < n) (u : E) (y : Fin n → E) (hy : ∑ c, y c = 0) :
    |(1 / 4) * ∑ c, (β ((Real.sqrt n)⁻¹ • u + y c) ((Real.sqrt n)⁻¹ • u + y c)) ^ 2
        - (β u u) ^ 2 / (4 * n)|
      ≤ K ^ 2 * ((∑ c, ‖y c‖ ^ 2) ^ 2 / 4 + 3 / (2 * n) * ‖u‖ ^ 2 * ∑ c, ‖y c‖ ^ 2
        + ‖u‖ * Real.sqrt (∑ c, ‖y c‖ ^ 2) ^ 3 / Real.sqrt n) := by
  rw [quartic_decomposition β hs hn u y hy]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsp : 0 < Real.sqrt n := Real.sqrt_pos.2 hnr
  set S := ∑ c, ‖y c‖ ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  set Y := Real.sqrt S
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  have hYS : Y ^ 2 = S := Real.sq_sqrt hS0
  have hyc : ∀ c, ‖y c‖ ≤ Y := fun c => by
    rw [← Real.sqrt_sq (norm_nonneg (y c))]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun c => ‖y c‖ ^ 2)
      (fun _ _ => by positivity) (mem_univ c))
  -- term bounds
  have hD : ∀ c, 0 ≤ β (y c) (y c) ∧ β (y c) (y c) ≤ K * ‖y c‖ ^ 2 := fun c =>
    ⟨hpos _, by have := hK (y c) (y c); rw [abs_of_nonneg (hpos _)] at this; nlinarith⟩
  have hA : 0 ≤ β u u ∧ β u u ≤ K * ‖u‖ ^ 2 :=
    ⟨hpos _, by have := hK u u; rw [abs_of_nonneg (hpos _)] at this; nlinarith⟩
  have hBc : ∀ c, |β u (y c)| ≤ K * ‖u‖ * ‖y c‖ := fun c => hK u (y c)
  have t1 : 0 ≤ ∑ c, (β (y c) (y c)) ^ 2 ∧ ∑ c, (β (y c) (y c)) ^ 2 ≤ K ^ 2 * S ^ 2 := by
    refine ⟨by positivity, ?_⟩
    calc ∑ c, (β (y c) (y c)) ^ 2 ≤ ∑ c, K ^ 2 * (Y ^ 2 * ‖y c‖ ^ 2) := by
          gcongr with c
          have := hD c
          have h2 : ‖y c‖ ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hyc c) 2
          calc β (y c) (y c) ^ 2 ≤ (K * ‖y c‖ ^ 2) ^ 2 := pow_le_pow_left₀ this.1 this.2 2
            _ = K ^ 2 * (‖y c‖ ^ 2 * ‖y c‖ ^ 2) := by ring
            _ ≤ K ^ 2 * (Y ^ 2 * ‖y c‖ ^ 2) := by gcongr
      _ = K ^ 2 * S ^ 2 := by rw [← mul_sum, ← mul_sum, hYS]; ring
  have t2 : 0 ≤ ∑ c, β (y c) (y c) ∧ ∑ c, β (y c) (y c) ≤ K * S := by
    refine ⟨sum_nonneg fun c _ => (hD c).1, ?_⟩
    calc ∑ c, β (y c) (y c) ≤ ∑ c, K * ‖y c‖ ^ 2 := sum_le_sum fun c _ => (hD c).2
      _ = K * S := by rw [mul_sum]
  have t3 : 0 ≤ ∑ c, (β u (y c)) ^ 2 ∧ ∑ c, (β u (y c)) ^ 2 ≤ K ^ 2 * ‖u‖ ^ 2 * S := by
    refine ⟨by positivity, ?_⟩
    calc ∑ c, (β u (y c)) ^ 2 ≤ ∑ c, (K * ‖u‖ * ‖y c‖) ^ 2 :=
          sum_le_sum fun c _ => sq_le_sq' (abs_le.mp (hBc c)).1 (abs_le.mp (hBc c)).2
      _ = K ^ 2 * ‖u‖ ^ 2 * S := by rw [mul_sum]; congr 1; ext c; ring
  have t4 : |∑ c, β u (y c) * β (y c) (y c)| ≤ K ^ 2 * ‖u‖ * Y ^ 3 := by
    calc |∑ c, β u (y c) * β (y c) (y c)| ≤ ∑ c, |β u (y c) * β (y c) (y c)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, K * ‖u‖ * ‖y c‖ * (K * ‖y c‖ ^ 2) := by
          gcongr with c
          rw [abs_mul, abs_of_nonneg (hD c).1]
          exact mul_le_mul (hBc c) (hD c).2 (hD c).1 (by positivity)
      _ ≤ ∑ c, K ^ 2 * ‖u‖ * Y * ‖y c‖ ^ 2 := by
          refine sum_le_sum fun c _ => ?_
          have h1 := hyc c
          have : K * ‖u‖ * ‖y c‖ * (K * ‖y c‖ ^ 2) = K ^ 2 * ‖u‖ * ‖y c‖ ^ 2 * ‖y c‖ := by ring
          rw [this, show K ^ 2 * ‖u‖ * Y * ‖y c‖ ^ 2 = K ^ 2 * ‖u‖ * ‖y c‖ ^ 2 * Y by ring]
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K ^ 2 * ‖u‖ * Y ^ 3 := by rw [← mul_sum, ← hS, ← hYS]; ring
  have hAD : 0 ≤ 2 * β u u / n * ∑ c, β (y c) (y c) ∧
      2 * β u u / n * ∑ c, β (y c) (y c) ≤ 2 / n * K ^ 2 * ‖u‖ ^ 2 * S := by
    refine ⟨by have := hA.1; have := t2.1; positivity, ?_⟩
    have := mul_le_mul hA.2 t2.2 t2.1 (by positivity)
    calc 2 * β u u / n * ∑ c, β (y c) (y c) = 2 / n * (β u u * ∑ c, β (y c) (y c)) := by ring
      _ ≤ 2 / n * (K * ‖u‖ ^ 2 * (K * S)) := by gcongr
      _ = _ := by ring
  have hY3 : Y ^ 3 = Real.sqrt S ^ 3 := rfl
  have key : |(1 / 4) * ((β u u) ^ 2 / n + ∑ c, (β (y c) (y c)) ^ 2
        + 2 * β u u / n * ∑ c, β (y c) (y c) + 4 / n * ∑ c, (β u (y c)) ^ 2
        + 4 / Real.sqrt n * ∑ c, β u (y c) * β (y c) (y c)) - (β u u) ^ 2 / (4 * n)|
      = |(1 / 4) * (∑ c, (β (y c) (y c)) ^ 2 + 2 * β u u / n * ∑ c, β (y c) (y c)
        + 4 / n * ∑ c, (β u (y c)) ^ 2) + 1 / Real.sqrt n * ∑ c, β u (y c) * β (y c) (y c)| := by
    congr 1; field_simp; ring
  rw [key]
  have hP : 0 ≤ (1 / 4) * (∑ c, (β (y c) (y c)) ^ 2 + 2 * β u u / n * ∑ c, β (y c) (y c)
        + 4 / n * ∑ c, (β u (y c)) ^ 2) := by
    have := t1.1; have := hAD.1; have := t3.1; positivity
  calc _ ≤ |(1 / 4) * (∑ c, (β (y c) (y c)) ^ 2 + 2 * β u u / n * ∑ c, β (y c) (y c)
        + 4 / n * ∑ c, (β u (y c)) ^ 2)| + |1 / Real.sqrt n * ∑ c, β u (y c) * β (y c) (y c)| :=
        abs_add_le _ _
    _ ≤ (1 / 4) * (K ^ 2 * S ^ 2 + 2 / n * K ^ 2 * ‖u‖ ^ 2 * S + 4 / n * (K ^ 2 * ‖u‖ ^ 2 * S))
        + 1 / Real.sqrt n * (K ^ 2 * ‖u‖ * Y ^ 3) := by
        rw [abs_of_nonneg hP]
        have h4 : 0 ≤ 1 / Real.sqrt n := by positivity
        have h5 := mul_le_mul_of_nonneg_left t4 h4
        have h6 : |1 / Real.sqrt n * ∑ c, β u (y c) * β (y c) (y c)|
            = 1 / Real.sqrt n * |∑ c, β u (y c) * β (y c) (y c)| := by
          rw [abs_mul, abs_of_nonneg h4]
        rw [h6]
        have h7 : ∑ c, (β (y c) (y c)) ^ 2 + 2 * β u u / n * ∑ c, β (y c) (y c)
            + 4 / n * ∑ c, (β u (y c)) ^ 2 ≤ K ^ 2 * S ^ 2 + 2 / n * K ^ 2 * ‖u‖ ^ 2 * S
              + 4 / n * (K ^ 2 * ‖u‖ ^ 2 * S) := by
          have := mul_le_mul_of_nonneg_left t3.2 (by positivity : (0 : ℝ) ≤ 4 / n)
          linarith [t1.2, hAD.2]
        linarith
    _ = _ := by field_simp; ring

end QEG.PaperVN.RelativeForm

namespace QEG.PaperVN.RelativeForm

/-- **Retained confinement** (proof of Supp. Thm. `qeguvrelativederivation`): with
`γ₄ = ν λ_QEG`, `Q(u) ≥ c_* ‖u‖²` and `n ν b₋² ≤ λ_QEG c_*²`, the collective potential obeys
`γ₄ Q²/(4n) - ν b₋ ‖u‖²/2 ≥ γ₄ Q²/(8n) - 1/2`. -/
theorem retained_lower {ν lam c b n Q r : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hc : 0 < c)
    (hb : 0 ≤ b) (hn : 0 < n) (_hr : 0 ≤ r) (hQ : c * r ≤ Q) (hwin : n * ν * b ^ 2 ≤ lam * c ^ 2) :
    ν * lam * Q ^ 2 / (8 * n) - 1 / 2 ≤ ν * lam * Q ^ 2 / (4 * n) - ν * b / 2 * r := by
  have hγ : 0 < ν * lam := mul_pos hν hlam
  have hr' : r ≤ Q / c := by rw [le_div_iff₀ hc]; linarith
  have h1 : ν * b / 2 * r ≤ ν * b / (2 * c) * Q := by
    calc ν * b / 2 * r ≤ ν * b / 2 * (Q / c) := by gcongr
      _ = _ := by ring
  -- AM–GM: x Q ≤ γ Q²/(8n) + 2n x²/γ
  have h2 : ν * b / (2 * c) * Q ≤ ν * lam * Q ^ 2 / (8 * n)
      + 2 * n * (ν * b / (2 * c)) ^ 2 / (ν * lam) := by
    have key : 0 ≤ (ν * lam * Q - 4 * n * (ν * b / (2 * c))) ^ 2 := sq_nonneg _
    rw [← sub_nonneg]
    have e : ν * lam * Q ^ 2 / (8 * n) + 2 * n * (ν * b / (2 * c)) ^ 2 / (ν * lam)
        - ν * b / (2 * c) * Q = (ν * lam * Q - 4 * n * (ν * b / (2 * c))) ^ 2 / (8 * n * (ν * lam)) := by
      field_simp; ring
    rw [e]; positivity
  have h3 : 2 * n * (ν * b / (2 * c)) ^ 2 / (ν * lam) ≤ 1 / 2 := by
    rw [div_le_iff₀ hγ]
    have : 2 * n * (ν * b / (2 * c)) ^ 2 = ν * (n * ν * b ^ 2) / (2 * c ^ 2) := by
      field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have e2 : ν * lam * Q ^ 2 / (4 * n) = 2 * (ν * lam * Q ^ 2 / (8 * n)) := by field_simp; ring
  linarith

/-- **Slow moments on the window** (Supp. eq. `qeguvslowmoments`): if the collective potential
stays below `N + 1/2` on the window, then `Q² ≤ 8n(N+1)/γ₄`, hence `‖u‖² ≤ U₂(N)` and
`‖u‖ ≤ U₁(N) = U₂(N)^{1/2}` with `U₂(N) = c_*⁻¹ √(8n(N+1)/γ₄)`. -/
theorem slow_moments {ν lam c b n Q r N : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hc : 0 < c)
    (hb : 0 ≤ b) (hn : 0 < n) (hr : 0 ≤ r) (hQ : c * r ≤ Q) (hwin : n * ν * b ^ 2 ≤ lam * c ^ 2)
    (hH : ν * lam * Q ^ 2 / (4 * n) - ν * b / 2 * r ≤ N + 1 / 2) :
    Q ^ 2 ≤ 8 * n * (N + 1) / (ν * lam) ∧
      r ≤ QEG.N.Gravity.Mixing.U2 c (8 * n * (N + 1)) (ν * lam) ∧
      Real.sqrt r ≤ Real.sqrt (QEG.N.Gravity.Mixing.U2 c (8 * n * (N + 1)) (ν * lam)) := by
  have hγ : 0 < ν * lam := mul_pos hν hlam
  have hl := retained_lower hν hlam hc hb hn hr hQ hwin
  have hQ2 : Q ^ 2 ≤ 8 * n * (N + 1) / (ν * lam) := by
    rw [le_div_iff₀ hγ]
    have : ν * lam * Q ^ 2 / (8 * n) ≤ N + 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  have hQs : Q ≤ Real.sqrt (8 * n * (N + 1) / (ν * lam)) := by
    rw [← Real.sqrt_sq hQ0]; exact Real.sqrt_le_sqrt hQ2
  have hrU : r ≤ QEG.N.Gravity.Mixing.U2 c (8 * n * (N + 1)) (ν * lam) := by
    unfold QEG.N.Gravity.Mixing.U2
    rw [one_div_mul_eq_div, le_div_iff₀ hc]
    linarith
  exact ⟨hQ2, hrU, Real.sqrt_le_sqrt hrU⟩

/-- **Assembly of the relative-form bound** (Supp. Thm. `qeguvrelativederivation`, eq.
`qeguvBN`): if the retained–fast block is bounded by `γ₄ C_*² [m₄/4 + 3 m₂ a₂/16 + m₃ a₁/√8]`
with fast moments `m_k ≤ ω^{-k/2} Y_k` (`ω = s²`, `0 < s ≤ 1`), slow moments `a₂ ≤ U₂(N)`,
`a₁ ≤ U₂(N)^{1/2}`, and the fast gap is at least `ω`, then the relative mixing obeys
`η_{2,N} ≤ B_N` with `B_N` the bound of eq. `qeguvBN` (`Mixing.BN` with prefactor
`C_*²/ω³ = C_*²/(1 - ν b₋)^{3/2}`). -/
theorem relative_form_bound {γ C c nN s Δ X m2 m3 m4 a1 a2 Y2 Y3 Y4 : ℝ} (hγ : 0 ≤ γ)
    (hc : 0 < c) (hs : 0 < s) (hs1 : s ≤ 1) (hΔ : s ^ 2 ≤ Δ)
    (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3) (hY4 : 0 ≤ Y4)
    (hm2 : 0 ≤ m2 ∧ m2 ≤ Y2 / s ^ 2) (hm3 : 0 ≤ m3 ∧ m3 ≤ Y3 / s ^ 3) (hm4 : m4 ≤ Y4 / s ^ 4)
    (ha2 : 0 ≤ a2 ∧ a2 ≤ QEG.N.Gravity.Mixing.U2 c nN γ)
    (ha1 : 0 ≤ a1 ∧ a1 ≤ Real.sqrt (QEG.N.Gravity.Mixing.U2 c nN γ))
    (hX : X ≤ γ * C ^ 2 * (m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / Real.sqrt 8)) :
    X / Δ ≤ QEG.N.Gravity.Mixing.BN (C ^ 2 / s ^ 6) Y2 Y3 Y4 c nN γ γ := by
  set U := QEG.N.Gravity.Mixing.U2 c nN γ
  have hU0 : 0 ≤ U := by unfold U QEG.N.Gravity.Mixing.U2; positivity
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ
  have h8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hBN : QEG.N.Gravity.Mixing.BN (C ^ 2 / s ^ 6) Y2 Y3 Y4 c nN γ γ
      = γ * C ^ 2 * (Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8) / s ^ 6 := by
    unfold QEG.N.Gravity.Mixing.BN; simp only [Nat.cast_ofNat]; ring
  rw [hBN]
  have hBr : 0 ≤ Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8 := by positivity
  -- the bracket with the fast and slow moments, divided by the gap
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have k4 : m4 / 4 ≤ Y4 / 4 / s ^ 4 := by
    rw [show Y4 / 4 / s ^ 4 = Y4 / s ^ 4 / 4 by ring]; linarith
  have k2 : 3 * m2 * a2 / 16 ≤ 3 * Y2 * U / 16 / s ^ 2 := by
    have := mul_le_mul hm2.2 ha2.2 ha2.1 (by positivity)
    calc 3 * m2 * a2 / 16 ≤ 3 * (Y2 / s ^ 2 * U) / 16 := by nlinarith
      _ = _ := by ring
  have k3 : m3 * a1 / Real.sqrt 8 ≤ Y3 * Real.sqrt U / Real.sqrt 8 / s ^ 3 := by
    have := mul_le_mul hm3.2 ha1.2 ha1.1 (by positivity)
    calc m3 * a1 / Real.sqrt 8 ≤ Y3 / s ^ 3 * Real.sqrt U / Real.sqrt 8 := by gcongr
      _ = _ := by ring
  -- all three are below the bracket over s⁴
  have hs4 : 0 < s ^ 4 := by positivity
  have k2' : 3 * Y2 * U / 16 / s ^ 2 ≤ 3 * Y2 * U / 16 / s ^ 4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have k3' : Y3 * Real.sqrt U / Real.sqrt 8 / s ^ 3 ≤ Y3 * Real.sqrt U / Real.sqrt 8 / s ^ 4 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [pow_le_one₀ hs.le hs1 (n := 3), pow_pos hs 3]
  have hbr : m4 / 4 + 3 * m2 * a2 / 16 + m3 * a1 / Real.sqrt 8
      ≤ (Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8) / s ^ 4 := by
    rw [add_div, add_div]; linarith
  have hXb : X ≤ γ * C ^ 2 * ((Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8) / s ^ 4) :=
    hX.trans (by gcongr)
  set M := γ * C ^ 2 * (Y4 / 4 + 3 * Y2 * U / 16 + Y3 * Real.sqrt U / Real.sqrt 8)
  have hM0 : 0 ≤ M := by positivity
  have hXM : X ≤ M / s ^ 4 := by simpa [M, mul_div_assoc] using hXb
  rcases le_or_gt X 0 with hX0 | hX0
  · exact (div_nonpos_of_nonpos_of_nonneg hX0 hΔ0.le).trans (by positivity)
  · calc X / Δ ≤ X / s ^ 2 := div_le_div_of_nonneg_left hX0.le (by positivity) hΔ
      _ ≤ M / s ^ 4 / s ^ 2 := by gcongr
      _ = M / s ^ 6 := by rw [div_div]; ring_nf

end QEG.PaperVN.RelativeForm


namespace QEG.PaperVN.RelativeForm

/-- **Strict inequalities persist on a neighbourhood**: finitely many continuous functions that
are positive at a point stay positive on an open neighbourhood of it. -/
theorem strict_persist {Λ : Type*} [TopologicalSpace Λ] {ι : Type*} [Finite ι]
    (f : ι → Λ → ℝ) (hf : ∀ i, Continuous (f i)) (p₀ : Λ) (h : ∀ i, 0 < f i p₀) :
    ∃ U : Set Λ, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, ∀ i, 0 < f i p := by
  refine ⟨⋂ i, f i ⁻¹' Set.Ioi 0, isOpen_iInter_of_finite fun i => (hf i).isOpen_preimage _ isOpen_Ioi,
    Set.mem_iInter.mpr fun i => h i, fun p hp i => Set.mem_iInter.mp hp i⟩

/-- **Open fixed-connectivity Einstein basin** (Supp. Cor. `qegopenUVbasin`): if the kinetic
floor `δ_kin(λ)`, the block gap `Δ(λ)` and the contraction parameter `ε(λ)` depend continuously on
the finite coefficient vector `λ` and at the printed point `δ_kin > 0`, `Δ > 0`, `ε < 1`, then on an
open neighbourhood every `λ` keeps `δ_kin > 0`, `Δ > 0` and `ε < 1`, so the uniform iteration
applies throughout it. -/
theorem open_einstein_basin {Λ : Type*} [TopologicalSpace Λ] (δkin Δ ε : Λ → ℝ)
    (h1 : Continuous δkin) (h2 : Continuous Δ) (h3 : Continuous ε) (p₀ : Λ)
    (hk : 0 < δkin p₀) (hg : 0 < Δ p₀) (he : ε p₀ < 1) :
    ∃ U : Set Λ, IsOpen U ∧ p₀ ∈ U ∧ ∀ p ∈ U, 0 < δkin p ∧ 0 < Δ p ∧ ε p < 1 := by
  obtain ⟨U, hU, hp₀, hpos⟩ := strict_persist (ι := Fin 3)
    ![δkin, Δ, fun q => 1 - ε q] (fun i => by fin_cases i <;> simp <;> fun_prop) p₀
    (fun i => by fin_cases i <;> simp [hk, hg, he])
  exact ⟨U, hU, hp₀, fun p hp => ⟨by simpa using hpos p hp 0, by simpa using hpos p hp 1,
    by have := hpos p hp 2; simp at this; linarith⟩⟩

/-- The kinetic floor `min{1, g²}` and the fast gap `√(1 + ν min{0, b})` are continuous in the
cell coefficients. -/
theorem floor_gap_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => min 1 p.1) ∧
      Continuous (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 + p.2.1 * min 0 p.2.2)) := by
  constructor <;> fun_prop

end QEG.PaperVN.RelativeForm
