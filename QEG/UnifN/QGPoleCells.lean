module

public import QEG.Unification.Chain.QGFastBlock
public import QEG.Unification.Chain.Calibration
public import QEG.N.Gravity.CanonicalStep
public import QEG.N.Gravity.PoleConditions

/-!
# The cell values `a₀`, `b₀` of the fast block (Paper V, Proposition «Pole conditions fix the cell quadratic
coefficients»)

**Starting points**: the fast block of the cell (`QGFastBlock`: squared frequencies `|σ| + μ` on the nonzero Walsh
characters); the bounded orbits of the mass flow (`QEG.N.Gravity.Pole`: `trace_cell_unique`, `shear_window`); the postulate
(`one_factor`).

* `fastVar_walsh`: the fast-vacuum variance of one component, averaged over the eight cells, is
  `𝔳(μ) = ⅛ Σ_{σ≠0} 1/(2√(|σ| + μ)) = (1/16)(3/√(1+μ) + 3/√(2+μ) + 1/√(3+μ))` (`CanonicalStep.fastVar`).
* `fastVar_le`, `fastVar_ge`: `𝔳(μ) ≤ 0.3562` for `μ ≥ −10⁻⁸⁰`, `𝔳(μ) ≥ 0.35` for `μ ≤ 0`.
* `PoleReading`: the dimensionful poles of the cell, `lim 4⁻ⁿ μ_{S,n}` and `lim 4⁻ⁿ μ_{τ,n}`, read with the massless
  transverse–traceless pole of the carrier (Paper I, Theorems 5.10 and 5.21: `0`) and with the vacuum-cell trace weight
  (`3ν`).
* `shear_cell` (i): `νb₀ = −Σ 4⁻ᵏ γ₄ f_{S,k}`, `−5γ₄ < μ_{S,n} < 0`.
* `trace_cell` (ii): `3νa₀ = 3ν − Σ 4⁻ᵏ γ₄ f_{τ,k}`, `|a₀ − 1| ≤ 10⁻⁴⁰`.
-/

@[expose] public section

namespace QEG.UnifN

open QEG.Unification.Chain

open Filter Topology QEG.N.Gravity QEG.PaperI

/-- **The fast-vacuum variance is the Walsh average** of the ground-state variances `1/(2ω)` of the seven fast modes
of one component. -/
theorem fastVar_walsh (μ : ℝ) :
    CanonicalStep.fastVar μ = (1 / 8) * ∑ k : Fin 8, if k = 0 then 0 else 1 / (2 * Real.sqrt (charWeight k + μ)) := by
  simp only [Fin.sum_univ_eight, charWeight, QEG.PaperIII.Cube.walshEig, CanonicalStep.fastVar]
  norm_num
  ring

theorem sqrt_lower {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ y) : x ≤ Real.sqrt y :=
  Real.le_sqrt_of_sq_le h

/-- **Upper bound of the variance** for masses above `−10⁻⁸⁰`. -/
theorem fastVar_le {μ : ℝ} (hμ : -(1 / 10 ^ 80) ≤ μ) : CanonicalStep.fastVar μ ≤ 0.3562 := by
  unfold CanonicalStep.fastVar
  push_cast
  have h1 : 0.99999 ≤ Real.sqrt (1 + μ) := sqrt_lower (by norm_num) (by nlinarith)
  have h2 : 1.4142 ≤ Real.sqrt (2 + μ) := sqrt_lower (by norm_num) (by nlinarith)
  have h3 : 1.732 ≤ Real.sqrt (3 + μ) := sqrt_lower (by norm_num) (by nlinarith)
  have e1 : 3 / Real.sqrt (1 + μ) ≤ 3 / 0.99999 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have e2 : 3 / Real.sqrt (2 + μ) ≤ 3 / 1.4142 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have e3 : 1 / Real.sqrt (3 + μ) ≤ 1 / 1.732 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  have : 3 / (0.99999 : ℝ) + 3 / 1.4142 + 1 / 1.732 ≤ 16 * 0.3562 := by norm_num
  nlinarith

/-- **Lower bound of the variance** for nonpositive masses above `−1/2`. -/
theorem fastVar_ge {μ : ℝ} (hμ0 : -(1 / 2) ≤ μ) (hμ : μ ≤ 0) : 0.35 ≤ CanonicalStep.fastVar μ := by
  unfold CanonicalStep.fastVar
  push_cast
  have p1 : 0 < Real.sqrt (1 + μ) := Real.sqrt_pos.2 (by linarith)
  have p2 : 0 < Real.sqrt (2 + μ) := Real.sqrt_pos.2 (by linarith)
  have p3 : 0 < Real.sqrt (3 + μ) := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.sqrt (1 + μ) ≤ 1 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h2 : Real.sqrt (2 + μ) ≤ 1.4143 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have h3 : Real.sqrt (3 + μ) ≤ 1.7321 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have e1 : 3 / 1 ≤ 3 / Real.sqrt (1 + μ) := div_le_div_of_nonneg_left (by norm_num) p1 h1
  have e2 : 3 / 1.4143 ≤ 3 / Real.sqrt (2 + μ) := div_le_div_of_nonneg_left (by norm_num) p2 h2
  have e3 : 1 / 1.7321 ≤ 1 / Real.sqrt (3 + μ) := div_le_div_of_nonneg_left (by norm_num) p3 h3
  have : 16 * 0.35 ≤ 3 / (1 : ℝ) + 3 / 1.4143 + 1 / 1.7321 := by norm_num
  nlinarith

/-- the first-order sources of the trace and shear flows (Paper V, Theorem «One-step trace–shear coupling map»,
`κ_V = 1`): `f_τ = 3Θ + 18v_τ`, `f_S = Θ + 2v_S`, `Θ = 3v_τ + 5v_S` -/
noncomputable def srcT (μτ μS : ℝ) : ℝ :=
  3 * (3 * CanonicalStep.fastVar μτ + 5 * CanonicalStep.fastVar μS) + 18 * CanonicalStep.fastVar μτ
noncomputable def srcS (μτ μS : ℝ) : ℝ :=
  (3 * CanonicalStep.fastVar μτ + 5 * CanonicalStep.fastVar μS) + 2 * CanonicalStep.fastVar μS

/-- **The shear source** lies in `(2.4, 3.5617]` while `μ_τ ≥ 0` and `−10⁻⁸⁰ ≤ μ_S ≤ 0`. -/
theorem srcS_window {μτ μS : ℝ} (hτ : 0 ≤ μτ) (hS0 : -(1 / 10 ^ 80) ≤ μS) (hS : μS ≤ 0) :
    2.4 < srcS μτ μS ∧ srcS μτ μS ≤ 3.5620 := by
  have a := fastVar_le (show -(1 / 10 ^ 80) ≤ μτ by linarith)
  have b := fastVar_le hS0
  have c := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ by linarith)
  have d := fastVar_ge (show -(1 / 2) ≤ μS by linarith [show (1 : ℝ) / 10 ^ 80 ≤ 1 / 2 by norm_num]) hS
  unfold srcS; constructor <;> nlinarith

/-- **The trace source** is at most `42 · 0.3562` while `μ_τ ≥ 0` and `μ_S ≥ −10⁻⁸⁰`. -/
theorem srcT_le {μτ μS : ℝ} (hτ : 0 ≤ μτ) (hS0 : -(1 / 10 ^ 80) ≤ μS) : 0 ≤ srcT μτ μS ∧ srcT μτ μS ≤ 42 * 0.3562 := by
  have a := fastVar_le (show -(1 / 10 ^ 80) ≤ μτ by linarith)
  have b := fastVar_le hS0
  have c := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μτ by linarith)
  have d := CanonicalStep.fastVar_pos (show (-1 : ℝ) < μS by linarith [show (1 : ℝ) / 10 ^ 80 ≤ 1 by norm_num])
  unfold srcT; constructor <;> nlinarith

/-- **The poles of the cell are read with the carrier.** The dimensionful shear pole of the cell flow,
`P_S = μ_{S,0} + Σ 4⁻ᵏ g_{S,k} = lim 4⁻ⁿ μ_{S,n}` (`Pole.trace_limit`), is the mass of the transverse–traceless pole of the
carrier: the TT block lies in the shear `S`, and at `κ_V = 1` the five shear components carry one mass by isotropy
(Paper IV, Props. 3.6, 3.8). That mass is zero (Paper I, Theorems 5.10, 5.21, `tensor_pole_master`: the primitive pole at
`q_G = 0`). The reading closes by exclusion: a nonzero `P_S` would be a TT mass that no recorded datum of the carrier
distinguishes from the massless primitive pole (Paper V, «the condition is a consistency condition with that result»).
Likewise the dimensionful trace pole `P_τ` is the vacuum weight of the trace channel, the only channel that carries
`ρ_vac` (`vacuum_channel`, `rotation_invariant_scalar`), `3ν = ρ_vac/2` in the cell chart. -/
structure PoleReading (𝒲 : World) (ν : ℝ) (μS μτ gS gτ : ℕ → ℝ) where
  shear : (factorWorld 𝒲.B fun b : Bool => if b then μS 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS k else 0).Part 𝒲
  trace : (factorWorld 𝒲.B fun b : Bool => if b then μτ 0 + ∑' k, (1 / 4 : ℝ) ^ k * gτ k else 3 * ν).Part 𝒲

/-- **(i) The shear cell value**, from the postulate: the bounded orbit, `νb₀ = μ_{S,0} = −Σ 4⁻ᵏ g_{S,k}`, and for
sources `0 < g_{S,k} ≤ 3.57γ₄` the orbit stays in `(−5γ₄, 0)`. -/
theorem shear_cell {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {ν γ : ℝ} (hγ : 0 < γ) {μS μτ gS gτ : ℕ → ℝ}
    (R : PoleReading 𝒲 ν μS μτ gS gτ) (hflow : ∀ n, μS (n + 1) = 4 * (μS n + gS n))
    (hpos : ∀ k, 0 < gS k) (hF : ∀ k, gS k ≤ 3.57 * γ) :
    μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS k ∧ ∀ n, -(5 * γ) < μS n ∧ μS n < 0 := by
  have h := one_factor (R.shear.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  have h0 : μS 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS k := by linarith
  exact ⟨h0, fun n => Pole.shear_window_carrier μS gS γ hγ hpos hF hflow h0 n⟩

/-- **(ii) The trace cell value**, from the postulate: `μ_{τ,0} = 3ν − Σ 4⁻ᵏ g_{τ,k}`; for sources `|g_{τ,k}| ≤ H`,
`H ≤ 10⁻⁹³`, and `ν ≥ 2.19·10⁻⁵²`, the cell value `a₀ = μ_{τ,0}/(3ν)` obeys `|a₀ − 1| ≤ 10⁻⁴⁰`. -/
theorem trace_cell {𝒲 : World} (h𝒲 : 𝒲.SingleSubstrate) {ν H : ℝ} (hν : 2.19e-52 ≤ ν) (hH0 : 0 ≤ H)
    (hH : H ≤ 1 / 10 ^ 93) {μS μτ gS gτ : ℕ → ℝ} (R : PoleReading 𝒲 ν μS μτ gS gτ) (hg : ∀ k, |gτ k| ≤ H) :
    μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gτ k ∧ |μτ 0 / (3 * ν) - 1| ≤ 1 / 10 ^ 40 := by
  have h := one_factor (R.trace.single h𝒲) true false
  simp only [if_true, Bool.false_eq_true, if_false] at h
  have h0 : μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gτ k := by linarith
  refine ⟨h0, ?_⟩
  set S := ∑' k, (1 / 4 : ℝ) ^ k * gτ k with hS
  have hsum : |S| ≤ 4 / 3 * H := by
    have hs := Pole.weighted_summable gτ H hg
    have hgeo : HasSum (fun k : ℕ => H * (1 / 4 : ℝ) ^ k) (H * (4 / 3)) := by
      have := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      convert this.mul_left H using 1; norm_num
    have hle : ∀ k, ‖(1 / 4 : ℝ) ^ k * gτ k‖ ≤ H * (1 / 4 : ℝ) ^ k := fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [hg k, pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) k]
    have := tsum_of_norm_bounded hgeo hle
    rw [Real.norm_eq_abs] at this
    rw [hS]; linarith
  have hν0 : 0 < ν := by linarith
  have e : μτ 0 / (3 * ν) - 1 = -S / (3 * ν) := by rw [h0]; field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * ν), div_le_iff₀ (by positivity)]
  nlinarith

end QEG.UnifN
