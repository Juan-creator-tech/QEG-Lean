module

public import Mathlib

/-!
# Paper V, main Prop. 13.25: growth is never enhanced

In `x = ln a`, with `p = a²H` (so `p′ = p(2 + d ln H/d ln a)`), the growth equation is
`(pD′)′ = (3/2)pΩ_m(1 − ξ/6)D`, its case `ξ = 0` is `(pD_Λ′)′ = (3/2)pΩ_mD_Λ`.

* `wronskian_derivative`: `W = D_ΛD′ − DD_Λ′` obeys `(pW)′ = −(1/4)pΩ_mξDD_Λ`.
* `ratio_antitone`: if `pW = 0` at the start and `p, D, D_Λ > 0`, `ξ, Ω_m ≥ 0` on an interval, then `pW ≤ 0`
  and `D/D_Λ` is antitone there: the ratio decreases from one toward low redshift, at all orders in `ξ₀`.
-/

@[expose] public section

open Set Filter Topology

namespace QEG.PaperVN.GrowthN

/-- **The Wronskian identity** (pointwise). -/
theorem wronskian_derivative {p D DL dD dDL pdD' pdDL' Om xi : ℝ}
    (h1 : pdD' = 3 / 2 * p * Om * (1 - xi / 6) * D) (h2 : pdDL' = 3 / 2 * p * Om * DL) :
    (DL * pdD' + dDL * (p * dD)) - (D * pdDL' + dD * (p * dDL)) = -(1 / 4) * p * Om * xi * D * DL := by
  rw [h1, h2]; ring

/-- **Growth is suppressed**: with `(pW)′ ≤ 0` and `pW = 0` at `x₀`, the ratio `D/D_Λ` is antitone. -/
theorem ratio_antitone {p D DL W pW' : ℝ → ℝ} {x₀ x₁ : ℝ}
    (hpW : ∀ x ∈ Icc x₀ x₁, HasDerivAt (fun y => p y * W y) (pW' x) x)
    (hneg : ∀ x ∈ Icc x₀ x₁, pW' x ≤ 0) (h0 : p x₀ * W x₀ = 0)
    (hp : ∀ x ∈ Icc x₀ x₁, 0 < p x) (_hDL : ∀ x ∈ Icc x₀ x₁, 0 < DL x)
    (hratio : ∀ x ∈ Icc x₀ x₁, HasDerivAt (fun y => D y / DL y) (W x / DL x ^ 2) x) :
    AntitoneOn (fun y => D y / DL y) (Icc x₀ x₁) := by
  have hanti : AntitoneOn (fun y => p y * W y) (Icc x₀ x₁) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hpW x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hpW x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hpW x (interior_subset hx)).deriv]; exact hneg x (interior_subset hx))
  have hWle : ∀ x ∈ Icc x₀ x₁, W x ≤ 0 := by
    intro x hx
    have h := hanti (left_mem_Icc.2 (le_trans hx.1 hx.2)) hx hx.1
    simp only [h0] at h
    have hpx := hp x hx
    by_contra hc; push Not at hc
    have : 0 < p x * W x := mul_pos hpx hc
    linarith
  exact antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (hratio x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hratio x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hratio x (interior_subset hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (hWle x (interior_subset hx)) (sq_nonneg _))

/-- **The growing contrast stays positive**: if `(pD′)′ = cD` with `c ≥ 0`, `p > 0`, `D(x₀) > 0` and
`D′(x₀) ≥ 0`, then `D ≥ D(x₀) > 0` for all `x ≥ x₀` (`pD′` increases while `D > 0`). -/
theorem contrast_positive {p D dD c : ℝ → ℝ} {x₀ : ℝ} (hp : ∀ x, 0 < p x) (hc : ∀ x, 0 ≤ c x)
    (hD : ∀ x, HasDerivAt D (dD x) x) (hq : ∀ x, HasDerivAt (fun y => p y * dD y) (c x * D x) x)
    (hD0 : 0 < D x₀) (hq0 : 0 ≤ p x₀ * dD x₀) : ∀ x, x₀ ≤ x → D x₀ ≤ D x := by
  set s : Set ℝ := {x | D x₀ ≤ D x ∧ 0 ≤ p x * dD x}
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun x => (hD x).continuousAt
  have hqc : Continuous (fun y => p y * dD y) :=
    continuous_iff_continuousAt.2 fun x => (hq x).continuousAt
  intro x hx
  have key : Icc x₀ x ⊆ s := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ⟨le_rfl, hq0⟩ ?_
    · exact ((isClosed_le continuous_const hDc).inter (isClosed_le continuous_const hqc)).inter isClosed_Icc
    · rintro y ⟨⟨hy1, hy2⟩, -⟩
      have hDy : 0 < D y := lt_of_lt_of_le hD0 hy1
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
        (hDc.continuousAt.eventually (lt_mem_nhds hDy) : ∀ᶠ z in 𝓝 y, 0 < D z)
      have hsub : Icc y (y + ε / 2) ⊆ s := by
        have hpos : ∀ z ∈ Icc y (y + ε / 2), 0 < D z := fun z hz => hball (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hz.1, hz.2])
        have hqmono : MonotoneOn (fun z => p z * dD z) (Icc y (y + ε / 2)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _) hqc.continuousOn
            (fun z _ => (hq z).differentiableAt.differentiableWithinAt)
            (fun z hz => by rw [(hq z).deriv]; exact mul_nonneg (hc z) (hpos z (interior_subset hz)).le)
        have hqnn : ∀ z ∈ Icc y (y + ε / 2), 0 ≤ p z * dD z := fun z hz =>
          le_trans hy2 (hqmono (left_mem_Icc.2 (by linarith)) hz hz.1)
        have hdnn : ∀ z ∈ Icc y (y + ε / 2), 0 ≤ dD z := fun z hz => by
          have := hqnn z hz
          by_contra h; push Not at h
          have : p z * dD z < 0 := mul_neg_of_pos_of_neg (hp z) h
          linarith
        have hDmono : MonotoneOn D (Icc y (y + ε / 2)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _) hDc.continuousOn
            (fun z _ => (hD z).differentiableAt.differentiableWithinAt)
            (fun z hz => by rw [(hD z).deriv]; exact hdnn z (interior_subset hz))
        intro z hz
        exact ⟨le_trans hy1 (hDmono (left_mem_Icc.2 (by linarith)) hz hz.1), hqnn z hz⟩
      exact mem_of_superset (Icc_mem_nhdsGT (by linarith)) hsub
  exact (key ⟨hx, le_rfl⟩).1

end QEG.PaperVN.GrowthN
