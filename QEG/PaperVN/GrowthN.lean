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

open Set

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

end QEG.PaperVN.GrowthN
