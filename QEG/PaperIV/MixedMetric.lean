module

public import Mathlib

/-!
# Paper IV: the mixed metric–phase response of the Maxwell action

Proposition `prop:qegIVR0MixedMetric`. The response
`D_G D_a S_EM[h, β] = -K∫[½tr_G(h) f^{μν} - h^μ_λ f^{λν} - h^ν_λ f^{μλ}] ∇_μβ_ν μ_G`
is assembled from three pointwise facts, formalized here on `4 × 4` matrices:

* `triple`, `raise`, `raise_deriv`: with `δ(G⁻¹) = -G⁻¹hG⁻¹` the raised field strength
  `f♯ = G⁻¹fG⁻¹` varies by `-(G⁻¹h)f♯ - f♯(hG⁻¹)`;
* `christoffel_free`: an antisymmetric `f♯` against a connection symmetric in its lower indices
  gives zero, so `f^{μν}∇_μβ_ν = f^{μν}∂_μβ_ν` and the first variation in `a` carries no Christoffel
  symbol;
* `conformal_bracket`: for `h = λG` the bracket is `2λf♯ - λf♯ - λf♯ = 0` in four dimensions;
  `raise_zero`: the response vanishes at `f = 0`.

The volume variation `δμ_G = ½tr_G(h)μ_G` (Jacobi's formula) is standard.
-/

@[expose] public section

namespace QEG.PaperIV.MixedMetric

open Matrix

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The raised field strength `f^{μν} = G^{μα} f_{αβ} G^{βν}`. -/
def raise (Gi F : M4) : M4 := Gi * F * Gi

theorem triple (A B C : M4) (μ ν : Fin 4) :
    (A * B * C) μ ν = ∑ α, ∑ β, A μ α * B α β * C β ν := by
  simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]

/-- **Variation of the raised field strength** (Prop. `prop:qegIVR0MixedMetric`, proof): along a
path of inverse metrics with `δ(G⁻¹) = -G⁻¹hG⁻¹` (entrywise), the raised field strength varies by
`δf^{μν} = -h^μ{}_λ f^{λν} - f^{μλ} h_λ{}^ν`, i.e. `-(G⁻¹h) f♯ - f♯ (hG⁻¹)`. -/
theorem raise_deriv (Gi : ℝ → M4) (F h : M4)
    (hinv : ∀ i j, HasDerivAt (fun t => Gi t i j) (-(Gi 0 * h * Gi 0) i j) 0) (μ ν : Fin 4) :
    HasDerivAt (fun t => raise (Gi t) F μ ν)
      ((-(Gi 0 * h) * raise (Gi 0) F - raise (Gi 0) F * (h * Gi 0)) μ ν) 0 := by
  have e : (fun t => raise (Gi t) F μ ν) = fun t => ∑ α, ∑ β, Gi t μ α * F α β * Gi t β ν := by
    funext t; exact triple _ _ _ μ ν
  rw [e]
  have hd : HasDerivAt (fun t => ∑ α, ∑ β, Gi t μ α * F α β * Gi t β ν)
      (∑ α, ∑ β, ((-(Gi 0 * h * Gi 0) μ α) * F α β * Gi 0 β ν +
        Gi 0 μ α * F α β * (-(Gi 0 * h * Gi 0) β ν))) 0 := by
    apply HasDerivAt.fun_sum; intro α _
    apply HasDerivAt.fun_sum; intro β _
    exact ((hinv μ α).mul_const (F α β)).mul (hinv β ν)
  convert hd using 1
  have hm : -(Gi 0 * h) * raise (Gi 0) F - raise (Gi 0) F * (h * Gi 0) =
      (-(Gi 0 * h * Gi 0)) * F * Gi 0 + Gi 0 * F * (-(Gi 0 * h * Gi 0)) := by
    simp only [raise, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]; abel
  rw [hm, Matrix.add_apply, triple, triple, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]; simp only [Matrix.neg_apply]

/-- **Conformal variations give no response** (Prop. `prop:qegIVR0MixedMetric`): in four
dimensions, for `h = λG` the bracket `½tr(G⁻¹h) f♯ - (G⁻¹h) f♯ - f♯ (hG⁻¹)` is
`2λf♯ - λf♯ - λf♯ = 0`. -/
theorem conformal_bracket (G Gi F : M4) (hGi : Gi * G = 1) (hGi' : G * Gi = 1) (lam : ℝ) :
    (1 / 2 * (Gi * (lam • G)).trace) • raise Gi F - (Gi * (lam • G)) * raise Gi F
      - raise Gi F * ((lam • G) * Gi) = 0 := by
  rw [Matrix.mul_smul, hGi, Matrix.smul_mul lam G Gi, hGi']
  simp [Matrix.trace_smul, Matrix.trace_one]
  module

/-- **No Christoffel term** (Prop. `prop:qegIVR0MixedMetric`, proof): an antisymmetric `f♯`
contracted with a connection symmetric in its lower indices gives zero, so
`f^{μν}∇_μβ_ν = f^{μν}∂_μβ_ν`. -/
theorem christoffel_free (f : M4) (hf : fᵀ = -f) (Γ : Fin 4 → M4) (hΓ : ∀ l, (Γ l)ᵀ = Γ l)
    (β : Fin 4 → ℝ) : ∑ μ, ∑ ν, f μ ν * ∑ l, Γ l μ ν * β l = 0 := by
  have key : ∀ l, ∑ μ, ∑ ν, f μ ν * Γ l μ ν = 0 := by
    intro l
    have h1 : ∑ μ, ∑ ν, f μ ν * Γ l μ ν = ∑ μ, ∑ ν, f ν μ * Γ l ν μ := Finset.sum_comm
    have h2 : ∑ μ, ∑ ν, f ν μ * Γ l ν μ = -∑ μ, ∑ ν, f μ ν * Γ l μ ν := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ν _ => ?_
      have a := congrFun (congrFun hf μ) ν
      have b := congrFun (congrFun (hΓ l) μ) ν
      simp only [transpose_apply, Matrix.neg_apply] at a b
      rw [a, b]; ring
    linarith
  calc ∑ μ, ∑ ν, f μ ν * ∑ l, Γ l μ ν * β l = ∑ μ, ∑ ν, ∑ l, f μ ν * Γ l μ ν * β l := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_; ring
    _ = ∑ μ, ∑ l, ∑ ν, f μ ν * Γ l μ ν * β l :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ l, ∑ μ, ∑ ν, f μ ν * Γ l μ ν * β l := Finset.sum_comm
    _ = ∑ l, (∑ μ, ∑ ν, f μ ν * Γ l μ ν) * β l := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
    _ = 0 := by simp [key]
/-- At `f = 0` the raised field strength, and with it the response, vanishes. -/
theorem raise_zero (Gi : M4) : raise Gi 0 = 0 := by simp [raise]

end QEG.PaperIV.MixedMetric
