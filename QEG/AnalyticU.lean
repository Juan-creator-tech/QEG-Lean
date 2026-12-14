module

public import Mathlib

@[expose] public section

/-!
# QEG, Paper I, Theorem 6.2: an analytic homogeneous symbol is a monomial

`Pole.homogeneous_monomial` proved the statement for polynomial symbols. Here it is
proved for analytic symbols, the case of the paper, and for any real degree:

* `analytic_everywhere`: a homogeneous function analytic at `0` is analytic everywhere.
* `iteratedDeriv_zero_of_ne`: its derivatives at `0` vanish except in the degree.
* `zero_of_eventually`: a homogeneous function vanishing near `0` vanishes.
* `homogeneous_analytic`: an analytic function with `f(λ q) = λ^r f(q)` for all `λ > 0`
  is zero, or `r = m` is a natural number and `f = c q^m`.
* `U_constant`: if `Φ(q) = q U(q)` with `U` analytic at `0`, `U(0) ≠ 0`, and `Φ` is
  homogeneous of some degree (the dilation of the unmarked substrate), then `U` is
  constant.
-/

namespace QEG.AnalyticU

open Filter Topology

/-- Homogeneity of degree `r` under the dilations `q ↦ λ q`, `λ > 0`. -/
def Homogeneous (f : ℝ → ℝ) (r : ℝ) : Prop := ∀ l : ℝ, 0 < l → ∀ q, f (l * q) = l ^ r * f q

/-- A point `q` is brought into the ball of radius `ε` by the dilation
`l = ε / (2 (|q| + 1))`. -/
theorem shrink {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    0 < ε / (2 * (|q| + 1)) ∧ dist (ε / (2 * (|q| + 1)) * q) 0 < ε := by
  have hpos : 0 < 2 * (|q| + 1) := by positivity
  refine ⟨div_pos hε hpos, ?_⟩
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (div_pos hε hpos)]
  have h1 : |q| / (2 * (|q| + 1)) < 1 := by
    rw [div_lt_one hpos]; linarith [abs_nonneg q]
  calc ε / (2 * (|q| + 1)) * |q| = ε * (|q| / (2 * (|q| + 1))) := by ring
    _ < ε * 1 := mul_lt_mul_of_pos_left h1 hε
    _ = ε := mul_one ε

variable {f : ℝ → ℝ} {r : ℝ}

/-- **A homogeneous function vanishing near `0` vanishes.** -/
theorem zero_of_eventually (hf : Homogeneous f r) (h0 : ∀ᶠ z in 𝓝 0, f z = 0) : f = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h0
  funext q
  obtain ⟨hl, hq⟩ := shrink hε q
  have h := hf _ hl q
  rw [hball hq] at h
  rcases mul_eq_zero.mp h.symm with h' | h'
  · exact absurd h' (Real.rpow_pos_of_pos hl r).ne'
  · exact h'

/-- **A homogeneous function analytic at `0` is analytic everywhere.** -/
theorem analytic_everywhere (hf : Homogeneous f r) (ha : AnalyticAt ℝ f 0) :
    AnalyticOnNhd ℝ f Set.univ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ha.eventually_analyticAt
  intro q _
  obtain ⟨hl, hq⟩ := shrink hε q
  set l := ε / (2 * (|q| + 1))
  have hlin : AnalyticAt ℝ (fun z : ℝ => l * z) q := analyticAt_const.mul analyticAt_id
  have hA : AnalyticAt ℝ (fun z => f (l * z)) q := (hball hq).comp hlin
  have heq : f = fun z => l ^ (-r) * f (l * z) := by
    funext z
    rw [hf l hl z, ← mul_assoc, ← Real.rpow_add hl, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [heq]
  exact analyticAt_const.mul hA

/-- **The derivatives at `0` vanish outside the degree.** -/
theorem iteratedDeriv_zero_of_ne (hf : Homogeneous f r) (ha : AnalyticAt ℝ f 0) (k : ℕ)
    (hk : (k : ℝ) ≠ r) : iteratedDeriv k f 0 = 0 := by
  have hcd : ContDiff ℝ k f := (analytic_everywhere hf ha).contDiff
  have h1 := congrFun (iteratedDeriv_comp_const_mul hcd 2) 0
  have heq : (fun x => f (2 * x)) = fun x => (2 : ℝ) ^ r * f x := funext (hf 2 two_pos)
  rw [heq, iteratedDeriv_const_mul_field, mul_zero] at h1
  have h2 : (2 : ℝ) ^ r ≠ (2 : ℝ) ^ k := by
    intro h
    rw [← Real.rpow_natCast] at h
    apply hk
    have a1 := (Real.rpow_le_rpow_left_iff one_lt_two).mp h.le
    have a2 := (Real.rpow_le_rpow_left_iff one_lt_two).mp h.ge
    linarith
  have h3 : ((2 : ℝ) ^ r - 2 ^ k) * iteratedDeriv k f 0 = 0 := by rw [sub_mul, h1, sub_self]
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)

/-- All derivatives at `0` vanish: the function vanishes. -/
theorem zero_of_derivs (hf : Homogeneous f r) (ha : AnalyticAt ℝ f 0)
    (hder : ∀ i, iteratedDeriv i f 0 = 0) : f = 0 := by
  have htop : analyticOrderAt f 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun i _ => hder i
  exact zero_of_eventually hf (analyticOrderAt_eq_top.mp htop)

/-- **Theorem 6.2 for analytic symbols.** An analytic homogeneous function of degree `r`
is zero, or `r` is a natural number `m` and the function is `c q^m`. -/
theorem homogeneous_analytic (hf : Homogeneous f r) (ha : AnalyticAt ℝ f 0) :
    f = 0 ∨ ∃ m : ℕ, (m : ℝ) = r ∧ ∃ c : ℝ, f = fun q => c * q ^ m := by
  by_cases hr : ∃ m : ℕ, (m : ℝ) = r
  · obtain ⟨m, hm⟩ := hr
    right
    refine ⟨m, hm, iteratedDeriv m f 0 / m.factorial, ?_⟩
    set c := iteratedDeriv m f 0 / m.factorial
    set g : ℝ → ℝ := fun q => f q - c * q ^ m with hgdef
    have hg : Homogeneous g r := by
      intro l hl q
      simp only [g, hf l hl q, mul_pow]
      rw [← hm, Real.rpow_natCast]; ring
    have hpa : AnalyticAt ℝ (fun q : ℝ => c * q ^ m) 0 :=
      analyticAt_const.mul (analyticAt_id.pow m)
    have hga : AnalyticAt ℝ g 0 := ha.sub hpa
    have hcd : ContDiff ℝ ⊤ f := (analytic_everywhere hf ha).contDiff
    have hder : ∀ i, iteratedDeriv i g 0 = 0 := by
      intro i
      have hsub : iteratedDeriv i g 0 =
          iteratedDeriv i f 0 - iteratedDeriv i (fun q : ℝ => c * q ^ m) 0 := by
        have e : g = f - fun q : ℝ => c * q ^ m := rfl
        rw [e]
        exact iteratedDeriv_sub (hcd.contDiffAt.of_le le_top)
          ((contDiff_const.mul (contDiff_id.pow m)).contDiffAt.of_le le_top)
      rw [hsub, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases him : i = m
      · subst him
        simp only [if_true, c]
        have : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
        field_simp
        ring
      · rw [if_neg him, Nat.cast_zero, mul_zero, sub_zero]
        apply iteratedDeriv_zero_of_ne hf ha
        rw [← hm]; exact_mod_cast him
    have h0 := zero_of_derivs hg hga hder
    funext q
    have := congrFun h0 q
    simp only [g, Pi.zero_apply] at this
    linarith
  · left
    push Not at hr
    exact zero_of_derivs hf ha fun i => iteratedDeriv_zero_of_ne hf ha i (hr i)

/-- **`U` is constant.** If the symbol is `Φ(q) = q U(q)` with `U` analytic at `0` and
`U(0) ≠ 0` (one simple zero), and the dilation of the unmarked substrate makes `Φ`
homogeneous of some degree, then `U` is constant. -/
theorem U_constant (U : ℝ → ℝ) (hU : AnalyticAt ℝ U 0) (hU0 : U 0 ≠ 0)
    (hhom : ∃ r, Homogeneous (fun q => q * U q) r) : ∀ q, U q = U 0 := by
  obtain ⟨r, hr⟩ := hhom
  set Φ : ℝ → ℝ := fun q => q * U q
  have hΦa : AnalyticAt ℝ Φ 0 := analyticAt_id.mul hU
  have hd : iteratedDeriv 1 Φ 0 = U 0 := by
    rw [iteratedDeriv_one]
    have h := (hasDerivAt_id (0 : ℝ)).mul hU.differentiableAt.hasDerivAt
    simp only [id, one_mul, zero_mul, add_zero] at h
    exact h.deriv
  rcases homogeneous_analytic hr hΦa with h0 | ⟨m, -, c, hc⟩
  · exfalso
    have : iteratedDeriv 1 Φ 0 = 0 := by
      show iteratedDeriv 1 Φ 0 = 0
      have e : Φ = 0 := h0
      rw [e]; simp
    rw [hd] at this; exact hU0 this
  · have hd' : iteratedDeriv 1 Φ 0 = c * (if 1 = m then (m.factorial : ℝ) else 0) := by
      have e : Φ = fun q => c * q ^ m := hc
      rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      split_ifs <;> simp
    rw [hd] at hd'
    by_cases h1 : 1 = m
    · subst h1
      simp only [if_true, Nat.factorial_one, Nat.cast_one, mul_one] at hd'
      intro q
      by_cases hq : q = 0
      · rw [hq]
      · have := congrFun hc q
        simp only [Φ, pow_one] at this
        rw [hd']
        exact mul_left_cancel₀ hq (by rw [this]; ring)
    · rw [if_neg h1, mul_zero] at hd'
      exact absurd hd' hU0

end QEG.AnalyticU
