module

public import QEG.PaperI.Symbol

/-!
# Paper I, Lemma «Dimension weights», exclusion of the mass term

The scale-free normal form contains no further coefficient: a mass term `μ²` added to `q_G` would
scale with a different power under the carrier dilation and would define the length `μ^{-1}`.
`mass_term_excluded`: if the symbol of the quadratic action is `z (q_G(k) + μ²)` and the action is
homogeneous under the dilation of configurations (the hypothesis of `symbol_dilation`), then
`μ² = 0`.
-/

@[expose] public section

namespace QEG.PaperI.Symbol

open MeasureTheory Matrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **No mass term in the scale-free normal form.** -/
theorem mass_term_excluded (hU : Cited.SymbolUnique V) {m : ℕ} [NeZero m]
    (D2 : (V → Fin m → ℂ) → (V → Fin m → ℂ) → ℂ) (qG : V → ℝ)
    (hq : ∀ (lam : ℝ) k, qG (lam • k) = lam ^ 2 * qG k) (k₁ : V) (hk₁ : qG k₁ = 1)
    (z μ2 : ℝ) (hz : z ≠ 0)
    (hK : HasSymbol D2 fun k => ((z * (qG k + μ2) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hKc : Continuous fun k => ((z * (qG k + μ2) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (hKb : PolyBounded fun k => ((z * (qG k + μ2) : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
    (p : ℝ) (hscale : ∀ lam : ℝ, 0 < lam → ∀ h ∈ Test V m, ∀ g ∈ Test V m,
      D2 h g = ((lam ^ p : ℝ) : ℂ) * D2 (fun v => h (lam • v)) (fun v => g (lam • v))) :
    μ2 = 0 := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  have hdil : ∀ lam : ℝ, 0 < lam → ∀ k, z * (qG (lam • k) + μ2) = lam ^ (d - p) * (z * (qG k + μ2)) := by
    intro lam hl k
    have h := congrFun (congrFun (symbol_dilation hU D2 _ hK hKc hKb p hscale hl k) 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hq0 : qG 0 = 0 := by
    have := hq 0 0; simpa using this
  by_contra hμ
  -- at `k = 0`: `z μ² = λ^{d−p} z μ²`, so `λ^{d−p} = 1`
  have h1 : ∀ lam : ℝ, 0 < lam → lam ^ (d - p) = 1 := by
    intro lam hl
    have := hdil lam hl 0
    rw [smul_zero, hq0, zero_add] at this
    have hzμ : z * μ2 ≠ 0 := mul_ne_zero hz hμ
    have : (lam ^ (d - p) - 1) * (z * μ2) = 0 := by linear_combination -this
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hzμ)
  -- at `k₁` with `λ = 2`: `z (4 + μ²) = z (1 + μ²)`
  have h2 := hdil 2 two_pos k₁
  rw [hq, hk₁, h1 2 two_pos, one_mul] at h2
  have : z * 3 = 0 := by nlinarith [h2]
  exact hz (by linarith [mul_eq_zero.mp this |>.resolve_right (by norm_num)])

end QEG.PaperI.Symbol
