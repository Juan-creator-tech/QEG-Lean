module

public import QEG.PaperIII.TraceShear

/-!
# Paper III, Supplementary Lemma S5.9 (unit-source trace vertex) and Corollary 7.6 (spatial dimension)

* `binomial_vertex`: the mixed coefficient of `(a + y)⁴` is `6 = 2·3`, so `¼u(τ₀/√n + y)⁴` has the vertex
  `(3u/2n) τ₀² y²`: the factor `3 = C(4,2)/2`, independent of the dimension.
* `trace_weight`: in `d` dimensions the unit trace vector `b = d^{−1/2} I` has `(tr b)² = d`, the slot `ρ = |I₁(b)|²`.
* `unit_source_vertex`: with `s₀ = √3 τ₀`, `(3u/2n) τ₀² = (u/2n) s₀²`.
* `reparam_invariant`: a passive rescaling acts by `λ` and `λ⁻¹` on the two legs, leaving the matrix element.
* `return_dimension_chain`: the slot fixed by the coupling is `d`, the one fixed by the second-depth vertex is `3`
  (`ρ² = 3² = 9`, the trace equation `2ρ² = 18`); they agree iff `d = 3`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII

theorem binomial_vertex (a y : ℝ) :
    (a + y) ^ 4 = a ^ 4 + 4 * a ^ 3 * y + (2 * 3) * a ^ 2 * y ^ 2 + 4 * a * y ^ 3 + y ^ 4 ∧
      (Nat.choose 4 2 : ℝ) / 2 = 3 := by
  refine ⟨by ring, by norm_num [Nat.choose]⟩

theorem trace_weight (d : ℕ) (hd : 0 < d) :
    (trace ((Real.sqrt d)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) ^ 2 = d := by
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have h : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp
  rw [Real.sq_sqrt h.le]

theorem unit_source_vertex (u n τ₀ : ℝ) :
    3 * u / (2 * n) * τ₀ ^ 2 = u / (2 * n) * (Real.sqrt 3 * τ₀) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

theorem reparam_invariant (lam m : ℝ) (hl : lam ≠ 0) : lam⁻¹ * (m * lam) = m := by field_simp

/-- **Corollary 7.6 on the derived numbers**: the coupling slot is `ρ = d` (`trace_weight`), the second-depth slot is
the binomial vertex factor `3` (`binomial_vertex`), with trace equation `2ρ² = 18`; they agree iff `d = 3`. -/
theorem return_dimension_chain (d : ℕ) (hd : 0 < d) :
    let ρ := (trace ((Real.sqrt d)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))) ^ 2
    ρ = d ∧ 2 * ((Nat.choose 4 2 : ℝ) / 2) ^ 2 = 18 ∧ (ρ = (Nat.choose 4 2 : ℝ) / 2 ↔ d = 3) := by
  intro ρ
  have h1 : ρ = d := trace_weight d hd
  have h3 := (binomial_vertex 0 0).2
  refine ⟨h1, by rw [h3]; norm_num, ?_⟩
  rw [h1, h3]; constructor
  · intro h; exact_mod_cast h
  · intro h; subst h; norm_num

end QEG.PaperIII
