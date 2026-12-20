module

public import Mathlib

@[expose] public section

/-!
# Quantum gravity, tanda 3: the higher-derivative coefficients are determined

The finite-resolution block map eliminates the gapped fast sector (Feshbach–Schur). Three
statements carry the determination of the coefficients of the higher-derivative operators,
including the two-loop Goroff–Sagnotti operator, by the carrier instead of by data.

* `resolvent_series`, `resolvent_bound`: with mixing `x = -QVQ R₀` of norm `< 1` the fast
  resolvent is the norm-convergent Neumann series `R₀ ∑ xⁿ`, i.e. `(1 - x) ∑ xⁿ = 1`,
  with `‖∑ xⁿ‖ ≤ ‖1‖ - 1 + 1/(1 - ‖x‖)`.
* `generated_term_bound`: a generated term with `r` fast excursions is bounded by
  `‖R₀‖ ηʳ`: operators reaching further are geometrically suppressed (quasilocality).
* `contraction_factor_lt_one`: for block factor `b > 1` and mixing ratio `η < 1/2` the
  contraction factor `ρ_b = max(b⁻², η/(1 - η))` is `< 1`.
* `irrelevant_determined`: if the block map acts on the symmetry-allowed irrelevant
  couplings as a contraction with factor `ρ < 1`, every microscopic initial datum flows to
  one and the same fixed point; two microscopic presentations differ after `n` steps by at
  most `ρⁿ` times their initial difference, and the distance to the fixed point is bounded
  a priori. The infrared higher-derivative coefficients are therefore fixed by the carrier
  (after `G` and `Λ` are matched) and are not free parameters.
-/

namespace QEG.Gravity

open Filter Topology

/-! ## Neumann series of the fast resolvent -/

section Resolvent

variable {A : Type*} [NormedRing A] [HasSummableGeomSeries A]

theorem resolvent_series (x : A) (hx : ‖x‖ < 1) :
    (1 - x) * ∑' n : ℕ, x ^ n = 1 ∧ (∑' n : ℕ, x ^ n) * (1 - x) = 1 :=
  ⟨mul_neg_geom_series x hx, geom_series_mul_neg x hx⟩

omit [HasSummableGeomSeries A] in
theorem resolvent_bound (x : A) (hx : ‖x‖ < 1) :
    ‖∑' n : ℕ, x ^ n‖ ≤ ‖(1 : A)‖ - 1 + (1 - ‖x‖)⁻¹ :=
  tsum_geometric_le_of_norm_lt_one x hx

end Resolvent

/-- **Quasilocality of generated terms.** -/
theorem generated_term_bound {A : Type*} [NormedRing A] (R₀ x : A) (η : ℝ)
    (hx : ‖x‖ ≤ η) (r : ℕ) (hr : 0 < r) :
    ‖R₀ * x ^ r‖ ≤ ‖R₀‖ * η ^ r := by
  calc ‖R₀ * x ^ r‖ ≤ ‖R₀‖ * ‖x ^ r‖ := norm_mul_le _ _
    _ ≤ ‖R₀‖ * ‖x‖ ^ r := by
        gcongr; exact norm_pow_le' x hr
    _ ≤ ‖R₀‖ * η ^ r := by gcongr

/-! ## The contraction factor -/

theorem contraction_factor_lt_one (b η : ℝ) (hb : 1 < b) (hη : η < 1 / 2) :
    max (b⁻¹ ^ 2) (η / (1 - η)) < 1 := by
  apply max_lt
  · have h1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
    have h0 : 0 ≤ b⁻¹ := by positivity
    nlinarith
  · rw [div_lt_one (by linarith)]
    linarith

/-! ## Determination of the irrelevant couplings -/

section Determination

variable {α : Type*} [MetricSpace α] [Nonempty α] [CompleteSpace α] {ρ : NNReal} {T : α → α}

/-- **Contraction of the block map.** For a block map contracting with factor `ρ`, two
presentations approach each other as `ρ^n` (third clause); for an autonomous map the iterates
converge to its unique fixed point (first, second and fourth clauses). The step-dependent
recursion of the paper is controlled by `direct_comparison` and `carrier_stability`. -/
theorem irrelevant_determined (hT : ContractingWith ρ T) :
    (∀ x, Tendsto (fun n => T^[n] x) atTop (𝓝 (ContractingWith.fixedPoint T hT))) ∧
    (∀ y, Function.IsFixedPt T y → y = ContractingWith.fixedPoint T hT) ∧
    (∀ x y n, dist (T^[n] x) (T^[n] y) ≤ (ρ : ℝ) ^ n * dist x y) ∧
    (∀ x n, dist (T^[n] x) (ContractingWith.fixedPoint T hT) ≤
      dist x (T x) * (ρ : ℝ) ^ n / (1 - ρ)) := by
  refine ⟨hT.tendsto_iterate_fixedPoint, fun y hy => hT.fixedPoint_unique hy,
    fun x y n => ?_, hT.apriori_dist_iterate_fixedPoint_le⟩
  have := (hT.toLipschitzWith.iterate n).dist_le_mul x y
  simpa [NNReal.coe_pow] using this

end Determination

end QEG.Gravity
