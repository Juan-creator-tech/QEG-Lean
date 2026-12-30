module

public import Mathlib

/-!
# Paper V, Theorem 13.2: the pieces not already in `PaperV/Cosmology` and `PaperV/Partials4`

* `ray_scalar`: a linear map of the one-dimensional source ray is multiplication by its value on
  the unit source, so every determination acts on the ray by a scalar `r_X` (item (a));
* `mixed_split`, `mixed_limit` (item (c)): for a partition `J = Σ J_i` the mixed elements
  `½Σ_{i≠j}⟨J_i, C₀J_j⟩` equal `½⟨J, C₀J⟩` minus the diagonal; when the diagonal is bounded by a
  quantity tending to zero with the diameter of the pieces, the mixed elements tend to `U_form`.

Proposition 13.23 (exterior reading of a primitive one-quantum vertex), beyond
`QEG.PaperV.exterior_vertex`:

* `amplitude_ratio_limit`: the one-quantum amplitudes `β e^{-β²/2}` of a configuration jump
  (displacement-operator matrix element, CITED) with `β_X = c_X δQ` have ratio tending to `c_e/c_f`
  as `δQ → 0`, so to leading order the ratio is that of the `β`;
* `impulse_scaling`: a fixed impulse has amplitude `(δP/ħ)(ħ/(2Mω))^{1/2}`, which scales as
  `σ^{-1/4}`, the excluded alternative.
-/

@[expose] public section

namespace QEG.PaperVN.Readout

open Filter Topology Finset

theorem ray_scalar (f : ℝ →ₗ[ℝ] ℝ) (Q : ℝ) : f Q = f 1 * Q := by
  rw [show Q = Q • (1 : ℝ) by simp, map_smul, smul_eq_mul]; ring

/-- The sum over a partition of the bilinear form, split into diagonal and mixed elements. -/
theorem mixed_split {n : ℕ} (B : Fin n → Fin n → ℝ) :
    (1 / 2) * ∑ i, ∑ j ∈ univ.erase i, B i j =
      (1 / 2) * ∑ i, ∑ j, B i j - (1 / 2) * ∑ i, B i i := by
  have : ∀ i, ∑ j ∈ univ.erase i, B i j = ∑ j, B i j - B i i := fun i => by
    rw [← Finset.sum_erase_add _ _ (mem_univ i)]; ring
  simp_rw [this, Finset.sum_sub_distrib]; ring

/-- **(c) Formation energy from resolved pieces.** Along a family of partitions indexed by the
diameter `ℓ`, with the full form `½⟨J, C₀J⟩ = U_form` for every partition and diagonal
`0 ≤ ½Σ_i⟨J_i, C₀J_i⟩ ≤ D ℓ` with `D ℓ → 0`, the mixed elements tend to `U_form`. -/
theorem mixed_limit (U : ℝ) (mixed diag D : ℝ → ℝ) (hsplit : ∀ ℓ, mixed ℓ = U - diag ℓ)
    (h0 : ∀ ℓ, 0 ≤ diag ℓ) (hD : ∀ ℓ, diag ℓ ≤ D ℓ) (hlim : Tendsto D (𝓝 0) (𝓝 0)) :
    Tendsto mixed (𝓝 0) (𝓝 U) := by
  have hd : Tendsto diag (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim h0 hD
  have : Tendsto (fun ℓ => U - diag ℓ) (𝓝 0) (𝓝 (U - 0)) := tendsto_const_nhds.sub hd
  simpa [funext hsplit] using this

theorem amplitude_ratio_limit (ce cf : ℝ) (hf : cf ≠ 0) :
    Tendsto (fun d : ℝ => (ce * d * Real.exp (-(ce * d) ^ 2 / 2)) /
      (cf * d * Real.exp (-(cf * d) ^ 2 / 2))) (𝓝[≠] 0) (𝓝 (ce / cf)) := by
  have hcont : Tendsto (fun d : ℝ => ce / cf * (Real.exp (-(ce * d) ^ 2 / 2) /
      Real.exp (-(cf * d) ^ 2 / 2))) (𝓝 0) (𝓝 (ce / cf * (Real.exp 0 / Real.exp 0))) := by
    apply Tendsto.const_mul
    apply Tendsto.div _ _ (Real.exp_pos 0).ne'
    · exact ((Real.continuous_exp.comp (by fun_prop)).tendsto 0).trans (by simp)
    · exact ((Real.continuous_exp.comp (by fun_prop)).tendsto 0).trans (by simp)
  simp only [Real.exp_zero, div_one, mul_one] at hcont
  refine (hcont.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : d ≠ 0 := hd
  field_simp

theorem impulse_scaling (δP ħ M k σ : ℝ) (hħ : 0 < ħ) (hM : 0 < M) (hk : 0 < k) (hσ : 0 < σ) :
    δP / ħ * (ħ / (2 * M * (σ * k / M) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) =
      δP / ħ * (ħ / (2 * M * (k / M) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) * σ ^ (-(1 / 4) : ℝ) := by
  have hA : 0 < ħ / (2 * M * (k / M) ^ (1 / 2 : ℝ)) := by positivity
  have e1 : ħ / (2 * M * (σ * k / M) ^ (1 / 2 : ℝ)) =
      σ ^ (-(1 / 2) : ℝ) * (ħ / (2 * M * (k / M) ^ (1 / 2 : ℝ))) := by
    rw [mul_div_assoc σ k M, Real.mul_rpow hσ.le (by positivity), Real.rpow_neg hσ.le]
    have : 0 < σ ^ (1 / 2 : ℝ) := by positivity
    field_simp
  rw [e1, Real.mul_rpow (by positivity) hA.le, ← Real.rpow_mul hσ.le]
  norm_num; ring

end QEG.PaperVN.Readout
