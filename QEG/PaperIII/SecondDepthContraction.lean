module

public import QEG.Unification.Chain.PhaseFast

/-!
# Paper III, Supplementary Theorem S5.7 (complete second-depth scalar contraction), Lemma S5.10 (`δ₂ = 2‖w‖²`) and
Corollary 7.6 (second determination of the trace slot)

The second Feshbach term of a vertex `g τ₀² y²` on an oscillator of frequency `ω` is `−g² · pairWeight ω 0` per unit
`τ₀⁴` (`pairWeight`: squared pair matrix element over the two-quantum denominator, `pair_state`). With the trace vertex
`3u/(2n)` on the seven characters and the shear vertex `u_S/(4n)` on five components:
* `complete_second_depth`: `δu = −18 J_τ u² − (5/2) J_S u_S²`, `J_a = (2n²)⁻¹ Σ pairWeight(ω_a, 0)`;
* `bubble_zero`: at `n = 8`, `J_a(0) = (1/512) Σ ω⁻³`;
* `delta2_ray`: on the ray `u_S = (2/3)u`, `δ₂ = 18 + (10/9) J_S/J_τ`;
* `slot_closure`: the second Feshbach term in Gram form, `δ₂ = 2‖w‖²` with `‖w‖² = ρ² + (5/9) J_S/J_τ` for a trace
  slot `ρ`, holds iff `ρ = 3`, in every dimension (the bubble ratio enters both sides).
-/

@[expose] public section

open QEG.Unification.Chain Finset

namespace QEG.PaperIII

variable {ι : Type*} [Fintype ι]

/-- the second Feshbach contraction of the trace and shear vertices, per unit `¼τ₀⁴` -/
noncomputable def contraction (u uS n : ℝ) (ωτ ωS : ι → ℝ) : ℝ :=
  4 * (-(∑ σ, (3 * u / (2 * n)) ^ 2 * pairWeight (ωτ σ) 0) - 5 * ∑ σ, (uS / (4 * n)) ^ 2 * pairWeight (ωS σ) 0)

/-- the bubble sum -/
noncomputable def bubble (n : ℝ) (ω : ι → ℝ) : ℝ := 1 / (2 * n ^ 2) * ∑ σ, pairWeight (ω σ) 0

theorem complete_second_depth (u uS n : ℝ) (hn : n ≠ 0) (ωτ ωS : ι → ℝ) :
    contraction u uS n ωτ ωS = -18 * bubble n ωτ * u ^ 2 - 5 / 2 * bubble n ωS * uS ^ 2 := by
  unfold contraction bubble
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  field_simp
  ring

theorem bubble_zero (ω : ι → ℝ) (hω : ∀ σ, 0 < ω σ) :
    bubble 8 ω = 1 / 512 * ∑ σ, (ω σ)⁻¹ ^ 3 := by
  unfold bubble
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pairWeight_eq (hω σ)]
  have := (hω σ).ne'
  field_simp
  ring

theorem delta2_ray (u n : ℝ) (hu : u ≠ 0) (hn : n ≠ 0) (ωτ ωS : ι → ℝ) (hJ : bubble n ωτ ≠ 0) :
    -contraction u (2 / 3 * u) n ωτ ωS / (u ^ 2 * bubble n ωτ) = 18 + 10 / 9 * (bubble n ωS / bubble n ωτ) := by
  rw [complete_second_depth u _ n hn]
  field_simp
  ring

theorem slot_closure (ρ r : ℝ) (hρ : 0 < ρ) : 18 + 10 / 9 * r = 2 * (ρ ^ 2 + 5 / 9 * r) ↔ ρ = 3 := by
  constructor
  · intro h
    have h2 : ρ ^ 2 = 9 := by linarith
    nlinarith [sq_nonneg (ρ - 3), sq_nonneg (ρ + 3)]
  · rintro rfl; ring

end QEG.PaperIII
