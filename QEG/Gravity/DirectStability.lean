module

public import QEG.Gravity.FlowContraction
public import QEG.Gravity.CanonicalBridge

/-!
# Quantum gravity, tanda 36: direct stability of the canonical trajectory

The irrelevant couplings evolve by `r (n+1) = J (r n) + g n`, with `J` of Lipschitz constant
`1/4` and generated sources of norm at most `γ`. No Lipschitz property of the sources is needed:

* `direct_comparison`: two presentations satisfy
  `‖r n - r' n‖ ≤ (1/4)ⁿ ‖r 0 - r' 0‖ + (4/3)·2γ`;
* `geometric_quarter`: `∑_{j<n} (1/4)^(n-1-j) ≤ 4/3`;
* `direct_carrier`: at the carrier point, `γ ≤ 4 C B₀²` with `C ≤ 10³⁰`, `B₀ ≤ 7·10⁻⁴⁶`, and the
  residual `(32/3) C B₀²` is below `5.3·10⁻⁶⁰`;
* `canonical_size`, `canonical_carrier`: the canonical trajectory starts at zero and stays below
  `(4/3)γ`, below `2.7·10⁻⁶⁰` at the carrier point;
* `block_commute`: a symmetry that commutes with the Hamiltonian and with the block projector
  commutes with the fast block and with the two vertices, so the Feshbach step preserves it.
-/

@[expose] public section

namespace QEG.Gravity.DirectStability

open Finset

/-- **Geometric sum at contraction one quarter.** -/
theorem geometric_quarter (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - 1 - j) ≤ 4 / 3 := by
  have hsum : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - 1 - j) = ∑ j ∈ range n, (1 / 4 : ℝ) ^ j :=
    Finset.sum_range_reflect (fun j => (1 / 4 : ℝ) ^ j) n
  rw [hsum, geom_sum_eq (by norm_num)]
  have : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

section Comparison

variable {X : Type*} [NormedAddCommGroup X]

/-- **Direct comparison of two presentations.** With `J` of Lipschitz constant `1/4` and
sources of norm at most `γ`, `‖r n - r' n‖ ≤ (1/4)ⁿ ‖r 0 - r' 0‖ + (4/3)(2γ)`. -/
theorem direct_comparison (J : X → X) (hJ : ∀ x y, ‖J x - J y‖ ≤ (1 / 4) * ‖x - y‖)
    (g g' : ℕ → X) (γ : ℝ) (hg : ∀ j, ‖g j‖ ≤ γ) (hg' : ∀ j, ‖g' j‖ ≤ γ) (r r' : ℕ → X)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (hr' : ∀ n, r' (n + 1) = J (r' n) + g' n) (n : ℕ) :
    ‖r n - r' n‖ ≤ (1 / 4) ^ n * ‖r 0 - r' 0‖ + 4 / 3 * (2 * γ) := by
  have hd : ∀ j, ‖g j - g' j‖ ≤ 2 * γ := fun j => by
    calc ‖g j - g' j‖ ≤ ‖g j‖ + ‖g' j‖ := norm_sub_le _ _
      _ ≤ γ + γ := add_le_add (hg j) (hg' j)
      _ = 2 * γ := by ring
  have hγ : 0 ≤ γ := le_trans (norm_nonneg _) (hg 0)
  have key := FlowContraction.trajectory_comparison J (1 / 4) (by norm_num) hJ g g'
    (fun _ => 2 * γ) hd r r' hr hr' n
  have hs : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - 1 - j) * (2 * γ) ≤ 4 / 3 * (2 * γ) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (geometric_quarter n) (by positivity)
  linarith

end Comparison

/-- **Residual at the carrier point.** `(4/3)·2·(4 C B₀²) < 5.3·10⁻⁶⁰` for `C ≤ 10³⁰`,
`B₀ ≤ 7·10⁻⁴⁶`. -/
theorem direct_carrier (C B₀ : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 1e30) (hB0 : 0 ≤ B₀)
    (hB : B₀ ≤ 7e-46) : 4 / 3 * (2 * (4 * C * B₀ ^ 2)) < 5.3e-60 := by
  have hB2 : B₀ ^ 2 ≤ (7e-46) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have : C * B₀ ^ 2 ≤ 1e30 * (7e-46) ^ 2 := mul_le_mul hC hB2 (by positivity) (by norm_num)
  have h0 : 0 ≤ C * B₀ ^ 2 := by positivity
  have h : (32 / 3 : ℝ) * (1e30 * (7e-46) ^ 2) < 5.3e-60 := by norm_num
  nlinarith

section Canonical

variable {X : Type*} [NormedAddCommGroup X]

/-- **Size of the canonical trajectory.** With `J 0 = 0`, `J` of Lipschitz constant `1/4`,
`r 0 = 0` and sources of norm at most `γ`, every `‖r n‖ ≤ (4/3) γ`. -/
theorem canonical_size (J : X → X) (hJ : ∀ x y, ‖J x - J y‖ ≤ (1 / 4) * ‖x - y‖)
    (hJ0 : J 0 = 0) (g : ℕ → X) (γ : ℝ) (hg : ∀ j, ‖g j‖ ≤ γ) (r : ℕ → X) (hr0 : r 0 = 0)
    (hr : ∀ n, r (n + 1) = J (r n) + g n) (n : ℕ) : ‖r n‖ ≤ 4 / 3 * γ := by
  have hγ : 0 ≤ γ := le_trans (norm_nonneg _) (hg 0)
  have key := FlowContraction.trajectory_comparison J (1 / 4) (by norm_num) hJ g (fun _ => 0)
    (fun _ => γ) (fun j => by simpa using hg j) r (fun _ => 0) hr
    (fun _ => by simp [hJ0]) n
  simp only [sub_zero, hr0, norm_zero, mul_zero, zero_add] at key
  have hs : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - 1 - j) * γ ≤ 4 / 3 * γ := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (geometric_quarter n) hγ
  linarith

end Canonical

/-- **Canonical coefficients at the carrier point.** `(4/3)(4 C B₀²) < 2.7·10⁻⁶⁰` for
`C ≤ 10³⁰`, `B₀ ≤ 7·10⁻⁴⁶`. -/
theorem canonical_carrier (C B₀ : ℝ) (hC0 : 0 ≤ C) (hC : C ≤ 1e30) (hB0 : 0 ≤ B₀)
    (hB : B₀ ≤ 7e-46) : 4 / 3 * (4 * C * B₀ ^ 2) < 2.7e-60 := by
  have hB2 : B₀ ^ 2 ≤ (7e-46) ^ 2 := pow_le_pow_left₀ hB0 hB 2
  have : C * B₀ ^ 2 ≤ 1e30 * (7e-46) ^ 2 := mul_le_mul hC hB2 (by positivity) (by norm_num)
  have h0 : 0 ≤ C * B₀ ^ 2 := by positivity
  have h : (16 / 3 : ℝ) * (1e30 * (7e-46) ^ 2) < 2.7e-60 := by norm_num
  nlinarith

section Ring

variable {𝓡 : Type*} [Ring 𝓡]

/-- **The block projector carries the symmetry to the blocks.** If `u` commutes with the
Hamiltonian `H` and with the retained projector `P`, it commutes with the fast block
`(1-P) H (1-P)` and with the vertices `P H (1-P)` and `(1-P) H P`. -/
theorem block_commute (u H P : 𝓡) (hH : u * H = H * u) (hP : u * P = P * u) :
    u * ((1 - P) * H * (1 - P)) = (1 - P) * H * (1 - P) * u ∧
      u * (P * H * (1 - P)) = P * H * (1 - P) * u ∧
      u * ((1 - P) * H * P) = (1 - P) * H * P * u := by
  have hQ : u * (1 - P) = (1 - P) * u := by rw [mul_sub, sub_mul, mul_one, one_mul, hP]
  refine ⟨?_, ?_, ?_⟩
  · calc u * ((1 - P) * H * (1 - P)) = u * (1 - P) * H * (1 - P) := by noncomm_ring
      _ = (1 - P) * (u * H) * (1 - P) := by rw [hQ]; noncomm_ring
      _ = (1 - P) * H * (u * (1 - P)) := by rw [hH]; noncomm_ring
      _ = (1 - P) * H * (1 - P) * u := by rw [hQ]; noncomm_ring
  · calc u * (P * H * (1 - P)) = u * P * H * (1 - P) := by noncomm_ring
      _ = P * (u * H) * (1 - P) := by rw [hP]; noncomm_ring
      _ = P * H * (u * (1 - P)) := by rw [hH]; noncomm_ring
      _ = P * H * (1 - P) * u := by rw [hQ]; noncomm_ring
  · calc u * ((1 - P) * H * P) = u * (1 - P) * H * P := by noncomm_ring
      _ = (1 - P) * (u * H) * P := by rw [hQ]; noncomm_ring
      _ = (1 - P) * H * (u * P) := by rw [hH]; noncomm_ring
      _ = (1 - P) * H * P * u := by rw [hP]; noncomm_ring

end Ring

end QEG.Gravity.DirectStability
