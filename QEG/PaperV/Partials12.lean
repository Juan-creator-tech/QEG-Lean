module

public import Mathlib

/-!
# Paper V: intrinsic quotient measure and the cubical blocking atlas

Supp. Thm. `thm:qegfixedUVderivation` (ii), (iv): `block_decomposition`, `block_unique`,
`block_neighbour`, `metric_isometry_det`, `quotient_measure_invariant`.
-/

@[expose] public section

open Matrix MeasureTheory

namespace QEG.PaperV.Partials

/-! ## Intrinsic quotient measure and the cubical blocking atlas (Supp. Thm. `thm:qegfixedUVderivation`) -/

/-- **(ii) The cubical chart is the Haar blocking atlas**: every cell `x ∈ ℤ³` lies in exactly one
block, `x = 2b + e` with `b = ⌊x/2⌋` and `e ∈ {0,1}³`; the blocks form again the cubical lattice
`ℤ³`, and the neighbour block `b + e_j` is the block shifted by `2e_j`, so the chart is repeated
under the Haar map. -/
theorem block_decomposition (x : Fin 3 → ℤ) :
    x = (2 : ℤ) • (fun i => x i / 2) + (fun i => x i % 2) ∧ ∀ i, 0 ≤ x i % 2 ∧ x i % 2 < 2 := by
  refine ⟨?_, fun i => ⟨Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num)⟩⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  omega

theorem block_unique (x b b' : Fin 3 → ℤ) (e e' : Fin 3 → ℤ)
    (he : ∀ i, 0 ≤ e i ∧ e i < 2) (he' : ∀ i, 0 ≤ e' i ∧ e' i < 2)
    (h : (2 : ℤ) • b + e = x) (h' : (2 : ℤ) • b' + e' = x) : b = b' ∧ e = e' := by
  have hb : ∀ i, b i = b' i ∧ e i = e' i := by
    intro i
    have hi : 2 * b i + e i = x i := by have := congrFun h i; simpa using this
    have hi' : 2 * b' i + e' i = x i := by have := congrFun h' i; simpa using this
    obtain ⟨a1, a2⟩ := he i; obtain ⟨c1, c2⟩ := he' i
    omega
  exact ⟨funext fun i => (hb i).1, funext fun i => (hb i).2⟩

theorem block_neighbour (b : Fin 3 → ℤ) (j : Fin 3) (e : Fin 3 → ℤ) :
    (2 : ℤ) • (b + Pi.single j 1) + e = ((2 : ℤ) • b + e) + (2 : ℤ) • Pi.single j 1 := by
  funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **(iv) The quotient density is invariant**: a linear change of coordinates `g` that preserves the
physical kinetic metric, `gᵀ m g = m` with `det m ≠ 0` (compact phase, finite frame actions), has
`|det g| = 1`, so it preserves `√(det m) dq`. -/
theorem metric_isometry_det {n : Type*} [Fintype n] [DecidableEq n] (m g : Matrix n n ℝ)
    (hm : m.det ≠ 0) (hg : gᵀ * m * g = m) : |g.det| = 1 := by
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have h2 : g.det ^ 2 = 1 := by
    have : (g.det * g.det - 1) * m.det = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h0 | h0
    · nlinarith [h0]
    · exact absurd h0 hm
  have := abs_nonneg g.det
  nlinarith [sq_abs g.det]

/-- The Lebesgue (hence the constant-density quotient) measure is invariant under such a map. -/
theorem quotient_measure_invariant {n : Type*} [Fintype n] [DecidableEq n] (m g : Matrix n n ℝ)
    (hm : m.det ≠ 0) (hg : gᵀ * m * g = m) :
    Measure.map (Matrix.toLin' g) (volume : Measure (n → ℝ)) = volume := by
  have hd : (LinearMap.det (Matrix.toLin' g)) = g.det := LinearMap.det_toLin' g
  have h1 := metric_isometry_det m g hm hg
  have hne : LinearMap.det (Matrix.toLin' g) ≠ 0 := by
    rw [hd]; intro h; rw [h, abs_zero] at h1; norm_num at h1
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hne, hd, abs_inv, h1, inv_one]
  simp

end QEG.PaperV.Partials
