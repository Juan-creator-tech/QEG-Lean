module

public import Mathlib

/-!
# Lieb–Robinson bound for quadratic dynamics, uniform in the size of the complex

On a finite complex with a graph distance `d`, let `A` be a nearest-neighbour generator
(`A x y = 0` when `d x y > 1`) with row sums `∑_y |A x y| ≤ M`. Then `(A^k) x y = 0` for
`k < d x y`, and the propagator obeys
`|exp(tA) x y| ≤ (|t| M)^{d x y} / (d x y)! · e^{|t| M}`,
a bound that depends on `M`, `t` and the distance only, not on the number of sites.
-/

@[expose] public section

open scoped Nat
open NormedSpace

namespace QEG.Foundations.LiebRobinson

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Locality: powers below the distance do not connect the two sites. -/
theorem pow_far (d : n → n → ℕ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (A : Matrix n n ℝ)
    (hA : ∀ x y, 1 < d x y → A x y = 0) : ∀ k x y, k < d x y → (A ^ k) x y = 0
  | 0, x, y, h => by
    rw [pow_zero, Matrix.one_apply]
    split_ifs with hxy
    · subst hxy; simp [hd0] at h
    · rfl
  | k + 1, x, y, h => by
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : k < d x z
    · rw [pow_far d hd0 htri A hA k x z hz, zero_mul]
    · rw [hA z y (by have := htri x z y; omega), mul_zero]

/-- Row sums of powers are bounded by powers of the row-sum bound. -/
theorem rowsum_pow (A : Matrix n n ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ∑ y, |A x y| ≤ M) : ∀ k x, ∑ y, |(A ^ k) x y| ≤ M ^ k
  | 0, x => by
    simp only [pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  | k + 1, x => by
    calc ∑ y, |(A ^ (k + 1)) x y| = ∑ y, |∑ z, (A ^ k) x z * A z y| := by
          simp [pow_succ, Matrix.mul_apply]
      _ ≤ ∑ y, ∑ z, |(A ^ k) x z| * |A z y| := by
          refine Finset.sum_le_sum fun y _ => ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          simp [abs_mul]
      _ = ∑ z, |(A ^ k) x z| * ∑ y, |A z y| := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ z, |(A ^ k) x z| * M :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hM z) (abs_nonneg _)
      _ = (∑ z, |(A ^ k) x z|) * M := by rw [Finset.sum_mul]
      _ ≤ M ^ k * M := mul_le_mul_of_nonneg_right (rowsum_pow A M hM0 hM k x) hM0
      _ = M ^ (k + 1) := (pow_succ M k).symm

theorem entry_pow_le (A : Matrix n n ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ∑ y, |A x y| ≤ M) (k : ℕ) (x y : n) : |(A ^ k) x y| ≤ M ^ k :=
  (Finset.single_le_sum (f := fun y => |(A ^ k) x y|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ y)).trans (rowsum_pow A M hM0 hM k x)

/-- The shifted exponential weights `r^(k-d)/(k-d)!` for `k ≥ d`, zero below `d`. -/
noncomputable def shiftExp (r : ℝ) (d k : ℕ) : ℝ := if d ≤ k then r ^ (k - d) / (k - d)! else 0

theorem shiftExp_hasSum (r : ℝ) (d : ℕ) : HasSum (shiftExp r d) (Real.exp r) := by
  rw [← hasSum_nat_add_iff' d]
  have hsum0 : ∑ i ∈ Finset.range d, shiftExp r d i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp [shiftExp, show ¬ d ≤ i from by have := Finset.mem_range.1 hi; omega]
  rw [hsum0, sub_zero]
  have h : HasSum (fun j : ℕ => r ^ j / j !) (Real.exp r) := by
    have h' := expSeries_div_hasSum_exp r
    rwa [← Real.exp_eq_exp_ℝ] at h'
  refine h.congr_fun fun j => ?_
  simp [shiftExp]

theorem pow_div_fact_le (r : ℝ) (hr : 0 ≤ r) (d j : ℕ) :
    r ^ (d + j) / (d + j)! ≤ r ^ d / d ! * (r ^ j / j !) := by
  have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add d j
  have hle : ((d ! * j ! : ℕ) : ℝ) ≤ ((d + j)! : ℕ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hdvd
  rw [pow_add, div_mul_div_comm]
  push_cast at hle
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

/-- Tail of the exponential series: a sequence vanishing below `d` and dominated by
`r^k/k!` sums to at most `r^d/d! · e^r`. -/
theorem tail_bound (r : ℝ) (hr : 0 ≤ r) (d : ℕ) (a : ℕ → ℝ) (h0 : ∀ k < d, a k = 0)
    (hb : ∀ k, |a k| ≤ r ^ k / k !) :
    Summable a ∧ |∑' k, a k| ≤ r ^ d / d ! * Real.exp r := by
  have hfs := shiftExp_hasSum r d
  have hdom : ∀ k, ‖a k‖ ≤ r ^ d / d ! * shiftExp r d k := by
    intro k
    rw [Real.norm_eq_abs]
    by_cases hk : d ≤ k
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      have e : shiftExp r d (d + j) = r ^ j / j ! := by simp [shiftExp]
      rw [e]
      exact (hb _).trans (pow_div_fact_le r hr d j)
    · have e : shiftExp r d k = 0 := by simp [shiftExp, hk]
      rw [e, h0 k (by omega), mul_zero, abs_zero]
  have hsum : Summable a := Summable.of_norm_bounded ((hfs.summable).mul_left _) hdom
  refine ⟨hsum, ?_⟩
  have h := tsum_of_norm_bounded (hfs.mul_left (r ^ d / d !)) hdom
  rwa [Real.norm_eq_abs] at h

/-- **Lieb–Robinson bound** for the quadratic propagator, uniform in the size of the complex. -/
theorem lieb_robinson (d : n → n → ℕ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (A : Matrix n n ℝ)
    (hA : ∀ x y, 1 < d x y → A x y = 0) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ∑ y, |A x y| ≤ M) (t : ℝ) (x y : n) :
    |(∑' k : ℕ, ((k ! : ℝ)⁻¹ * t ^ k) • A ^ k) x y| ≤
      (|t| * M) ^ d x y / (d x y)! * Real.exp (|t| * M) := by
  have hb : ∀ k, |((k ! : ℝ)⁻¹ * t ^ k) * (A ^ k) x y| ≤ (|t| * M) ^ k / k ! := by
    intro k
    rw [abs_mul, abs_mul, abs_inv, abs_pow, Nat.abs_cast, mul_pow]
    have := entry_pow_le A M hM0 hM k x y
    rw [div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity))
      (by positivity)
  have h0 : ∀ k < d x y, ((k ! : ℝ)⁻¹ * t ^ k) * (A ^ k) x y = 0 := by
    intro k hk; rw [pow_far d hd0 htri A hA k x y hk, mul_zero]
  obtain ⟨hs, hbound⟩ := tail_bound (|t| * M) (by positivity) (d x y) _ h0 hb
  have hsm : Summable (fun k : ℕ => ((k ! : ℝ)⁻¹ * t ^ k) • A ^ k) := by
    rw [Matrix.summable_iff]
    intro i j
    obtain ⟨hs', -⟩ := tail_bound (|t| * M) (by positivity) (d i j)
      (fun k => ((k ! : ℝ)⁻¹ * t ^ k) * (A ^ k) i j)
      (fun k hk => by rw [pow_far d hd0 htri A hA k i j hk, mul_zero])
      (fun k => by
        rw [abs_mul, abs_mul, abs_inv, abs_pow, Nat.abs_cast, mul_pow, div_eq_inv_mul,
          mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (entry_pow_le A M hM0 hM k i j) (by positivity)) (by positivity))
    simpa [Matrix.smul_apply] using hs'
  rw [Matrix.tsum_apply hsm]
  simpa [Matrix.smul_apply] using hbound

/-- The series is the matrix exponential `exp (t A)`. -/
theorem propagator_eq_exp (A : Matrix n n ℝ) (t : ℝ) :
    exp (t • A) = ∑' k : ℕ, ((k ! : ℝ)⁻¹ * t ^ k) • A ^ k := by
  rw [exp_eq_tsum ℝ]
  dsimp only
  refine tsum_congr fun k => ?_
  rw [smul_pow, smul_smul, mul_comm]

/-- **Lieb–Robinson bound** stated for the matrix exponential. -/
theorem lieb_robinson_exp (d : n → n → ℕ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (A : Matrix n n ℝ)
    (hA : ∀ x y, 1 < d x y → A x y = 0) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ x, ∑ y, |A x y| ≤ M) (t : ℝ) (x y : n) :
    |exp (t • A) x y| ≤ (|t| * M) ^ d x y / (d x y)! * Real.exp (|t| * M) := by
  rw [propagator_eq_exp]
  exact lieb_robinson d hd0 htri A hA M hM0 hM t x y

end QEG.Foundations.LiebRobinson
