module

public import Mathlib

/-!
# Locality of the finite-resolution dynamics on linear observables (Eq. `lrfinite`)

For the quadratic finite-resolution dynamics the linear observables evolve by the classical linear
flow `e^{tM}` of the Cauchy data, and the commutator of `τ_t φ(f)` with `φ(g)` is the c-number
`i σ(e^{tM} f, g)`. If `M` couples only neighbouring cells, `σ(M^n f, g) = 0` for every `n` below
the distance `d` of the supports of `f` and `g`, and the remaining terms of the exponential series
give `|σ(e^{tM} f, g)| ≤ ‖f‖ ‖g‖ (|t| ‖M‖)^d / d! · e^{|t| ‖M‖}` (`linear_locality`). The bound
depends on `M` only through its norm, which for a local `M` is fixed by the local couplings and not
by the size of the system.
-/

@[expose] public section

namespace QEG.Gravity.LinearLocality

open Finset

theorem tail_partial_le (X : ℝ) (hX : 0 ≤ X) (d K : ℕ) :
    ∑ i ∈ range K, (if i < d then 0 else X ^ i / (i.factorial : ℝ)) ≤
      X ^ d / d.factorial * Real.exp X := by
  have key : ∀ i, d ≤ i → X ^ i / (i.factorial : ℝ) ≤
      X ^ d / d.factorial * (X ^ (i - d) / (i - d).factorial) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    simp only [Nat.add_sub_cancel_left]
    have hf : (d.factorial : ℝ) * m.factorial ≤ (d + m).factorial := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add d m)
    have hpos : (0 : ℝ) < d.factorial * m.factorial := by positivity
    rw [pow_add, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) hpos hf
  rcases le_or_gt K d with hKd | hKd
  · have : ∑ i ∈ range K, (if i < d then 0 else X ^ i / (i.factorial : ℝ)) = 0 :=
      sum_eq_zero fun i hi => by rw [ite_eq_left (lt_of_lt_of_le (mem_range.mp hi) hKd)]
    rw [this]; positivity
  · rw [← sum_range_add_sum_Ico _ hKd.le]
    have h1 : ∑ i ∈ range d, (if i < d then 0 else X ^ i / (i.factorial : ℝ)) = 0 :=
      sum_eq_zero fun i hi => by rw [ite_eq_left (mem_range.mp hi)]
    rw [h1, zero_add]
    calc ∑ i ∈ Ico d K, (if i < d then 0 else X ^ i / (i.factorial : ℝ))
        ≤ ∑ i ∈ Ico d K, X ^ d / d.factorial * (X ^ (i - d) / (i - d).factorial) := by
          refine sum_le_sum fun i hi => ?_
          have hdi : d ≤ i := (mem_Ico.mp hi).1
          rw [ite_eq_right (not_lt.mpr hdi)]
          exact key i hdi
      _ = X ^ d / d.factorial * ∑ m ∈ range (K - d), X ^ m / m.factorial := by
          rw [← mul_sum, sum_Ico_eq_sum_range]
          congr 1
          exact sum_congr rfl fun m _ => by simp
      _ ≤ X ^ d / d.factorial * Real.exp X :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hX _) (by positivity)

theorem norm_pow_apply_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : V →L[ℝ] V)
    (n : ℕ) (x : V) : ‖(M ^ n) x‖ ≤ ‖M‖ ^ n * ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, pow_succ']
    calc ‖M ((M ^ n) x)‖ ≤ ‖M‖ * ‖(M ^ n) x‖ := M.le_opNorm _
      _ ≤ ‖M‖ * (‖M‖ ^ n * ‖x‖) := by gcongr
      _ = ‖M‖ * ‖M‖ ^ n * ‖x‖ := by ring

/-- **Locality of the linear dynamics** (Eq. `lrfinite`). For the linear flow `e^{tM}` of the
Cauchy data and a bounded bilinear form `σ` of norm at most one, if `σ(M^n f, g) = 0` for every
`n < d`, then `|σ(e^{tM} f, g)| ≤ ‖f‖ ‖g‖ (|t| ‖M‖)^d / d! · e^{|t| ‖M‖}`. -/
theorem linear_locality {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (M : V →L[ℝ] V) (σ : V →L[ℝ] V →L[ℝ] ℝ) (hσ : ‖σ‖ ≤ 1) (f g : V) (d : ℕ)
    (hloc : ∀ n < d, σ ((M ^ n) f) g = 0) (t : ℝ) :
    |σ (NormedSpace.exp (t • M) f) g| ≤
      ‖f‖ * ‖g‖ * ((|t| * ‖M‖) ^ d / d.factorial * Real.exp (|t| * ‖M‖)) := by
  set X := |t| * ‖M‖ with hXdef
  have hX : 0 ≤ X := by positivity
  let Φ : (V →L[ℝ] V) →L[ℝ] ℝ := (σ.flip g).comp (ContinuousLinearMap.apply ℝ V f)
  have hΦ : ∀ A : V →L[ℝ] V, Φ A = σ (A f) g := fun A => rfl
  have hs : Summable (fun n => ((n.factorial : ℝ)⁻¹) • (t • M) ^ n) :=
    NormedSpace.expSeries_summable' (t • M)
  rw [← hΦ, NormedSpace.exp_eq_tsum (𝕂 := ℝ), Φ.map_tsum hs]
  set b : ℕ → ℝ := fun n => Φ (((n.factorial : ℝ)⁻¹) • (t • M) ^ n)
  set c : ℕ → ℝ := fun n => ‖f‖ * ‖g‖ * (if n < d then 0 else X ^ n / (n.factorial : ℝ))
  have hb : ∀ n, |b n| ≤ c n := by
    intro n
    simp only [b, c, hΦ, smul_pow, ContinuousLinearMap.smul_apply, map_smul,
      smul_eq_mul]
    split_ifs with hn
    · rw [hloc n hn]; simp
    · rw [abs_mul, abs_mul]
      have h1 : |σ ((M ^ n) f) g| ≤ ‖f‖ * ‖g‖ * ‖M‖ ^ n := by
        rw [← Real.norm_eq_abs]
        calc ‖σ ((M ^ n) f) g‖ ≤ ‖σ‖ * ‖(M ^ n) f‖ * ‖g‖ := σ.le_opNorm₂ _ _
          _ ≤ 1 * (‖M‖ ^ n * ‖f‖) * ‖g‖ := by
              gcongr
              exact norm_pow_apply_le M n f
          _ = ‖f‖ * ‖g‖ * ‖M‖ ^ n := by ring
      have e : |((n.factorial : ℝ)⁻¹)| * |t ^ n| = |t| ^ n / n.factorial := by
        rw [abs_inv, abs_pow, Nat.abs_cast]; ring
      rw [← mul_assoc, e, hXdef, mul_pow]
      calc |t| ^ n / n.factorial * |σ ((M ^ n) f) g| ≤ |t| ^ n / n.factorial * (‖f‖ * ‖g‖ * ‖M‖ ^ n) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ‖f‖ * ‖g‖ * (|t| ^ n * ‖M‖ ^ n / n.factorial) := by ring
  have hc0 : ∀ n, 0 ≤ c n := fun n => by simp only [c]; split_ifs <;> positivity
  have hcs : Summable c := by
    refine Summable.of_nonneg_of_le hc0 (fun n => ?_)
      ((Real.summable_pow_div_factorial X).mul_left (‖f‖ * ‖g‖))
    simp only [c]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (by positivity) (by positivity)
    · exact le_rfl
  have hbs : Summable (fun n => |b n|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb hcs
  calc |∑' n, b n| ≤ ∑' n, |b n| := by
        rw [← Real.norm_eq_abs]
        exact (norm_tsum_le_tsum_norm (by simpa [Real.norm_eq_abs] using hbs)).trans_eq
          (by simp [Real.norm_eq_abs])
    _ ≤ ∑' n, c n := hbs.tsum_le_tsum hb hcs
    _ ≤ ‖f‖ * ‖g‖ * (X ^ d / d.factorial * Real.exp X) := by
        refine Real.tsum_le_of_sum_range_le hc0 fun K => ?_
        simp only [c, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (tail_partial_le X hX d K) (by positivity)

/-- **The supports of the linear dynamics** (Eq. `lrfinite`). If `M` couples only neighbouring
cells (it maps data supported in `S` to data supported in the neighbourhood `N S`), and `σ` pairs
data with disjoint supports to zero, then `σ(Mⁿ f, g) = 0` for every `n` below the distance of the
supports of `f` and `g`. -/
theorem support_vanishing {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Type*}
    (M : V →L[ℝ] V) (σ : V →L[ℝ] V →L[ℝ] ℝ) (Lc : Set C → Submodule ℝ V) (N : Set C → Set C)
    (hM : ∀ S, ∀ x ∈ Lc S, M x ∈ Lc (N S))
    (hσ : ∀ S S', Disjoint S S' → ∀ x ∈ Lc S, ∀ y ∈ Lc S', σ x y = 0)
    (S S' : Set C) (f g : V) (hf : f ∈ Lc S) (hg : g ∈ Lc S') (d : ℕ)
    (hdis : ∀ n < d, Disjoint (N^[n] S) S') : ∀ n < d, σ ((M ^ n) f) g = 0 := by
  have hpow : ∀ n, (M ^ n) f ∈ Lc (N^[n] S) := by
    intro n
    induction n with
    | zero => simpa using hf
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, Function.iterate_succ_apply']
      exact hM _ _ ih
  intro n hn
  exact hσ _ _ (hdis n hn) _ (hpow n) _ hg

/-- **Locality of the linear dynamics from the supports**: `linear_locality` with the vanishing of
the low orders derived from the local coupling of `M` (`support_vanishing`). -/
theorem linear_locality_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {C : Type*} (M : V →L[ℝ] V) (σ : V →L[ℝ] V →L[ℝ] ℝ) (hσn : ‖σ‖ ≤ 1)
    (Lc : Set C → Submodule ℝ V) (N : Set C → Set C) (hM : ∀ S, ∀ x ∈ Lc S, M x ∈ Lc (N S))
    (hσ : ∀ S S', Disjoint S S' → ∀ x ∈ Lc S, ∀ y ∈ Lc S', σ x y = 0)
    (S S' : Set C) (f g : V) (hf : f ∈ Lc S) (hg : g ∈ Lc S') (d : ℕ)
    (hdis : ∀ n < d, Disjoint (N^[n] S) S') (t : ℝ) :
    |σ (NormedSpace.exp (t • M) f) g| ≤
      ‖f‖ * ‖g‖ * ((|t| * ‖M‖) ^ d / d.factorial * Real.exp (|t| * ‖M‖)) :=
  linear_locality M σ hσn f g d (support_vanishing M σ Lc N hM hσ S S' f g hf hg d hdis) t

end QEG.Gravity.LinearLocality
