module

public import QEG.Gravity.PoleConditions

/-!
# Quantum gravity, tanda 17: the self-consistent pole orbit (Paper V chain)

In Paper V the source of the shear flow depends on the orbit itself,
`μ_{n+1} = 4 (μ_n + γ₄ f(μ_n))`, with `f` bounded and Lipschitz (first-order parts bounded by
`3.96`, Lipschitz constant below `2`). This file proves that there is exactly one bounded orbit,
the fixed point of the contraction
`Φ(x)_n = -Σ_j 4^{-j} γ₄ f(x_{n+j})` on bounded sequences, of constant `(4/3) γ₄ L`.
At the carrier point `γ₄ ~ 5·10⁻⁹⁶` the contraction constant is below `10⁻⁹⁵`.
-/

@[expose] public section

namespace QEG.Gravity.SelfConsistent

open Pole BoundedContinuousFunction

/-- The tail map on sequences. -/
noncomputable def tail (γ : ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  -∑' j, (1 / 4 : ℝ) ^ j * (γ * f (x (n + j)))

theorem tail_bound (γ F : ℝ) (f : ℝ → ℝ) (hγ : 0 ≤ γ) (hf : ∀ t, |f t| ≤ F) (x : ℕ → ℝ)
    (n : ℕ) : |tail γ f x n| ≤ 4 / 3 * (γ * F) := by
  have hg : ∀ k, |γ * f (x k)| ≤ γ * F := fun k => by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left (hf _) hγ
  -- reuse the bound of the bounded orbit formula
  have hsn := weighted_summable (fun j => γ * f (x (n + j))) (γ * F) (fun j => hg _)
  have hgeo : Summable (fun j : ℕ => (γ * F) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  unfold tail
  rw [abs_neg]
  calc |∑' j, (1 / 4 : ℝ) ^ j * (γ * f (x (n + j)))|
      ≤ ∑' j, |(1 / 4 : ℝ) ^ j * (γ * f (x (n + j)))| := by
        have := norm_tsum_le_tsum_norm (f := fun j => (1 / 4 : ℝ) ^ j * (γ * f (x (n + j))))
          (by simpa [Real.norm_eq_abs] using hsn.abs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' j, (γ * F) * (1 / 4 : ℝ) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsn.abs hgeo
        rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [hg (n + j), pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) j]
    _ = 4 / 3 * (γ * F) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- The tail map as a map of bounded sequences. -/
noncomputable def Φ (γ F : ℝ) (f : ℝ → ℝ) (hγ : 0 ≤ γ) (hf : ∀ t, |f t| ≤ F) :
    (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) := fun x =>
  mkOfDiscrete (tail γ f x) (2 * (4 / 3 * (γ * F))) (fun m n => by
    rw [Real.dist_eq]
    have h1 := tail_bound γ F f hγ hf x m
    have h2 := tail_bound γ F f hγ hf x n
    calc |tail γ f x m - tail γ f x n| ≤ |tail γ f x m| + |tail γ f x n| := abs_sub _ _
      _ ≤ _ := by linarith)

theorem Φ_apply (γ F : ℝ) (f : ℝ → ℝ) (hγ : 0 ≤ γ) (hf : ∀ t, |f t| ≤ F) (x : ℕ →ᵇ ℝ) (n : ℕ) :
    Φ γ F f hγ hf x n = tail γ f x n := rfl

/-- **The tail map is Lipschitz** with constant `(4/3) γ L`. -/
theorem Φ_lipschitz (γ F : ℝ) (f : ℝ → ℝ) (hγ : 0 ≤ γ) (hf : ∀ t, |f t| ≤ F) (L : NNReal)
    (hL : LipschitzWith L f) :
    LipschitzWith (Real.toNNReal (4 / 3 * γ * L)) (Φ γ F f hγ hf) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hd0 : 0 ≤ 4 / 3 * γ * (L : ℝ) * dist x y := by positivity
  rw [Real.coe_toNNReal _ (by positivity), dist_le hd0]
  intro n
  rw [Φ_apply, Φ_apply, Real.dist_eq]
  have hg : ∀ (z : ℕ →ᵇ ℝ) k, |γ * f (z k)| ≤ γ * F := fun z k => by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left (hf _) hγ
  have sx := weighted_summable (fun j => γ * f (x (n + j))) (γ * F) (fun j => hg x _)
  have sy := weighted_summable (fun j => γ * f (y (n + j))) (γ * F) (fun j => hg y _)
  have hdiff : ∀ j, |(1 / 4 : ℝ) ^ j * (γ * f (x (n + j))) - (1 / 4 : ℝ) ^ j * (γ * f (y (n + j)))|
      ≤ (γ * L * dist x y) * (1 / 4 : ℝ) ^ j := by
    intro j
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hγ]
    have h1 : |f (x (n + j)) - f (y (n + j))| ≤ L * dist x y := by
      have := hL.dist_le_mul (x (n + j)) (y (n + j))
      rw [Real.dist_eq] at this
      exact this.trans (mul_le_mul_of_nonneg_left (dist_coe_le_dist _) (by positivity))
    have hp : (0 : ℝ) ≤ (1 / 4) ^ j := by positivity
    calc (1 / 4 : ℝ) ^ j * (γ * |f (x (n + j)) - f (y (n + j))|)
        ≤ (1 / 4 : ℝ) ^ j * (γ * (L * dist x y)) := by gcongr
      _ = (γ * L * dist x y) * (1 / 4 : ℝ) ^ j := by ring
  have hgeo : Summable (fun j : ℕ => (γ * L * dist x y) * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have sd := (sx.sub sy)
  have hts : tail γ f x n - tail γ f y n = -∑' j, ((1 / 4 : ℝ) ^ j * (γ * f (x (n + j))) -
      (1 / 4 : ℝ) ^ j * (γ * f (y (n + j)))) := by
    unfold tail; rw [Summable.tsum_sub sx sy]; ring
  rw [hts, abs_neg]
  calc |∑' j, ((1 / 4 : ℝ) ^ j * (γ * f (x (n + j))) - (1 / 4 : ℝ) ^ j * (γ * f (y (n + j))))|
      ≤ ∑' j, |(1 / 4 : ℝ) ^ j * (γ * f (x (n + j))) - (1 / 4 : ℝ) ^ j * (γ * f (y (n + j)))| := by
        have := norm_tsum_le_tsum_norm (f := fun j =>
          (1 / 4 : ℝ) ^ j * (γ * f (x (n + j))) - (1 / 4 : ℝ) ^ j * (γ * f (y (n + j))))
          (by simpa [Real.norm_eq_abs] using sd.abs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' j, (γ * L * dist x y) * (1 / 4 : ℝ) ^ j := Summable.tsum_le_tsum hdiff sd.abs hgeo
    _ = 4 / 3 * γ * L * dist x y := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

/-- The tail map at `n` in terms of the tail map at `n + 1`. -/
theorem tail_succ (γ : ℝ) (f : ℝ → ℝ) (F : ℝ) (hγ : 0 ≤ γ) (hf : ∀ t, |f t| ≤ F)
    (x : ℕ → ℝ) (n : ℕ) : tail γ f x n = -(γ * f (x n)) + 1 / 4 * tail γ f x (n + 1) := by
  have hg : ∀ k, |γ * f (x k)| ≤ γ * F := fun k => by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left (hf _) hγ
  have sn := weighted_summable (fun j => γ * f (x (n + j))) (γ * F) (fun j => hg _)
  have hshift : ∑' j, (1 / 4 : ℝ) ^ (j + 1) * (γ * f (x (n + (j + 1)))) =
      1 / 4 * ∑' j, (1 / 4 : ℝ) ^ j * (γ * f (x (n + 1 + j))) := by
    rw [← tsum_mul_left]; congr 1; funext j
    rw [pow_succ, show n + (j + 1) = n + 1 + j by omega]; ring
  unfold tail
  rw [sn.tsum_eq_zero_add, hshift]
  simp only [pow_zero, one_mul, add_zero]
  ring

/-- A fixed point of the tail map obeys the flow. -/
theorem tail_fixed_flow (γ : ℝ) (f : ℝ → ℝ) (F : ℝ) (hγ : 0 ≤ γ) (hf : ∀ t, |f t| ≤ F)
    (x : ℕ → ℝ) (hx : ∀ n, x n = tail γ f x n) (n : ℕ) :
    x (n + 1) = 4 * (x n + γ * f (x n)) := by
  have h1 := tail_succ γ f F hγ hf x n
  rw [← hx n, ← hx (n + 1)] at h1
  linarith

/-- **Existence and uniqueness of the self-consistent bounded orbit.** -/
theorem self_consistent_orbit (f : ℝ → ℝ) (F γ : ℝ) (L : NNReal) (hγ : 0 ≤ γ)
    (hf : ∀ t, |f t| ≤ F) (hL : LipschitzWith L f) (hK : 4 / 3 * γ * L < 1) :
    ∃ x : ℕ → ℝ, (∃ M, ∀ n, |x n| ≤ M) ∧ (∀ n, x (n + 1) = 4 * (x n + γ * f (x n))) ∧
      ∀ y : ℕ → ℝ, (∃ M, ∀ n, |y n| ≤ M) → (∀ n, y (n + 1) = 4 * (y n + γ * f (y n))) →
        y = x := by
  have hc : ContractingWith (Real.toNNReal (4 / 3 * γ * L)) (Φ γ F f hγ hf) :=
    ⟨Real.toNNReal_lt_one.mpr hK, Φ_lipschitz γ F f hγ hf L hL⟩
  set x₀ := ContractingWith.fixedPoint (Φ γ F f hγ hf) hc
  have hfix : Φ γ F f hγ hf x₀ = x₀ := ContractingWith.fixedPoint_isFixedPt hc
  have hxn : ∀ n, x₀ n = tail γ f x₀ n := fun n => by
    rw [← Φ_apply γ F f hγ hf x₀ n, hfix]
  refine ⟨x₀, ⟨‖x₀‖, fun n => by simpa using x₀.norm_coe_le_norm n⟩,
    tail_fixed_flow γ f F hγ hf x₀ hxn, fun y ⟨M, hM⟩ hy => ?_⟩
  -- a bounded orbit is a fixed point of the tail map
  have hg : ∀ k, |γ * f (y k)| ≤ γ * F := fun k => by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left (hf _) hγ
  have hyt : ∀ n, y n = tail γ f y n := by
    intro n
    have := bounded_orbit_unique (fun m => y (n + m)) (fun m => γ * f (y (n + m))) (γ * F) M
      (fun k => hg _) (fun m => by rw [show n + (m + 1) = n + m + 1 by omega]; exact hy (n + m))
      (fun m => hM _)
    simpa [tail] using this
  set yb : ℕ →ᵇ ℝ := mkOfDiscrete y (2 * M) (fun m n => by
    rw [Real.dist_eq]
    calc |y m - y n| ≤ |y m| + |y n| := abs_sub _ _
      _ ≤ 2 * M := by linarith [hM m, hM n])
  have hyfix : Function.IsFixedPt (Φ γ F f hγ hf) yb := by
    ext n
    rw [Φ_apply]
    exact (hyt n).symm
  have := ContractingWith.fixedPoint_unique hc hyfix
  funext n
  have := congrArg (fun z : ℕ →ᵇ ℝ => z n) this
  simpa [yb] using this

/-- **At the carrier point.** With `γ₄ ≤ 5.228·10⁻⁹⁶` and a Lipschitz constant `L ≤ 2` of the
first-order parts, the self-consistent bounded orbit exists and is unique. -/
theorem self_consistent_carrier (f : ℝ → ℝ) (F γ : ℝ) (L : NNReal) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 5.228e-96) (hf : ∀ t, |f t| ≤ F) (hL : LipschitzWith L f) (hL2 : (L : ℝ) ≤ 2) :
    ∃ x : ℕ → ℝ, (∃ M, ∀ n, |x n| ≤ M) ∧ (∀ n, x (n + 1) = 4 * (x n + γ * f (x n))) ∧
      ∀ y : ℕ → ℝ, (∃ M, ∀ n, |y n| ≤ M) → (∀ n, y (n + 1) = 4 * (y n + γ * f (y n))) →
        y = x :=
  self_consistent_orbit f F γ L hγ0 hf hL (by
    have : (0 : ℝ) ≤ L := L.coe_nonneg
    nlinarith)

end QEG.Gravity.SelfConsistent
