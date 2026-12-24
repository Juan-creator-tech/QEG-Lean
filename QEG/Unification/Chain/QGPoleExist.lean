module

public import QEG.Unification.Chain.QGPoleOrbit

/-!
# Existence and uniqueness of the pole orbit pair (Paper V, Proposition «Pole conditions», «exactly one»)

**Starting points**: the cell flow and its window (`QGPoleOrbit`); the orbit formulas (`Gravity.Pole`); Banach's fixed
point theorem (`ContractingWith.fixedPoint`, Mathlib).

The two pole conditions are tail formulas: `μ_{S,n} = −Σ_j 4⁻ʲ γ₄ f_{S,n+j}` (vanishing shear pole) and, for the
trace, `μ_{τ,n} − 4ⁿ·3ν = −Σ_j 4⁻ʲ γ₄ f_{τ,n+j}` (trace weight `3ν`). In the pair `(u, s)`, `u_n = μ_{τ,n} − 4ⁿ·3ν`,
both are bounded, and the joint tail map is a contraction of constant `(8/3) γ₄ L` on bounded pairs, `L` a Lipschitz
constant of the sources in both masses. Its fixed point is the pair of orbits.

* `pair_fixed`: the generic statement (Banach).
* `pole_orbit_exists_unique`: exactly one pair of cell orbits on the flow domain obeys both pole conditions.
-/

@[expose] public section

namespace QEG.Unification.Chain

open Filter Topology QEG.Gravity BoundedContinuousFunction

theorem wtail_summable (g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G) (n : ℕ) :
    Summable (fun j => (1 / 4 : ℝ) ^ j * g (n + j)) :=
  Pole.weighted_summable (fun j => g (n + j)) G (fun j => hg _)

theorem wtail_bound (g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G) (n : ℕ) :
    |∑' j, (1 / 4 : ℝ) ^ j * g (n + j)| ≤ 4 / 3 * G := by
  have hsn := wtail_summable g G hg n
  have hgeo : Summable (fun j : ℕ => G * (1 / 4 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left G
  calc |∑' j, (1 / 4 : ℝ) ^ j * g (n + j)| ≤ ∑' j, |(1 / 4 : ℝ) ^ j * g (n + j)| := by
        have := norm_tsum_le_tsum_norm (f := fun j => (1 / 4 : ℝ) ^ j * g (n + j))
          (by simpa [Real.norm_eq_abs] using hsn.abs)
        simpa [Real.norm_eq_abs] using this
    _ ≤ ∑' j, G * (1 / 4 : ℝ) ^ j := by
        refine Summable.tsum_le_tsum (fun j => ?_) hsn.abs hgeo
        rw [abs_mul, abs_of_nonneg (by positivity)]
        nlinarith [hg (n + j), pow_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num) j]
    _ = 4 / 3 * G := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring

theorem wtail_succ (g : ℕ → ℝ) (G : ℝ) (hg : ∀ k, |g k| ≤ G) (n : ℕ) :
    ∑' j, (1 / 4 : ℝ) ^ j * g (n + j) = g n + 1 / 4 * ∑' j, (1 / 4 : ℝ) ^ j * g (n + 1 + j) := by
  have sn := wtail_summable g G hg n
  have hshift : ∑' j, (1 / 4 : ℝ) ^ (j + 1) * g (n + (j + 1)) =
      1 / 4 * ∑' j, (1 / 4 : ℝ) ^ j * g (n + 1 + j) := by
    rw [← tsum_mul_left]; congr 1; funext j
    rw [pow_succ, show n + (j + 1) = n + 1 + j by omega]; ring
  rw [sn.tsum_eq_zero_add, hshift]
  simp only [pow_zero, one_mul, add_zero]

/-- the joint tail map at one coordinate -/
noncomputable def ptail (γ : ℝ) (F : ℕ → ℝ → ℝ → ℝ) (x y : ℕ → ℝ) (n : ℕ) : ℝ :=
  -∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x (n + j)) (y (n + j)))

theorem ptail_bound {γ B : ℝ} {F : ℕ → ℝ → ℝ → ℝ} (hγ : 0 ≤ γ) (hF : ∀ n a b, |F n a b| ≤ B)
    (x y : ℕ → ℝ) (n : ℕ) : |ptail γ F x y n| ≤ 4 / 3 * (γ * B) := by
  unfold ptail; rw [abs_neg]
  exact wtail_bound (fun k => γ * F k (x k) (y k)) (γ * B) (fun k => by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left (hF _ _ _) hγ) n

theorem ptail_lip {γ B L : ℝ} {F : ℕ → ℝ → ℝ → ℝ} (hγ : 0 ≤ γ) (hF : ∀ n a b, |F n a b| ≤ B)
    (hL : ∀ n a b a' b', |F n a b - F n a' b'| ≤ L * (|a - a'| + |b - b'|)) (hL0 : 0 ≤ L)
    (x y x' y' : ℕ → ℝ) (D : ℝ) (hx : ∀ k, |x k - x' k| ≤ D) (hy : ∀ k, |y k - y' k| ≤ D) (n : ℕ) :
    |ptail γ F x y n - ptail γ F x' y' n| ≤ 4 / 3 * (γ * (L * (2 * D))) := by
  have hb : ∀ (z w : ℕ → ℝ) k, |γ * F k (z k) (w k)| ≤ γ * B := fun z w k => by
    rw [abs_mul, abs_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left (hF _ _ _) hγ
  have s1 := wtail_summable (fun k => γ * F k (x k) (y k)) (γ * B) (hb x y) n
  have s2 := wtail_summable (fun k => γ * F k (x' k) (y' k)) (γ * B) (hb x' y') n
  have e : ∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x (n + j)) (y (n + j))) -
      ∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x' (n + j)) (y' (n + j))) =
      ∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x (n + j)) (y (n + j)) -
        γ * F (n + j) (x' (n + j)) (y' (n + j))) := by
    rw [← s1.tsum_sub s2]; congr 1; funext j; ring
  have hd := wtail_bound (fun k => γ * F k (x k) (y k) - γ * F k (x' k) (y' k)) (γ * (L * (2 * D)))
    (fun k => by
      rw [← mul_sub, abs_mul, abs_of_nonneg hγ]
      refine mul_le_mul_of_nonneg_left ((hL _ _ _ _ _).trans ?_) hγ
      exact mul_le_mul_of_nonneg_left (by linarith [hx k, hy k]) hL0) n
  unfold ptail
  have : -∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x (n + j)) (y (n + j))) -
      -∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x' (n + j)) (y' (n + j))) =
      -∑' j, (1 / 4 : ℝ) ^ j * (γ * F (n + j) (x (n + j)) (y (n + j)) -
        γ * F (n + j) (x' (n + j)) (y' (n + j))) := by linarith
  rw [this, abs_neg]; exact hd

theorem bdd_dist {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |f n| ≤ C) (m n : ℕ) : dist (f m) (f n) ≤ 2 * C := by
  rw [Real.dist_eq]
  calc |f m - f n| ≤ |f m| + |f n| := abs_sub _ _
    _ ≤ 2 * C := by linarith [hf m, hf n]

/-- the joint tail map on bounded pairs -/
noncomputable def PΦ (γ B : ℝ) (F1 F2 : ℕ → ℝ → ℝ → ℝ) (hγ : 0 ≤ γ) (hF1 : ∀ n a b, |F1 n a b| ≤ B)
    (hF2 : ∀ n a b, |F2 n a b| ≤ B) : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) → (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) := fun p =>
  (mkOfDiscrete (ptail γ F1 p.1 p.2) (2 * (4 / 3 * (γ * B))) (bdd_dist (ptail_bound hγ hF1 p.1 p.2)),
   mkOfDiscrete (ptail γ F2 p.1 p.2) (2 * (4 / 3 * (γ * B))) (bdd_dist (ptail_bound hγ hF2 p.1 p.2)))

theorem PΦ_lip {γ B L : ℝ} {F1 F2 : ℕ → ℝ → ℝ → ℝ} (hγ : 0 ≤ γ) (hF1 : ∀ n a b, |F1 n a b| ≤ B)
    (hF2 : ∀ n a b, |F2 n a b| ≤ B) (hL0 : 0 ≤ L)
    (hL1 : ∀ n a b a' b', |F1 n a b - F1 n a' b'| ≤ L * (|a - a'| + |b - b'|))
    (hL2 : ∀ n a b a' b', |F2 n a b - F2 n a' b'| ≤ L * (|a - a'| + |b - b'|)) :
    LipschitzWith (Real.toNNReal (8 / 3 * γ * L)) (PΦ γ B F1 F2 hγ hF1 hF2) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have hK : 0 ≤ 8 / 3 * γ * L := mul_nonneg (mul_nonneg (by norm_num) hγ) hL0
  rw [Real.coe_toNNReal _ hK]
  have hd0 : 0 ≤ 8 / 3 * γ * L * dist p q := mul_nonneg hK dist_nonneg
  have h1 : ∀ k, |p.1 k - q.1 k| ≤ dist p q := fun k => by
    rw [← Real.dist_eq]; exact (dist_coe_le_dist k).trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
  have h2 : ∀ k, |p.2 k - q.2 k| ≤ dist p q := fun k => by
    rw [← Real.dist_eq]; exact (dist_coe_le_dist k).trans (by rw [Prod.dist_eq]; exact le_max_right _ _)
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_le hd0]; intro n
    rw [Real.dist_eq]
    have := ptail_lip hγ hF1 hL1 hL0 p.1 p.2 q.1 q.2 (dist p q) h1 h2 n
    show |ptail γ F1 p.1 p.2 n - ptail γ F1 q.1 q.2 n| ≤ _
    linarith
  · rw [dist_le hd0]; intro n
    rw [Real.dist_eq]
    have := ptail_lip hγ hF2 hL2 hL0 p.1 p.2 q.1 q.2 (dist p q) h1 h2 n
    show |ptail γ F2 p.1 p.2 n - ptail γ F2 q.1 q.2 n| ≤ _
    linarith

/-- **The joint tail map has exactly one bounded fixed pair** (Banach). -/
theorem pair_fixed {γ B L : ℝ} (F1 F2 : ℕ → ℝ → ℝ → ℝ) (hγ : 0 ≤ γ) (hF1 : ∀ n a b, |F1 n a b| ≤ B)
    (hF2 : ∀ n a b, |F2 n a b| ≤ B) (hL0 : 0 ≤ L)
    (hL1 : ∀ n a b a' b', |F1 n a b - F1 n a' b'| ≤ L * (|a - a'| + |b - b'|))
    (hL2 : ∀ n a b a' b', |F2 n a b - F2 n a' b'| ≤ L * (|a - a'| + |b - b'|)) (hK : 8 / 3 * γ * L < 1) :
    ∃ x y : ℕ → ℝ, (∀ n, x n = ptail γ F1 x y n) ∧ (∀ n, y n = ptail γ F2 x y n) ∧
      ∀ x' y' : ℕ → ℝ, (∃ M, ∀ n, |x' n| ≤ M ∧ |y' n| ≤ M) → (∀ n, x' n = ptail γ F1 x' y' n) →
        (∀ n, y' n = ptail γ F2 x' y' n) → x' = x ∧ y' = y := by
  have hc : ContractingWith (Real.toNNReal (8 / 3 * γ * L)) (PΦ γ B F1 F2 hγ hF1 hF2) :=
    ⟨Real.toNNReal_lt_one.mpr hK, PΦ_lip hγ hF1 hF2 hL0 hL1 hL2⟩
  set p₀ := ContractingWith.fixedPoint (PΦ γ B F1 F2 hγ hF1 hF2) hc
  have hfix : PΦ γ B F1 F2 hγ hF1 hF2 p₀ = p₀ := ContractingWith.fixedPoint_isFixedPt hc
  have e1 : ∀ n, p₀.1 n = ptail γ F1 p₀.1 p₀.2 n := fun n => by
    conv_lhs => rw [← hfix]
    rfl
  have e2 : ∀ n, p₀.2 n = ptail γ F2 p₀.1 p₀.2 n := fun n => by
    conv_lhs => rw [← hfix]
    rfl
  refine ⟨p₀.1, p₀.2, e1, e2, fun x' y' ⟨M, hM⟩ hx hy => ?_⟩
  set q : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) :=
    (mkOfDiscrete x' (2 * M) (bdd_dist (fun n => (hM n).1)),
     mkOfDiscrete y' (2 * M) (bdd_dist (fun n => (hM n).2)))
  have hqfix : Function.IsFixedPt (PΦ γ B F1 F2 hγ hF1 hF2) q := by
    refine Prod.ext ?_ ?_
    · ext n; exact (hx n).symm
    · ext n; exact (hy n).symm
  have hq := ContractingWith.fixedPoint_unique hc hqfix
  refine ⟨funext fun n => ?_, funext fun n => ?_⟩
  · have := congrArg (fun z : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) => z.1 n) hq
    simpa [q] using this
  · have := congrArg (fun z : (ℕ →ᵇ ℝ) × (ℕ →ᵇ ℝ) => z.2 n) hq
    simpa [q] using this

/-! ## The cell orbits -/

/-- the clamps onto the flow domain -/
noncomputable def clT (a : ℝ) : ℝ := max (-(1 / 4)) a
noncomputable def clS (b : ℝ) : ℝ := max (-(1 / 4)) (min b (1 / 4))

theorem clT_dom (a : ℝ) : -(1 / 4) ≤ clT a := le_max_left _ _
theorem clS_dom (b : ℝ) : -(1 / 4) ≤ clS b ∧ clS b ≤ 1 / 4 := by
  unfold clS; constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_right _ _)
theorem clT_of {a : ℝ} (h : -(1 / 4) ≤ a) : clT a = a := max_eq_right h
theorem clS_of {b : ℝ} (h0 : -(1 / 4) ≤ b) (h1 : b ≤ 1 / 4) : clS b = b := by
  unfold clS; rw [min_eq_left h1, max_eq_right h0]
theorem clT_lip (a a' : ℝ) : |clT a - clT a'| ≤ |a - a'| := by
  unfold clT; exact abs_max_sub_max_le_abs _ _ _ |>.trans_eq' (by rw [max_comm, max_comm (-(1/4)) a'])
theorem clS_lip (b b' : ℝ) : |clS b - clS b'| ≤ |b - b'| := by
  unfold clS
  rw [max_comm, max_comm (-(1 / 4)) (min b' (1 / 4))]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))

theorem srcT_lip {a b a' b' : ℝ} (ha : -(1 / 4) ≤ a) (hb : -(1 / 4) ≤ b) (ha' : -(1 / 4) ≤ a')
    (hb' : -(1 / 4) ≤ b') : |srcT a b - srcT a' b'| ≤ 5.4 * (|a - a'| + |b - b'|) := by
  have l1 := fastVar_lip ha ha'
  have l2 := fastVar_lip hb hb'
  have e : srcT a b - srcT a' b' = 27 * (CanonicalStep.fastVar a - CanonicalStep.fastVar a') +
      15 * (CanonicalStep.fastVar b - CanonicalStep.fastVar b') := by unfold srcT; ring
  rw [e]
  have := abs_add_le (27 * (CanonicalStep.fastVar a - CanonicalStep.fastVar a'))
    (15 * (CanonicalStep.fastVar b - CanonicalStep.fastVar b'))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 27), abs_of_pos (by norm_num : (0 : ℝ) < 15)] at this
  nlinarith [abs_nonneg (b - b'), abs_nonneg (a - a')]

theorem srcS_lip {a b a' b' : ℝ} (ha : -(1 / 4) ≤ a) (hb : -(1 / 4) ≤ b) (ha' : -(1 / 4) ≤ a')
    (hb' : -(1 / 4) ≤ b') : |srcS a b - srcS a' b'| ≤ 5.4 * (|a - a'| + |b - b'|) := by
  have l1 := fastVar_lip ha ha'
  have l2 := fastVar_lip hb hb'
  have e : srcS a b - srcS a' b' = 3 * (CanonicalStep.fastVar a - CanonicalStep.fastVar a') +
      7 * (CanonicalStep.fastVar b - CanonicalStep.fastVar b') := by unfold srcS; ring
  rw [e]
  have := abs_add_le (3 * (CanonicalStep.fastVar a - CanonicalStep.fastVar a'))
    (7 * (CanonicalStep.fastVar b - CanonicalStep.fastVar b'))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 7)] at this
  nlinarith [abs_nonneg (b - b'), abs_nonneg (a - a')]

/-- the flow domain of a pair of masses -/
def InDom (a b : ℝ) : Prop := -(1 / 4) ≤ a ∧ -(1 / 4) ≤ b ∧ b ≤ 1 / 4

/-- the Lipschitz bound in two pieces, below and above `μ_τ = 1/4`, joined through the point `(1/4, b')` -/
theorem lip_join (r : ℝ → ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hsm : ∀ a b a' b', InDom a b → InDom a' b' → a ≤ 1 / 4 → a' ≤ 1 / 4 → |r a b - r a' b'| ≤ c * (|a - a'| + |b - b'|))
    (hlg : ∀ a b a' b', InDom a b → InDom a' b' → 1 / 4 ≤ a → 1 / 4 ≤ a' → |r a b - r a' b'| ≤ c * (|a - a'| + |b - b'|))
    (a b a' b' : ℝ) (h : InDom a b) (h' : InDom a' b') : |r a b - r a' b'| ≤ c * (|a - a'| + |b - b'|) := by
  have hq : ∀ b'', InDom a' b'' → InDom (1 / 4) b'' := fun b'' hb => ⟨by norm_num, hb.2.1, hb.2.2⟩
  rcases le_total a (1 / 4) with ha | ha <;> rcases le_total a' (1 / 4) with ha' | ha'
  · exact hsm a b a' b' h h' ha ha'
  · have e1 := hsm a b (1 / 4) b' h (hq b' h') ha le_rfl
    have e2 := hlg (1 / 4) b' a' b' (hq b' h') h' le_rfl ha'
    have t := abs_sub_le (r a b) (r (1 / 4) b') (r a' b')
    rw [sub_self, abs_zero, add_zero] at e2
    rw [abs_of_nonpos (by linarith : a - 1 / 4 ≤ 0)] at e1
    rw [abs_of_nonpos (by linarith : 1 / 4 - a' ≤ 0)] at e2
    rw [abs_of_nonpos (by linarith : a - a' ≤ 0)]
    nlinarith
  · have e1 := hlg a b (1 / 4) b' h (hq b' h') ha le_rfl
    have e2 := hsm (1 / 4) b' a' b' (hq b' h') h' le_rfl ha'
    have t := abs_sub_le (r a b) (r (1 / 4) b') (r a' b')
    rw [sub_self, abs_zero, add_zero] at e2
    rw [abs_of_nonneg (by linarith : 0 ≤ a - 1 / 4)] at e1
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 / 4 - a')] at e2
    rw [abs_of_nonneg (by linarith : 0 ≤ a - a')]
    nlinarith
  · exact hlg a b a' b' h h' ha ha'

/-- **Remainders of the cell flow** (Paper V, proof of the proposition). Three bounds, each a premise of Paper V:
* `bd_τ`, `bd_S`: `|r_A| < 3.1·10⁻⁹⁰` on the flow domain («for larger masses the variances only decrease»);
* `lip_τ`, `lip_S`: mass derivatives at most `2.5·10⁻⁸⁹` for masses in `[−1/4, 1/4]` (Cauchy's estimate on discs of
  radius `1/8`, as stated in the text);
* `lip_τ_large`, `lip_S_large`: the same bound for trace masses `μ_τ ≥ 1/4`. This extends the text's Cauchy estimate by
  the monotonicity of the fast frequencies: around a larger real mass the disc of radius `1/8` has still larger
  frequencies, so the block stays isolated and analytic there with the same bounds. The text states the extension for the
  remainder itself, not for its derivatives; it is needed because the trace mass grows as `4ⁿ`. -/
structure Remainders (rτ rS : ℕ → ℝ → ℝ → ℝ) : Prop where
  bd_τ : ∀ n a b, InDom a b → |rτ n a b| ≤ 3.1e-90
  bd_S : ∀ n a b, InDom a b → |rS n a b| ≤ 3.1e-90
  lip_τ : ∀ n a b a' b', InDom a b → InDom a' b' → a ≤ 1 / 4 → a' ≤ 1 / 4 →
    |rτ n a b - rτ n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|)
  lip_S : ∀ n a b a' b', InDom a b → InDom a' b' → a ≤ 1 / 4 → a' ≤ 1 / 4 →
    |rS n a b - rS n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|)
  lip_τ_large : ∀ n a b a' b', InDom a b → InDom a' b' → 1 / 4 ≤ a → 1 / 4 ≤ a' →
    |rτ n a b - rτ n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|)
  lip_S_large : ∀ n a b a' b', InDom a b → InDom a' b' → 1 / 4 ≤ a → 1 / 4 ≤ a' →
    |rS n a b - rS n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|)

theorem Remainders.lipτ {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : Remainders rτ rS) (n : ℕ) (a b a' b' : ℝ) (h : InDom a b)
    (h' : InDom a' b') : |rτ n a b - rτ n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|) :=
  lip_join (rτ n) _ (by norm_num) (hr.lip_τ n) (hr.lip_τ_large n) a b a' b' h h'

theorem Remainders.lipS {rτ rS : ℕ → ℝ → ℝ → ℝ} (hr : Remainders rτ rS) (n : ℕ) (a b a' b' : ℝ) (h : InDom a b)
    (h' : InDom a' b') : |rS n a b - rS n a' b'| ≤ 2.5e-89 * (|a - a'| + |b - b'|) :=
  lip_join (rS n) _ (by norm_num) (hr.lip_S n) (hr.lip_S_large n) a b a' b' h h'

theorem gT_bound {γ : ℝ} (hγ0 : 0 < γ) {μτ μS rτ rS : ℕ → ℝ} (F : CellFlow γ μτ μS rτ rS) (k : ℕ) :
    |gT γ μτ μS rτ k| ≤ 17 * γ := by
  have a := srcT_dom (F.dom_τ k) (F.dom_S k)
  have r := abs_le.1 (F.rem_τ k)
  rw [gT, abs_mul, abs_of_pos hγ0]
  have : |srcT (μτ k) (μS k) + rτ k| ≤ 17 := abs_le.2 ⟨by linarith, by linarith⟩
  nlinarith

theorem trace_nonneg_of_pole {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    {μτ μS rτ rS : ℕ → ℝ} (F : CellFlow γ μτ μS rτ rS)
    (h0 : μτ 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS rτ k) (n : ℕ) : 0 ≤ μτ n := by
  obtain ⟨hf, hb⟩ := tail_formula μτ (gT γ μτ μS rτ) (17 * γ) (3 * ν) (gT_bound hγ0 F) F.flow_τ h0 n
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hb' := (abs_le.1 hb).2
  rw [hf]; nlinarith

/-- **Exactly one pair of cell orbits obeys the two pole conditions** (Paper V, Proposition «Pole conditions» (i),
(ii), «exactly one cell value»): on the flow domain there is a pair `(μ_τ, μ_S)` of orbits of the cell flow with
vanishing shear pole and trace weight `3ν`, and any other such pair coincides with it. -/
theorem pole_orbit_exists_unique {ν γ : ℝ} (hν : 2.19e-52 ≤ ν) (hγ0 : 0 < γ) (hγ : γ ≤ 5.228e-96)
    (rτ rS : ℕ → ℝ → ℝ → ℝ) (hr : Remainders rτ rS) :
    ∃ μτ μS : ℕ → ℝ,
      CellFlow γ μτ μS (fun n => rτ n (μτ n) (μS n)) (fun n => rS n (μτ n) (μS n)) ∧
      μS 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ μS (fun n => rS n (μτ n) (μS n)) k = 0 ∧
      μτ 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ μS (fun n => rτ n (μτ n) (μS n)) k = 3 * ν ∧
      ∀ μτ' μS' : ℕ → ℝ,
        CellFlow γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (fun n => rS n (μτ' n) (μS' n)) →
        μS' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = 0 →
        μτ' 0 + ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k = 3 * ν →
        μτ' = μτ ∧ μS' = μS := by
  -- the clamped sources in the variables `u_n = μ_{τ,n} − 4ⁿ·3ν` and `s_n = μ_{S,n}`
  set T : ℕ → ℝ → ℝ := fun n a => clT (4 ^ n * (3 * ν) + a) with hT
  set F1 : ℕ → ℝ → ℝ → ℝ := fun n a b => srcT (T n a) (clS b) + rτ n (T n a) (clS b) with hF1
  set F2 : ℕ → ℝ → ℝ → ℝ := fun n a b => srcS (T n a) (clS b) + rS n (T n a) (clS b) with hF2
  have hD : ∀ n a b, InDom (T n a) (clS b) := fun n a b => ⟨clT_dom _, (clS_dom b).1, (clS_dom b).2⟩
  have hTl : ∀ n a a', |T n a - T n a'| ≤ |a - a'| := fun n a a' => by
    have := clT_lip (4 ^ n * (3 * ν) + a) (4 ^ n * (3 * ν) + a')
    rwa [show 4 ^ n * (3 * ν) + a - (4 ^ n * (3 * ν) + a') = a - a' by ring] at this
  have hB1 : ∀ n a b, |F1 n a b| ≤ 17 := fun n a b => by
    obtain ⟨d1, d2, d3⟩ := hD n a b
    have s := srcT_dom d1 d2
    have r := abs_le.1 (hr.bd_τ n _ _ (hD n a b))
    exact abs_le.2 ⟨by simp only [hF1]; linarith, by simp only [hF1]; linarith⟩
  have hB2 : ∀ n a b, |F2 n a b| ≤ 17 := fun n a b => by
    obtain ⟨d1, d2, d3⟩ := hD n a b
    have s := srcS_dom d1 d2
    have r := abs_le.1 (hr.bd_S n _ _ (hD n a b))
    exact abs_le.2 ⟨by simp only [hF2]; linarith, by simp only [hF2]; linarith⟩
  have hL1 : ∀ n a b a' b', |F1 n a b - F1 n a' b'| ≤ 5.5 * (|a - a'| + |b - b'|) := fun n a b a' b' => by
    obtain ⟨d1, d2, -⟩ := hD n a b
    obtain ⟨e1, e2, -⟩ := hD n a' b'
    have s := srcT_lip d1 d2 e1 e2
    have r := hr.lipτ n _ _ _ _ (hD n a b) (hD n a' b')
    have ta := hTl n a a'
    have tb := clS_lip b b'
    have e : F1 n a b - F1 n a' b' = (srcT (T n a) (clS b) - srcT (T n a') (clS b')) +
        (rτ n (T n a) (clS b) - rτ n (T n a') (clS b')) := by simp only [hF1]; ring
    rw [e]
    have := abs_add_le (srcT (T n a) (clS b) - srcT (T n a') (clS b')) (rτ n (T n a) (clS b) - rτ n (T n a') (clS b'))
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b'), abs_nonneg (T n a - T n a'), abs_nonneg (clS b - clS b')]
  have hL2 : ∀ n a b a' b', |F2 n a b - F2 n a' b'| ≤ 5.5 * (|a - a'| + |b - b'|) := fun n a b a' b' => by
    obtain ⟨d1, d2, -⟩ := hD n a b
    obtain ⟨e1, e2, -⟩ := hD n a' b'
    have s := srcS_lip d1 d2 e1 e2
    have r := hr.lipS n _ _ _ _ (hD n a b) (hD n a' b')
    have ta := hTl n a a'
    have tb := clS_lip b b'
    have e : F2 n a b - F2 n a' b' = (srcS (T n a) (clS b) - srcS (T n a') (clS b')) +
        (rS n (T n a) (clS b) - rS n (T n a') (clS b')) := by simp only [hF2]; ring
    rw [e]
    have := abs_add_le (srcS (T n a) (clS b) - srcS (T n a') (clS b')) (rS n (T n a) (clS b) - rS n (T n a') (clS b'))
    nlinarith [abs_nonneg (a - a'), abs_nonneg (b - b'), abs_nonneg (T n a - T n a'), abs_nonneg (clS b - clS b')]
  obtain ⟨u, s, hu, hs, huniq⟩ := pair_fixed F1 F2 hγ0.le hB1 hB2 (by norm_num) hL1 hL2 (by nlinarith)
  have hub : ∀ n, |u n| ≤ 4 / 3 * (γ * 17) := fun n => by rw [hu n]; exact ptail_bound hγ0.le hB1 u s n
  have hsb : ∀ n, |s n| ≤ 4 / 3 * (γ * 17) := fun n => by rw [hs n]; exact ptail_bound hγ0.le hB2 u s n
  have h4 : ∀ n : ℕ, (1 : ℝ) ≤ 4 ^ n := fun n => one_le_pow₀ (by norm_num)
  set μτ : ℕ → ℝ := fun n => 4 ^ n * (3 * ν) + u n with hμτ
  have hTn : ∀ n, T n (u n) = μτ n := fun n => by
    simp only [hT, hμτ]
    refine clT_of ?_
    have := (abs_le.1 (hub n)).1
    nlinarith [h4 n]
  have hSn : ∀ n, clS (s n) = s n := fun n => by
    have := abs_le.1 (hsb n)
    exact clS_of (by nlinarith) (by nlinarith)
  have hF1e : ∀ n, γ * F1 n (u n) (s n) = gT γ μτ s (fun n => rτ n (μτ n) (s n)) n := fun n => by
    simp only [hF1, gT, hTn n, hSn n]
  have hF2e : ∀ n, γ * F2 n (u n) (s n) = gS γ μτ s (fun n => rS n (μτ n) (s n)) n := fun n => by
    simp only [hF2, gS, hTn n, hSn n]
  have hgb1 : ∀ k, |γ * F1 k (u k) (s k)| ≤ γ * 17 := fun k => by
    rw [abs_mul, abs_of_pos hγ0]; exact mul_le_mul_of_nonneg_left (hB1 _ _ _) hγ0.le
  have hgb2 : ∀ k, |γ * F2 k (u k) (s k)| ≤ γ * 17 := fun k => by
    rw [abs_mul, abs_of_pos hγ0]; exact mul_le_mul_of_nonneg_left (hB2 _ _ _) hγ0.le
  -- the flows
  have fu : ∀ n, u (n + 1) = 4 * (u n + γ * F1 n (u n) (s n)) := fun n => by
    have h := wtail_succ (fun k => γ * F1 k (u k) (s k)) (γ * 17) hgb1 n
    have e0 := hu n; have e1 := hu (n + 1)
    unfold ptail at e0 e1
    linarith
  have fs : ∀ n, s (n + 1) = 4 * (s n + γ * F2 n (u n) (s n)) := fun n => by
    have h := wtail_succ (fun k => γ * F2 k (u k) (s k)) (γ * 17) hgb2 n
    have e0 := hs n; have e1 := hs (n + 1)
    unfold ptail at e0 e1
    linarith
  have hdomτ : ∀ n, -(1 / 4) ≤ μτ n := fun n => by rw [← hTn n]; exact clT_dom _
  have hdomS : ∀ n, -(1 / 4) ≤ s n ∧ s n ≤ 1 / 4 := fun n => by rw [← hSn n]; exact clS_dom _
  have hF : CellFlow γ μτ s (fun n => rτ n (μτ n) (s n)) (fun n => rS n (μτ n) (s n)) := by
    refine ⟨hdomτ, fun n => (hdomS n).1, fun n => hr.bd_τ n _ _ ⟨hdomτ n, (hdomS n).1, (hdomS n).2⟩,
      fun n => hr.bd_S n _ _ ⟨hdomτ n, (hdomS n).1, (hdomS n).2⟩, fun n => ?_, fun n => ?_⟩
    · have := fu n
      have e := hF1e n; simp only [gT] at e
      simp only [hμτ, pow_succ] at this ⊢
      rw [← e]; linarith
    · have := fs n
      have e := hF2e n; simp only [gS] at e
      rw [← e]; linarith
  refine ⟨μτ, s, hF, ?_, ?_, ?_⟩
  · have e0 := hs 0; unfold ptail at e0
    simp only [zero_add] at e0
    have : ∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ s (fun n => rS n (μτ n) (s n)) k =
        ∑' k, (1 / 4 : ℝ) ^ k * (γ * F2 k (u k) (s k)) := by
      congr 1; funext k; rw [hF2e k]
    linarith
  · have e0 := hu 0; unfold ptail at e0
    simp only [zero_add] at e0
    have : ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ s (fun n => rτ n (μτ n) (s n)) k =
        ∑' k, (1 / 4 : ℝ) ^ k * (γ * F1 k (u k) (s k)) := by
      congr 1; funext k; rw [hF1e k]
    have hμ0 : μτ 0 = 3 * ν + u 0 := by simp [hμτ]
    linarith
  · -- uniqueness
    intro μτ' μS' F' hS' hτ'
    have hτ0 : μτ' 0 = 3 * ν - ∑' k, (1 / 4 : ℝ) ^ k * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k := by
      linarith
    have hS0 : μS' 0 = -∑' k, (1 / 4 : ℝ) ^ k * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k := by linarith
    have hpos := trace_nonneg_of_pole hν hγ0 hγ F' hτ0
    have hwin := fun n => (shear_window_of_pole hγ0 hγ F' hpos hS0 n).1
    set u' : ℕ → ℝ := fun n => μτ' n - 4 ^ n * (3 * ν) with hu'
    have hT' : ∀ n, T n (u' n) = μτ' n := fun n => by
      simp only [hT, hu', add_sub_cancel]; exact clT_of (by linarith [hpos n])
    have hS'n : ∀ n, clS (μS' n) = μS' n := fun n => by
      obtain ⟨a, b⟩ := hwin n; exact clS_of (by nlinarith) (by nlinarith)
    have e1 : ∀ k, gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) k = γ * F1 k (u' k) (μS' k) := fun k => by
      simp only [hF1, gT, hT' k, hS'n k]
    have e2 : ∀ k, gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k = γ * F2 k (u' k) (μS' k) := fun k => by
      simp only [hF2, gS, hT' k, hS'n k]
    have tu : ∀ n, u' n = ptail γ F1 u' μS' n := fun n => by
      obtain ⟨hf, -⟩ := tail_formula μτ' _ (17 * γ) (3 * ν) (gT_bound hγ0 F') F'.flow_τ hτ0 n
      unfold ptail
      have : ∑' j, (1 / 4 : ℝ) ^ j * gT γ μτ' μS' (fun n => rτ n (μτ' n) (μS' n)) (n + j) =
          ∑' j, (1 / 4 : ℝ) ^ j * (γ * F1 (n + j) (u' (n + j)) (μS' (n + j))) := by
        congr 1; funext j; rw [e1]
      simp only [hu']; linarith
    have ts : ∀ n, μS' n = ptail γ F2 u' μS' n := fun n => by
      have hg4 : ∀ k, |gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) k| ≤ 17 * γ := fun k => by
        rw [e2, abs_mul, abs_of_pos hγ0, mul_comm]; exact mul_le_mul_of_nonneg_right (hB2 _ _ _) hγ0.le
      obtain ⟨hf, -⟩ := tail_formula μS' _ (17 * γ) 0 hg4 F'.flow_S (by rw [hS0]; ring) n
      unfold ptail
      have : ∑' j, (1 / 4 : ℝ) ^ j * gS γ μτ' μS' (fun n => rS n (μτ' n) (μS' n)) (n + j) =
          ∑' j, (1 / 4 : ℝ) ^ j * (γ * F2 (n + j) (u' (n + j)) (μS' (n + j))) := by
        congr 1; funext j; rw [e2]
      rw [hf]; simp only [mul_zero, zero_sub]; linarith
    have hbd : ∃ M, ∀ n, |u' n| ≤ M ∧ |μS' n| ≤ M := ⟨4 / 3 * (γ * 17), fun n => by
      rw [tu n, ts n]; exact ⟨ptail_bound hγ0.le hB1 _ _ n, ptail_bound hγ0.le hB2 _ _ n⟩⟩
    obtain ⟨h1, h2⟩ := huniq u' μS' hbd tu ts
    refine ⟨funext fun n => ?_, h2⟩
    have := congrFun h1 n
    simp only [hu', hμτ] at this ⊢
    linarith

end QEG.Unification.Chain
