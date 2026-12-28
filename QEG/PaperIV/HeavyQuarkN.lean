module

public import Mathlib
public import QEG.PaperIV.PackDepthN
public import QEG.PaperIV.EWValuesN

/-!
# Heavy quark closures and active modules (Paper IV v100, Suppl. Subsection S11.8)

* `families_three`: a bijection between chiral families and the three protected labels gives
  exactly three families (Prop. S11.38).
* `fenchel_boundary`: at the stationary point `Q = Cφ` the direct and reciprocal branches of the
  boundary storage add to the boundary pairing `Qφ = Q²/C` (Cor. S11.39); `alternatives_ne_one`
  separates the excluded readings `3/5`, `6/5`, `1/2`.
* `interface_ratio`, `traversal_character`, `terminal_ratio`, `top_ratio`: the scale-free ratios of
  the interface and terminal closures (Props. S11.40, S11.41).
* `bottom_below`, `cell_above`, `top_above`: the order of each scale in units of `m_N` on the
  derived return window; `active_count`: exactly five of six closures lie below the cell energy
  (Cor. S11.42).
* `spectral_intertwiner` (Prop. 14.7, v101): `m²A = A·0` with `m² ≠ 0` forces `A = 0`.
* `cell_below_Z`, `Z_below_top` (Cor. S11.42, v101): `μ_*/m_N < 2π² < m_Z/m_N = F_Z/(√2α)` and
  `F_Z/√2 < 2S_pack`, with `F_Z = √(coreR α)` on the derived window (`EWN.coreR_bounds`).

Mathlib plus `PackDepthN.log_one_add_sqrt5`; no dependence on the old layer.
-/

@[expose] public section

open Real

namespace QEG.PaperIV.HeavyQuarkN

/-- **Three families** (Prop. S11.38): families in bijection with three labels. -/
theorem families_three {Fam : Type*} [Fintype Fam] (e : Fam ≃ Fin 3) : Fintype.card Fam = 3 := by
  simpa using Fintype.card_congr e

/-- **Fenchel equality at the boundary** (Cor. S11.39): `½Cφ² + ½Q²/C = Qφ = Q²/C` for `Q = Cφ`. -/
theorem fenchel_boundary {C φ Q : ℝ} (hC : 0 < C) (hQ : Q = C * φ) :
    1 / 2 * C * φ ^ 2 + 1 / 2 * Q ^ 2 / C = Q * φ ∧ Q * φ = Q ^ 2 / C := by
  subst hQ
  constructor
  · field_simp; ring
  · field_simp

/-- The excluded readings (formation `3/5`, volume pairing `6/5`, one branch `1/2`) are not the
boundary pairing. -/
theorem alternatives_ne_one : (3 / 5 : ℝ) ≠ 1 ∧ (6 / 5 : ℝ) ≠ 1 ∧ (1 / 2 : ℝ) ≠ 1 := by
  norm_num

/-- `m_c/m_s = 10 S_pack` for `m_s = U/10`, `m_c = 2·(½U)·S`. -/
theorem interface_ratio {U S : ℝ} (hU : 0 < U) : (2 * (1 / 2 * U) * S) / (U / 10) = 10 * S := by
  field_simp

/-- The multiplicative character of the traversal of the shell: `e^{S_pack} = 1 + √5`. -/
theorem traversal_character : Real.exp (Real.log (1 + √5)) = 1 + √5 :=
  Real.exp_log (by positivity)

/-- `m_b/m_c = √2 (1+√5)`. -/
theorem terminal_ratio {U S : ℝ} (hU : 0 < U) (hS : 0 < S) :
    (√2 * Real.exp (Real.log (1 + √5)) * S * U) / (S * U) = √2 * (1 + √5) := by
  rw [traversal_character]; field_simp

/-- `m_t/m_c = 2/α` for `m_t = 2 S M`, `M = U/α`. -/
theorem top_ratio {U S α : ℝ} (hU : 0 < U) (hS : 0 < S) (hα : 0 < α) :
    (2 * S * (U / α)) / (S * U) = 2 / α := by
  field_simp

private lemma sqrt2_lt : √2 < 1.4143 := by
  rw [show (1.4143 : ℝ) = √(1.4143 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt5_lt : √5 < 2.2361 := by
  rw [show (2.2361 : ℝ) = √(2.2361 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Bottom below** (Cor. S11.42): `m_b/m_N = √2(1+√5) log(1+√5) < 6`. -/
theorem bottom_below : √2 * (1 + √5) * Real.log (1 + √5) < 6 := by
  obtain ⟨l1, l2⟩ := PackDepthN.log_one_add_sqrt5
  have h2 := sqrt2_lt; have h5 := sqrt5_lt
  have p2 : 0 ≤ √2 := Real.sqrt_nonneg _
  have p5 : 0 ≤ √5 := Real.sqrt_nonneg _
  have hl : 0 < Real.log (1 + √5) := by linarith
  calc √2 * (1 + √5) * Real.log (1 + √5) ≤ 1.4143 * (1 + 2.2361) * 1.1743590057 := by
        apply mul_le_mul (mul_le_mul h2.le (by linarith) (by positivity) (by norm_num)) l2.le
          hl.le (by norm_num)
    _ < 6 := by norm_num

/-- **Ordering of the closures**: `1/10 < S_pack < √2(1+√5) S_pack`. -/
theorem closures_ordered : (1 / 10 : ℝ) < Real.log (1 + √5) ∧
    Real.log (1 + √5) < √2 * (1 + √5) * Real.log (1 + √5) := by
  obtain ⟨l1, _⟩ := PackDepthN.log_one_add_sqrt5
  have hl : 0 < Real.log (1 + √5) := by linarith
  have h2 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h5 : 0 ≤ √5 := Real.sqrt_nonneg _
  refine ⟨by linarith, ?_⟩
  have : 1 < √2 * (1 + √5) := by nlinarith
  nlinarith

/-- **Cell energy above** (Cor. S11.42): on the derived window, `μ_*/m_N = 2π² e^{−2πα}/(1−21α²) > 18`. -/
theorem cell_above {A : ℝ} (h1 : 137.035998 ≤ A) (_h2 : A ≤ 137.036) :
    18 < 2 * π ^ 2 / (Real.exp (2 * π * (1 / A)) * (1 - 21 * (1 / A) ^ 2)) := by
  have hA : 0 < A := by linarith
  have hx : 1 / A ≤ 1 / 137 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hx0 : 0 < 1 / A := by positivity
  have hpi1 := pi_gt_d2; have hpi2 := pi_lt_d2
  have harg : 2 * π * (1 / A) ≤ 0.05 := by nlinarith
  have hexp : Real.exp (2 * π * (1 / A)) < 1.06 := by
    calc Real.exp (2 * π * (1 / A)) ≤ Real.exp 0.05 := Real.exp_le_exp.mpr harg
      _ < 1.06 := by
        have := Real.exp_bound' (x := (0.05 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have hd : 1 - 21 * (1 / A) ^ 2 ≤ 1 := by nlinarith
  have hd0 : 0 < 1 - 21 * (1 / A) ^ 2 := by nlinarith
  have hden : 0 < Real.exp (2 * π * (1 / A)) * (1 - 21 * (1 / A) ^ 2) := by positivity
  rw [lt_div_iff₀ hden]
  have : Real.exp (2 * π * (1 / A)) * (1 - 21 * (1 / A) ^ 2) < 1.06 := by
    calc _ ≤ Real.exp (2 * π * (1 / A)) * 1 :=
          mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
      _ < 1.06 := by linarith
  nlinarith

/-- **Top above** (Cor. S11.42): `m_t/m_N = 2 log(1+√5)/α > 300` on the derived window. -/
theorem top_above {A : ℝ} (h1 : 137.035998 ≤ A) (_h2 : A ≤ 137.036) :
    300 < 2 * Real.log (1 + √5) / (1 / A) := by
  obtain ⟨l1, _⟩ := PackDepthN.log_one_add_sqrt5
  have hA : 0 < A := by linarith
  rw [div_div_eq_mul_div, div_one]; nlinarith

/-- **Five active modules** (Cor. S11.42): if five of six closures lie below `μ` and the sixth
above it, exactly five are lighter than `μ`. -/
theorem active_count (m : Fin 6 → ℝ) (μ : ℝ) (hlow : ∀ i : Fin 6, i ≠ 5 → m i < μ)
    (htop : μ < m 5) : (Finset.univ.filter fun i => m i < μ).card = 5 := by
  have : (Finset.univ.filter fun i => m i < μ) = Finset.univ.erase 5 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro h hi; subst hi; linarith
    · exact hlow i
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]; rfl

/-- **Spectral obstruction** (Prop. 14.7, v101): an intertwiner `H_X A = A H_γ` with
`H_X = m²·1`, `m² ≠ 0`, and a massless `H_γ = 0` vanishes. -/
theorem spectral_intertwiner {n k : Type*} [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]
    {m2 : ℝ} (hm : m2 ≠ 0) (A : Matrix n k ℝ)
    (h : (m2 • (1 : Matrix n n ℝ)) * A = A * (0 : Matrix k k ℝ)) : A = 0 := by
  rw [Matrix.mul_zero, Matrix.smul_mul, Matrix.one_mul] at h
  exact (smul_eq_zero.mp h).resolve_left hm

/-- **Cell energy below the `Z`** (Cor. S11.42, v101): on the derived window,
`μ_*/m_N = 2π²e^{−2πα}/(1−21α²) < F_Z/(√2 α) = m_Z/m_N`, with `F_Z = √(coreR α)`. -/
theorem cell_below_Z {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036) :
    2 * π ^ 2 / (Real.exp (2 * π * (1 / A)) * (1 - 21 * (1 / A) ^ 2)) <
      Real.sqrt (QEG.PaperIV.coreR (1 / A)) / (√2 * (1 / A)) := by
  obtain ⟨r1, _⟩ := EWN.coreR_bounds h1 h2
  have hA : 0 < A := by linarith
  have hx : 1 / A ≤ 1 / 137 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hx0 : 0 < 1 / A := by positivity
  have hd0 : 0 < 1 - 21 * (1 / A) ^ 2 := by nlinarith
  have hd1 : 0.99 < 1 - 21 * (1 / A) ^ 2 := by nlinarith
  have he : 1 ≤ Real.exp (2 * π * (1 / A)) := Real.one_le_exp (by positivity)
  have hpi := pi_lt_d2
  have hF : 1 ≤ Real.sqrt (QEG.PaperIV.coreR (1 / A)) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have h2 := sqrt2_lt
  have hs2 : 0 < √2 := by positivity
  have lhs : 2 * π ^ 2 / (Real.exp (2 * π * (1 / A)) * (1 - 21 * (1 / A) ^ 2)) < 21 := by
    rw [div_lt_iff₀ (by positivity)]
    have : 0.99 ≤ Real.exp (2 * π * (1 / A)) * (1 - 21 * (1 / A) ^ 2) := by nlinarith
    have hp2 : π ^ 2 < 9.93 := by nlinarith [pi_pos]
    linarith
  have rhs : 21 < Real.sqrt (QEG.PaperIV.coreR (1 / A)) / (√2 * (1 / A)) := by
    rw [lt_div_iff₀ (by positivity)]
    have : √2 * (1 / A) ≤ 1.4143 / 137 := by
      have := mul_le_mul h2.le hx hx0.le (by norm_num); linarith
    nlinarith
  linarith

/-- **`Z` below the top** (Cor. S11.42, v101): `F_Z/√2 < 2 log(1+√5)` on the derived window. -/
theorem Z_below_top {A : ℝ} (h1 : 137.035998 ≤ A) (h2 : A ≤ 137.036) :
    Real.sqrt (QEG.PaperIV.coreR (1 / A)) / √2 < 2 * Real.log (1 + √5) := by
  obtain ⟨_, r2⟩ := EWN.coreR_bounds h1 h2
  obtain ⟨l1, _⟩ := PackDepthN.log_one_add_sqrt5
  have hF : Real.sqrt (QEG.PaperIV.coreR (1 / A)) ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h2' : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

end QEG.PaperIV.HeavyQuarkN
