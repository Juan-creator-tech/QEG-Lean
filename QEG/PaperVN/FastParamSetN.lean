module

public import QEG.PaperVN.FastParamRemN

/-!
# The set of complex block parameters (Paper V, Supplement, Lemma S1.44, step «Dependence on the block parameters»,
eleventh part)

The open set `UP γ` of complex block parameters: chart coordinates with real parts in the factor-two window and
imaginary parts below `γ/10⁹`, masses with real parts above the reference masses `m₀ = (−10⁻⁷⁴, −5γ − 10⁻⁷⁴)` and
imaginary parts below `10⁻⁷⁴`. On `UP γ`, with the representation on the vacuum of `m₀`:

* `fastVar_le_wide`: the variance bound `𝔳(μ) ≤ 0.357` for `μ ≥ −10⁻³`;
* `aC_props`: `Re a_j(p) > a_j(m₀) ≥ 0.99` and `|arg a_j(p)| ≤ 2·10⁻⁷⁴`;
* `omg_ge`: the complex frequencies have real part at least `0.86`;
* `kapP_bounds`: the mode amplitudes obey `|Re κ_j| ≤ 1`, `|Im κ_j| ≤ 10⁻⁷⁴ Re κ_j`.
-/

@[expose] public section

namespace QEG.PaperVN.FastParamSet

open Complex QEG.PaperVN.FastParam QEG.PaperVN.FastComplexFreq QEG.Unification.Chain

/-- **The variance bound on a wider range of masses**: `𝔳(μ) ≤ 0.357` for `μ ≥ −10⁻³`. -/
theorem fastVar_le_wide {μ : ℝ} (hμ : -(1 / 1000) ≤ μ) : QEG.N.Gravity.CanonicalStep.fastVar μ ≤ 0.357 := by
  unfold QEG.N.Gravity.CanonicalStep.fastVar
  push_cast
  have h1 : 0.9994 ≤ Real.sqrt (1 + μ) := QEG.UnifN.sqrt_lower (by norm_num) (by nlinarith)
  have h2 : 1.4138 ≤ Real.sqrt (2 + μ) := QEG.UnifN.sqrt_lower (by norm_num) (by nlinarith)
  have h3 : 1.7317 ≤ Real.sqrt (3 + μ) := QEG.UnifN.sqrt_lower (by norm_num) (by nlinarith)
  have e1 : 3 / Real.sqrt (1 + μ) ≤ 3 / 0.9994 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h1
  have e2 : 3 / Real.sqrt (2 + μ) ≤ 3 / 1.4138 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2
  have e3 : 1 / Real.sqrt (3 + μ) ≤ 1 / 1.7317 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  have : 3 / (0.9994 : ℝ) + 3 / 1.4138 + 1 / 1.7317 ≤ 16 * 0.357 := by norm_num
  nlinarith

/-- the reference masses of the representation -/
def m0τ : ℝ := -(1e-74)

/-- the reference masses of the representation -/
def m0S (γ : ℝ) : ℝ := -(5 * γ) - 1e-74

/-- **The open set of complex block parameters.** -/
def UP (γ : ℝ) : Set (Fin 5 → ℂ) :=
  {p | 9 * γ / 2 < (p 0).re ∧ (p 0).re < 18 * γ ∧ 3 * γ < (p 1).re ∧ (p 1).re < 12 * γ ∧
    γ / 2 < (p 2).re ∧ (p 2).re < 2 * γ ∧
    |(p 0).im| < γ / 1e9 ∧ |(p 1).im| < γ / 1e9 ∧ |(p 2).im| < γ / 1e9 ∧
    -(1e-74) < (p 3).re ∧ -(5 * γ) - 1e-74 < (p 4).re ∧ |(p 3).im| < 1e-74 ∧ |(p 4).im| < 1e-74}

theorem isOpen_UP (γ : ℝ) : IsOpen (UP γ) := by
  have c : ∀ k : Fin 5, Continuous fun p : Fin 5 → ℂ => (p k).re := fun k =>
    continuous_re.comp (continuous_apply k)
  have d : ∀ k : Fin 5, Continuous fun p : Fin 5 → ℂ => |(p k).im| := fun k =>
    (continuous_im.comp (continuous_apply k)).abs
  simp only [UP, Set.setOf_and]
  repeat' apply IsOpen.inter
  all_goals first
    | exact isOpen_lt continuous_const (c _)
    | exact isOpen_lt (c _) continuous_const
    | exact isOpen_lt (d _) continuous_const

theorem aC_re (p : Fin 5 → ℂ) (j : Fin 42) :
    (aC p j).re = fastS j + (if (fastIndex j).2 = 0 then (p 3).re else (p 4).re) ∧
    (aC p j).im = (if (fastIndex j).2 = 0 then (p 3).im else (p 4).im) := by
  unfold aC; split_ifs <;> simp

/-- **The squared frequencies on `UP γ`.** -/
theorem aC_props {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {p : Fin 5 → ℂ} (hp : p ∈ UP γ) (j : Fin 42) :
    0.99 ≤ a0 m0τ (m0S γ) j ∧ a0 m0τ (m0S γ) j ≤ (aC p j).re ∧ |(aC p j).im| ≤ 1e-74 ∧
      |arg (aC p j)| ≤ 2e-74 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h3, h4, i3, i4⟩ := hp
  have hs := (fast_char_range (fastIndex j).1.succ (Fin.succ_ne_zero _)).1
  have hS : 1 ≤ fastS j := by unfold fastS; exact hs
  obtain ⟨hre, him⟩ := aC_re p j
  have hA : 0.99 ≤ a0 m0τ (m0S γ) j := by
    unfold a0 QEG.UnifN.fastM m0τ m0S; split_ifs <;> linarith
  have hB : a0 m0τ (m0S γ) j ≤ (aC p j).re := by
    rw [hre]; unfold a0 QEG.UnifN.fastM m0τ m0S; split_ifs <;> linarith
  have hC : |(aC p j).im| ≤ 1e-74 := by
    rw [him]; split_ifs <;> linarith
  refine ⟨hA, hB, hC, ?_⟩
  have hpos : 0 < (aC p j).re := by linarith
  refine (abs_arg_le hpos).trans ?_
  rw [div_le_iff₀ hpos]; nlinarith

/-- **The complex frequencies have real part at least `0.86`.** -/
theorem omg_ge {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {p : Fin 5 → ℂ} (hp : p ∈ UP γ) (j : Fin 42) :
    (0.86 : ℝ) ≤ (omgP p j).re := by
  obtain ⟨hA, hB, -, harg⟩ := aC_props hγ hγ1 hp j
  have hpos : 0 < (aC p j).re := by linarith
  have h := omegaC_re hpos
  have hs : 0.99 ≤ Real.sqrt (aC p j).re := QEG.UnifN.sqrt_lower (by norm_num) (by nlinarith)
  have ha2 : arg (aC p j) ^ 2 ≤ (2e-74) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) harg 2
  unfold omgP
  nlinarith

/-- **The mode amplitudes factor** as a positive real times the amplitude relative to the real part. -/
theorem kapP_factor {m0τ' m0S' : ℝ} {p : Fin 5 → ℂ} {j : Fin 42} (h0 : 0 < a0 m0τ' m0S' j)
    (hre : 0 < (aC p j).re) :
    kapP m0τ' m0S' p j =
      (Real.exp (-(Real.log (aC p j).re - Real.log (a0 m0τ' m0S' j)) / 4) : ℂ) * kappa (aC p j) := by
  unfold kapP kappa
  rw [ofReal_exp, ← exp_add]
  congr 1
  rw [ofReal_div, ofReal_neg, ofReal_sub, ofReal_log hre.le, ofReal_log h0.le]
  push_cast
  ring

/-- **The mode amplitudes on `UP γ`**: `|Re κ_j| ≤ 1` and `|Im κ_j| ≤ 10⁻⁷⁴ Re κ_j`. -/
theorem kapP_bounds {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {p : Fin 5 → ℂ} (hp : p ∈ UP γ) (j : Fin 42) :
    |(kapP m0τ (m0S γ) p j).re| ≤ 1 ∧ |(kapP m0τ (m0S γ) p j).im| ≤ 1e-74 * (kapP m0τ (m0S γ) p j).re := by
  obtain ⟨hA, hB, -, harg⟩ := aC_props hγ hγ1 hp j
  have h0 : 0 < a0 m0τ (m0S γ) j := by linarith
  have hpos : 0 < (aC p j).re := by linarith
  rw [kapP_factor h0 hpos]
  set t := Real.exp (-(Real.log (aC p j).re - Real.log (a0 m0τ (m0S γ) j)) / 4)
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := Real.log_le_log h0 hB
    linarith
  have hre : ((t : ℂ) * kappa (aC p j)).re = t * (kappa (aC p j)).re := by simp
  have him : ((t : ℂ) * kappa (aC p j)).im = t * (kappa (aC p j)).im := by simp
  rw [hre, him]
  have hk1 := abs_kappa_re_le hpos
  have hkp := kappa_re_pos hpos
  have hki := kappa_im_le hpos (harg.trans (by norm_num))
  constructor
  · rw [abs_mul, abs_of_pos ht0]
    calc t * |(kappa (aC p j)).re| ≤ 1 * 1 := mul_le_mul ht1 hk1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  · rw [abs_mul, abs_of_pos ht0]
    have : |(kappa (aC p j)).im| ≤ 1e-74 * (kappa (aC p j)).re := by
      refine hki.trans ?_
      have := mul_le_mul_of_nonneg_right (show |arg (aC p j)| / 2 ≤ 1e-74 by linarith) hkp.le
      linarith
    nlinarith

open QEG.PaperVN.FastComplexS QEG.PaperVN.FastComplexBound QEG.PaperVN.FastFeshbach in
/-- **The vertex is bounded below on `UP γ`**: `Re V(p, z) ≥ −10⁷γ` on the closed unit ball of retained fields. -/
theorem vertP_lower {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {p : Fin 5 → ℂ} (hp : p ∈ UP γ)
    {z : Fin 6 → ℂ} (hz : nc z ≤ 1) (y : Fin 42 → ℝ) : -(1e7 * γ) ≤ (vertP m0τ (m0S γ) p z y).re := by
  have hk := fun j => (kapP_bounds hγ hγ1 hp j).2
  obtain ⟨l0, u0, l1, u1, l2, u2, i0, i1, i2, -⟩ := hp
  have e0 : uP p 0 = p 0 := rfl
  have e1 : uP p 1 = p 1 := rfl
  have e2 : uP p 2 = p 2 := rfl
  unfold vertP
  refine re_vertS_lower hγ (by norm_num : (0 : ℝ) ≤ 1e-74) (by norm_num) (uP p)
    (by rw [e0]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith)
    (by rw [e0, abs_le]; constructor <;> linarith) (by rw [e1, abs_le]; constructor <;> linarith)
    (by rw [e2, abs_le]; constructor <;> linarith)
    (by rw [e0]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith)
    _ _ hk (nc_wz hz) y

open QEG.PaperVN.FastComplexS QEG.PaperVN.FastComplexBound QEG.PaperVN.FastFeshbach QEG.PaperVN.FastCell
  QEG.PaperVN.FastHermite in
/-- **The vacuum moment on `UP γ`**: `∫ |V(p, z)|² ≤ (3·10³γ)²` over the reference vacuum. -/
theorem vacP_UP (hχ : ChiSq6) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 5.228e-96) {p : Fin 5 → ℂ} (hp : p ∈ UP γ)
    {z : Fin 6 → ℂ} (hz : nc z ≤ 1) :
    ∫ y, ‖vertP m0τ (m0S γ) p z y‖ ^ 2 ∂QEG.PaperVN.FastCell.vac m0τ (m0S γ) ≤ (3e3 * γ) ^ 2 := by
  have hk := kapP_bounds hγ hγ1 hp
  obtain ⟨l0, u0, l1, u1, l2, u2, i0, i1, i2, -⟩ := hp
  have hmin : -(1 / 1000) ≤ min m0τ (m0S γ) := by
    unfold m0τ m0S; refine le_min ?_ ?_ <;> nlinarith
  have hμ : -(1 / 4) ≤ min m0τ (m0S γ) := le_trans (by norm_num) hmin
  set w := QEG.N.Gravity.CanonicalStep.fastVar (min m0τ (m0S γ))
  have hw0 : 0 ≤ w := QEG.PaperVN.PoleCells.fastVar_nonneg _
  have hw1 : w ≤ 0.357 := fastVar_le_wide hmin
  have e0 : uP p 0 = p 0 := rfl
  have e1 : uP p 1 = p 1 := rfl
  have e2 : uP p 2 = p 2 := rfl
  have hV := QEG.PaperVN.FastParamVac.vacP_L2 hχ hμ (g := 2 * γ) (ε := γ / 1e9) (δ := 1e-74) (T := 1)
    (by linarith) (by positivity) (by norm_num) (by norm_num) (by rw [one_pow, one_mul]; linarith) (uP p)
    (by rw [e0, abs_le]; constructor <;> linarith) (by rw [e1, abs_le]; constructor <;> linarith)
    (by rw [e2, abs_le]; constructor <;> linarith)
    (by rw [e0]; linarith) (by rw [e1]; linarith) (by rw [e2]; linarith)
    (fun j => (kapP m0τ (m0S γ) p j).re) (fun j => (kapP m0τ (m0S γ) p j).im) (fun j => (hk j).1)
    (fun j => (hk j).2) (nc_wz hz)
  have hM := (QEG.PaperVN.EtaRemainder.vacuum_const w γ hw0 hw1 hγ).1
  rw [one_pow, one_mul] at hV
  refine hV.trans ?_
  have hM0 : 0 ≤ 5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16 := by positivity
  have h7 : (1 + (1e-74 : ℝ)) ^ 7 ≤ 1.0001 := by norm_num
  have hin : (1 + (1e-74 : ℝ)) ^ 7 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16) + 11520 * 1e-74 ≤ 96.72 := by
    nlinarith
  have hg : (18 * (2 * γ + γ / 1e9)) ^ 2 ≤ 1297 * γ ^ 2 := by nlinarith
  have hpos : 0 ≤ (1 + (1e-74 : ℝ)) ^ 7 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16) + 11520 * 1e-74 := by positivity
  calc (18 * (2 * γ + γ / 1e9)) ^ 2 * 64 *
        ((1 + (1e-74 : ℝ)) ^ 7 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16) + 11520 * 1e-74)
      ≤ 1297 * γ ^ 2 * 64 * 96.72 := by
        have := mul_le_mul hg (le_refl (64 : ℝ)) (by norm_num) (by positivity)
        exact mul_le_mul this hin hpos (by positivity)
    _ ≤ (3e3 * γ) ^ 2 := by nlinarith [sq_nonneg γ]

end QEG.PaperVN.FastParamSet
