module

public import Mathlib

/-!
# Paper V: the three-dimensional massless expansion of the Gaussian block kernel

Supp. Prop. `prop:qeguvgaussiankernel`, eq. `eq:qeguvkernelseries`, proved with explicit remainder.

* `cos_bound6`, `real_cos_bound6`: sixth-order Taylor bound of the cosine (Mathlib stops at fourth
  order; same method through `Complex.exp_bound`).
* `aliasW`, `aliasD`, `aliasTerm`, `aliasQ`, `aliasS`, `kernelReg`, `kernelReg_eq`: in the variables
  `u_i = 1 − cos(p_i/2)`, `y = X/4`, the eight aliases are rational; factoring the vanishing alias
  `D₀ = ∑u − y` gives the regular form `K = 4D₀/(W₀ + D₀Q)`, equal to `4/S` off the pole.
* `aliasTerm_le`, `aliasQ_le`, `kernelReg_den`: the seven other aliases are `O(U)` with denominators
  at least one; the regular denominator stays above `1/2`.
* `kernelReg_bound`: `K = 4s − 4y + 2s² − 2ys + O(U³ + U²|y| + Uy²)`.
* `formFactor`, `aliasDisp`, `kernel3`, `kernel3_eq`, `u_expansion`, `kernel3_expansion`: the
  trigonometric kernel and the expansion
  `K'₀ = −X + ½|p|² − (1/16)X|p|² + (1/32)|p|⁴ − (1/96)∑p_i⁴ + O(X²|p|² + X|p|⁴ + |p|⁶)`.
-/

@[expose] public section

open Complex Finset

namespace QEG.PaperV.Partials

/-- Sixth-order Taylor bound for the complex cosine. -/
theorem cos_bound6 {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)‖ ≤ ‖x‖ ^ 6 * (7 / 4320) :=
  calc
    ‖cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)‖ =
        ‖(exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial) / 2 +
         (exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial) / 2‖ := by
      simp [cos, field, Finset.sum_range_succ, Nat.factorial]
      grind [I_sq, two_ne_zero]
    _ ≤ ‖exp (-x * I) - ∑ m ∈ range 6, (-x * I) ^ m / m.factorial‖ / 2 +
        ‖exp (x * I) - ∑ m ∈ range 6, (x * I) ^ m / m.factorial‖ / 2 := by
      grw [norm_add_le]
      simp
    _ ≤ ‖-x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 +
        ‖x * I‖ ^ 6 * (Nat.succ 6 * (Nat.factorial 6 * (6 : ℕ) : ℝ)⁻¹) / 2 := by
      grw [exp_bound (by simpa) (by simp), exp_bound (by simpa) (by simp)]
    _ ≤ ‖x‖ ^ 6 * (7 / 4320) := by norm_num [Nat.factorial]

/-- Sixth-order Taylor bound for the real cosine. -/
theorem real_cos_bound6 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24)| ≤ |x| ^ 6 * (7 / 4320) := by
  simpa [← ofReal_cos, ← Complex.norm_real, ← Real.norm_eq_abs] using cos_bound6 (x := x) (by simpa)

end QEG.PaperV.Partials
namespace QEG.PaperV.Partials

/-! ## The eight-alias block kernel as a rational function of `u_i = 1 − cos(p_i/2)` -/

/-- Alias weight: `cos²(p/4) = 1 − u/2` for the alias `p/2`, `sin²(p/4) = u/2` for `p/2 + π`. -/
noncomputable def aliasW (a : Bool) (u : ℝ) : ℝ := cond a (u / 2) (1 - u / 2)

/-- Alias dispersion: `1 − cos(p/2) = u` for the alias `p/2`, `1 + cos(p/2) = 2 − u` for `p/2 + π`. -/
noncomputable def aliasD (a : Bool) (u : ℝ) : ℝ := cond a (2 - u) u

/-- One alias term `∏ w / (∑ d − y)`. -/
noncomputable def aliasTerm (a b c : Bool) (u₁ u₂ u₃ y : ℝ) : ℝ :=
  aliasW a u₁ * aliasW b u₂ * aliasW c u₃ / (aliasD a u₁ + aliasD b u₂ + aliasD c u₃ - y)

/-- The sum of the seven aliases with nonvanishing denominator. -/
noncomputable def aliasQ (u₁ u₂ u₃ y : ℝ) : ℝ :=
  aliasTerm true true true u₁ u₂ u₃ y + aliasTerm true true false u₁ u₂ u₃ y +
  aliasTerm true false true u₁ u₂ u₃ y + aliasTerm true false false u₁ u₂ u₃ y +
  aliasTerm false true true u₁ u₂ u₃ y + aliasTerm false true false u₁ u₂ u₃ y +
  aliasTerm false false true u₁ u₂ u₃ y

/-- The full alias sum `S`. -/
noncomputable def aliasS (u₁ u₂ u₃ y : ℝ) : ℝ :=
  aliasTerm false false false u₁ u₂ u₃ y + aliasQ u₁ u₂ u₃ y

/-- The regular form of the massless kernel, `K = 4 D₀ / (W₀ + D₀ Q)`, with `D₀ = ∑u − y` the
denominator of the vanishing alias and `W₀ = ∏(1 − u_i/2)`. -/
noncomputable def kernelReg (u₁ u₂ u₃ y : ℝ) : ℝ :=
  4 * (u₁ + u₂ + u₃ - y) /
    ((1 - u₁ / 2) * (1 - u₂ / 2) * (1 - u₃ / 2) + (u₁ + u₂ + u₃ - y) * aliasQ u₁ u₂ u₃ y)

/-- Away from the pole, the regular form is the kernel `4/S`. -/
theorem kernelReg_eq (u₁ u₂ u₃ y : ℝ) (hD : u₁ + u₂ + u₃ - y ≠ 0)
    (hN : (1 - u₁ / 2) * (1 - u₂ / 2) * (1 - u₃ / 2) + (u₁ + u₂ + u₃ - y) * aliasQ u₁ u₂ u₃ y ≠ 0) :
    4 / aliasS u₁ u₂ u₃ y = kernelReg u₁ u₂ u₃ y := by
  unfold aliasS kernelReg
  have h0 : aliasTerm false false false u₁ u₂ u₃ y =
      (1 - u₁ / 2) * (1 - u₂ / 2) * (1 - u₃ / 2) / (u₁ + u₂ + u₃ - y) := by
    simp [aliasTerm, aliasW, aliasD]
  rw [h0, div_add' _ _ _ hD, div_div_eq_mul_div]
  ring

/-- Bound on one alias weight. -/
noncomputable def aliasWB (a : Bool) (u : ℝ) : ℝ := cond a (|u| / 2) 2

theorem aliasW_le (a : Bool) (u : ℝ) (hu : |u| ≤ 1) : |aliasW a u| ≤ aliasWB a u := by
  cases a
  · simp only [aliasW, aliasWB, cond_false]
    calc |1 - u / 2| ≤ |1| + |u / 2| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one, abs_div]; norm_num; linarith
  · simp [aliasW, aliasWB, abs_div]

/-- **Each of the seven regular aliases is `O(U)`**, `U = |u₁| + |u₂| + |u₃|`, with denominator at
least one. -/
theorem aliasTerm_le (a b c : Bool) (h : ¬ (a = false ∧ b = false ∧ c = false))
    (u₁ u₂ u₃ y : ℝ) (h1 : |u₁| ≤ 1 / 100) (h2 : |u₂| ≤ 1 / 100) (h3 : |u₃| ≤ 1 / 100)
    (hy : |y| ≤ 1 / 100) :
    |aliasTerm a b c u₁ u₂ u₃ y| ≤ 2 * (|u₁| + |u₂| + |u₃|) := by
  have e1 := abs_le.mp h1; have e2 := abs_le.mp h2; have e3 := abs_le.mp h3; have ey := abs_le.mp hy
  have hD : 1 ≤ aliasD a u₁ + aliasD b u₂ + aliasD c u₃ - y := by
    cases a <;> cases b <;> cases c <;> simp_all [aliasD] <;> linarith
  have hB : aliasWB a u₁ * aliasWB b u₂ * aliasWB c u₃ ≤ 2 * (|u₁| + |u₂| + |u₃|) := by
    have a1 := abs_nonneg u₁; have a2 := abs_nonneg u₂; have a3 := abs_nonneg u₃
    cases a <;> cases b <;> cases c <;> simp only [aliasWB, cond_true, cond_false] <;>
      first | (exfalso; exact h ⟨rfl, rfl, rfl⟩) | nlinarith [mul_nonneg a1 a2, mul_nonneg a2 a3, mul_nonneg a1 a3, mul_nonneg (mul_nonneg a1 a2) a3, mul_le_mul h2 h3 a3 (by norm_num : (0:ℝ) ≤ 1 / 100)]
  have w1 := aliasW_le a u₁ (by linarith); have w2 := aliasW_le b u₂ (by linarith)
  have w3 := aliasW_le c u₃ (by linarith)
  have hW : |aliasW a u₁ * aliasW b u₂ * aliasW c u₃| ≤ aliasWB a u₁ * aliasWB b u₂ * aliasWB c u₃ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul w1 w2 (abs_nonneg _) ((abs_nonneg _).trans w1)) w3 (abs_nonneg _)
      (mul_nonneg ((abs_nonneg _).trans w1) ((abs_nonneg _).trans w2))
  unfold aliasTerm
  rw [abs_div, abs_of_pos (show (0:ℝ) < aliasD a u₁ + aliasD b u₂ + aliasD c u₃ - y by linarith)]
  exact (div_le_self (abs_nonneg _) hD).trans (hW.trans hB)

/-- The seven regular aliases together are `O(U)`. -/
theorem aliasQ_le (u₁ u₂ u₃ y : ℝ) (h1 : |u₁| ≤ 1 / 100) (h2 : |u₂| ≤ 1 / 100)
    (h3 : |u₃| ≤ 1 / 100) (hy : |y| ≤ 1 / 100) :
    |aliasQ u₁ u₂ u₃ y| ≤ 14 * (|u₁| + |u₂| + |u₃|) := by
  have t := fun a b c (h : ¬ (a = false ∧ b = false ∧ c = false)) =>
    abs_le.mp (aliasTerm_le a b c h u₁ u₂ u₃ y h1 h2 h3 hy)
  have q1 := t true true true (by simp); have q2 := t true true false (by simp)
  have q3 := t true false true (by simp); have q4 := t true false false (by simp)
  have q5 := t false true true (by simp); have q6 := t false true false (by simp)
  have q7 := t false false true (by simp)
  unfold aliasQ
  rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2,
    q6.1, q6.2, q7.1, q7.2]

set_option maxHeartbeats 2000000 in
/-- **Rational part of the expansion**: with `s = u₁ + u₂ + u₃`, `U = |u₁| + |u₂| + |u₃|`,
`K = 4s − 4y + 2s² − 2ys + R` with `|R| ≤ 128 (U³ + 2U²|y| + U y²)`. -/
theorem kernelReg_bound (u₁ u₂ u₃ y : ℝ) (h1 : |u₁| ≤ 1 / 200) (h2 : |u₂| ≤ 1 / 200)
    (h3 : |u₃| ≤ 1 / 200) (hy : |y| ≤ 1 / 200) :
    |kernelReg u₁ u₂ u₃ y - (4 * (u₁ + u₂ + u₃) - 4 * y + 2 * (u₁ + u₂ + u₃) ^ 2 -
        2 * y * (u₁ + u₂ + u₃))| ≤
      128 * ((|u₁| + |u₂| + |u₃|) ^ 3 + 2 * (|u₁| + |u₂| + |u₃|) ^ 2 * |y| +
        (|u₁| + |u₂| + |u₃|) * y ^ 2) := by
  have a1 := abs_nonneg u₁; have a2 := abs_nonneg u₂; have a3 := abs_nonneg u₃
  have ay := abs_nonneg y
  have hQ := aliasQ_le u₁ u₂ u₃ y (by linarith) (by linarith) (by linarith) (by linarith)
  set U := |u₁| + |u₂| + |u₃| with hU
  set Q := aliasQ u₁ u₂ u₃ y with hQdef
  have hU0 : 0 ≤ U := by positivity
  have hU1 : U ≤ 3 / 200 := by linarith
  -- the pieces
  have hs : |u₁ + u₂ + u₃| ≤ U := abs_add_three _ _ _
  have hD : |u₁ + u₂ + u₃ - y| ≤ U + |y| := (abs_sub _ _).trans (by linarith)
  set A := (u₁ * u₂ + u₁ * u₃ + u₂ * u₃) / 4 - u₁ * u₂ * u₃ / 8 with hA
  have hA2 : |A| ≤ U ^ 2 := by
    have p12 : |u₁ * u₂| = |u₁| * |u₂| := abs_mul _ _
    have p13 : |u₁ * u₃| = |u₁| * |u₃| := abs_mul _ _
    have p23 : |u₂ * u₃| = |u₂| * |u₃| := abs_mul _ _
    have p123 : |u₁ * u₂ * u₃| = |u₁| * |u₂| * |u₃| := by rw [abs_mul, abs_mul]
    have b1 : |u₁ * u₂ + u₁ * u₃ + u₂ * u₃| ≤ |u₁| * |u₂| + |u₁| * |u₃| + |u₂| * |u₃| := by
      rw [← p12, ← p13, ← p23]; exact abs_add_three _ _ _
    calc |A| ≤ |(u₁ * u₂ + u₁ * u₃ + u₂ * u₃) / 4| + |u₁ * u₂ * u₃ / 8| := abs_sub _ _
      _ = |u₁ * u₂ + u₁ * u₃ + u₂ * u₃| / 4 + |u₁ * u₂ * u₃| / 8 := by
          rw [abs_div, abs_div]; norm_num
      _ ≤ (|u₁| * |u₂| + |u₁| * |u₃| + |u₂| * |u₃|) / 4 + |u₁| * |u₂| * |u₃| / 8 := by
          rw [p123]; linarith
      _ ≤ U ^ 2 := by
          rw [hU]; nlinarith [mul_nonneg a1 a2, mul_nonneg a1 a3, mul_nonneg a2 a3,
            mul_nonneg (mul_nonneg a1 a2) a3]
  set D := u₁ + u₂ + u₃ - y with hDdef
  set E := A - (u₁ + u₂ + u₃) / 2 + D * Q with hE
  have hDQ : |D * Q| ≤ (U + |y|) * (14 * U) := by
    rw [abs_mul]; exact mul_le_mul hD hQ (abs_nonneg _) (by positivity)
  have hEl : |E - (-(u₁ + u₂ + u₃) / 2)| ≤ U ^ 2 + 14 * U * (U + |y|) := by
    have : E - (-(u₁ + u₂ + u₃) / 2) = A + D * Q := by rw [hE]; ring
    rw [this]; refine (abs_add_le _ _).trans ?_; nlinarith
  have hElin : |(-(u₁ + u₂ + u₃) / 2)| ≤ U / 2 := by
    rw [neg_div, abs_neg, abs_div]; norm_num; linarith
  have hEU : |E| ≤ U := by
    have := abs_sub_abs_le_abs_sub E (-(u₁ + u₂ + u₃) / 2)
    nlinarith
  have h1E : 1 / 2 ≤ 1 + E := by have := (abs_le.mp hEU).1; linarith
  have hN : |-(u₁ + u₂ + u₃) / 2 - E + E * (-(u₁ + u₂ + u₃) / 2)| ≤ 16 * (U ^ 2 + U * |y|) := by
    have e1 : |-(u₁ + u₂ + u₃) / 2 - E| ≤ U ^ 2 + 14 * U * (U + |y|) := by
      rw [abs_sub_comm]; exact hEl
    have e2 : |E * (-(u₁ + u₂ + u₃) / 2)| ≤ U * (U / 2) := by
      rw [abs_mul]; exact mul_le_mul hEU hElin (abs_nonneg _) hU0
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have hW : (1 - u₁ / 2) * (1 - u₂ / 2) * (1 - u₃ / 2) + D * Q = 1 + E := by rw [hE, hA]; ring
  have hK : kernelReg u₁ u₂ u₃ y - (4 * (u₁ + u₂ + u₃) - 4 * y + 2 * (u₁ + u₂ + u₃) ^ 2 -
      2 * y * (u₁ + u₂ + u₃)) =
      4 * D * (-(u₁ + u₂ + u₃) / 2 - E + E * (-(u₁ + u₂ + u₃) / 2)) / (1 + E) := by
    have hne : (1 + E) ≠ 0 := by linarith
    unfold kernelReg
    rw [← hQdef, ← hDdef, hW]
    field_simp
    rw [hDdef]; ring
  rw [hK, abs_div, abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 + E),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [div_le_iff₀ (by linarith)]
  have hDN : |D| * |-(u₁ + u₂ + u₃) / 2 - E + E * (-(u₁ + u₂ + u₃) / 2)| ≤
      (U + |y|) * (16 * (U ^ 2 + U * |y|)) :=
    mul_le_mul hD hN (abs_nonneg _) (by positivity)
  have hB0 : 0 ≤ 128 * (U ^ 3 + 2 * U ^ 2 * |y| + U * y ^ 2) := by positivity
  have hB := mul_le_mul_of_nonneg_left h1E hB0
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have : (U + |y|) * (16 * (U ^ 2 + U * |y|)) * 4 = 128 * (U ^ 3 + 2 * U ^ 2 * |y| + U * y ^ 2) * (1 / 2) := by
    rw [hy2]; ring
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The denominator of the regular kernel stays above `1/2` on the window. -/
theorem kernelReg_den (u₁ u₂ u₃ y : ℝ) (h1 : |u₁| ≤ 1 / 200) (h2 : |u₂| ≤ 1 / 200)
    (h3 : |u₃| ≤ 1 / 200) (hy : |y| ≤ 1 / 200) :
    1 / 2 ≤ (1 - u₁ / 2) * (1 - u₂ / 2) * (1 - u₃ / 2) + (u₁ + u₂ + u₃ - y) * aliasQ u₁ u₂ u₃ y := by
  have a1 := abs_nonneg u₁; have a2 := abs_nonneg u₂; have a3 := abs_nonneg u₃
  have hQ := aliasQ_le u₁ u₂ u₃ y (by linarith) (by linarith) (by linarith) (by linarith)
  have e1 := abs_le.mp h1; have e2 := abs_le.mp h2; have e3 := abs_le.mp h3; have ey := abs_le.mp hy
  have hD : |u₁ + u₂ + u₃ - y| ≤ 1 / 50 := (abs_sub _ _).trans (by
    linarith [abs_add_three u₁ u₂ u₃])
  have hDQ : |(u₁ + u₂ + u₃ - y) * aliasQ u₁ u₂ u₃ y| ≤ 1 / 50 * (14 * (3 / 200)) := by
    rw [abs_mul]; exact mul_le_mul hD (hQ.trans (by linarith)) (abs_nonneg _) (by norm_num)
  have hW : 9 / 10 ≤ (1 - u₁ / 2) * (1 - u₂ / 2) * (1 - u₃ / 2) := by
    have f1 : 0 ≤ 1 - u₁ / 2 := by linarith
    have f2 : 0 ≤ 1 - u₂ / 2 := by linarith
    nlinarith [mul_nonneg f1 f2]
  have := (abs_le.mp hDQ).1
  linarith

end QEG.PaperV.Partials

namespace QEG.PaperV.Partials

/-! ## The three-dimensional kernel and its massless expansion -/

/-- Squared form factor of an alias: `cos²(p/4)` for `p/2`, `sin²(p/4)` for `p/2 + π`. -/
noncomputable def formFactor (a : Bool) (p : ℝ) : ℝ := cond a (Real.sin (p / 4) ^ 2) (Real.cos (p / 4) ^ 2)

/-- Fine nearest-neighbour dispersion at the alias momentum `p/2` or `p/2 + π`. -/
noncomputable def aliasDisp (a : Bool) (p : ℝ) : ℝ := 1 - Real.cos (p / 2 + cond a Real.pi 0)

/-- **The exact massless one-step kernel in three dimensions**: the block form factor factorizes,
and the eight aliases give `K'₀(p, X) = 4 [∑_a ∏ F_{a_i}(p_i) / (∑ (1 − cos q_i) − X/4)]⁻¹`. -/
noncomputable def kernel3 (p₁ p₂ p₃ X : ℝ) : ℝ :=
  4 / ∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
    formFactor a p₁ * formFactor b p₂ * formFactor c p₃ /
      (aliasDisp a p₁ + aliasDisp b p₂ + aliasDisp c p₃ - X / 4)

theorem formFactor_eq (a : Bool) (p : ℝ) : formFactor a p = aliasW a (1 - Real.cos (p / 2)) := by
  have h : Real.cos (p / 2) = 2 * Real.cos (p / 4) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have hs := Real.sin_sq_add_cos_sq (p / 4)
  cases a <;> simp only [formFactor, aliasW, cond_true, cond_false] <;> rw [h] <;> linarith

theorem aliasDisp_eq (a : Bool) (p : ℝ) : aliasDisp a p = aliasD a (1 - Real.cos (p / 2)) := by
  cases a <;> simp [aliasDisp, aliasD, Real.cos_add_pi] ; ring

/-- The kernel in the variables `u_i = 1 − cos(p_i/2)`, `y = X/4`. -/
theorem kernel3_eq (p₁ p₂ p₃ X : ℝ) :
    kernel3 p₁ p₂ p₃ X = 4 / aliasS (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2))
      (1 - Real.cos (p₃ / 2)) (X / 4) := by
  unfold kernel3 aliasS aliasQ aliasTerm
  simp only [Fintype.sum_bool, formFactor_eq, aliasDisp_eq]
  ring

/-- `0 ≤ 1 − cos x ≤ x²/2`. -/
theorem one_sub_cos_le (x : ℝ) : 0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  refine ⟨by linarith [Real.cos_le_one x], by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]⟩

/-- `u = 1 − cos(p/2) = p²/8 − p⁴/384 + e` with `|e| ≤ p⁶/1000` for `p² ≤ 1`. -/
theorem u_expansion (p : ℝ) (hp : p ^ 2 ≤ 1) :
    |(1 - Real.cos (p / 2)) - (p ^ 2 / 8 - p ^ 4 / 384)| ≤ p ^ 6 / 1000 := by
  have hx : |p / 2| ≤ 1 := by
    rw [abs_div, abs_two, div_le_one (by norm_num)]
    have : |p| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact hp
    linarith
  have hb := real_cos_bound6 hx
  have e : (1 - Real.cos (p / 2)) - (p ^ 2 / 8 - p ^ 4 / 384) =
      -(Real.cos (p / 2) - (1 - (p / 2) ^ 2 / 2 + (p / 2) ^ 4 / 24)) := by ring
  rw [e, abs_neg]
  refine hb.trans ?_
  have : |p / 2| ^ 6 = p ^ 6 / 64 := by
    rw [pow_abs, abs_of_nonneg (by positivity)]; ring
  rw [this]
  have : 0 ≤ p ^ 6 := by positivity
  linarith

set_option maxHeartbeats 4000000 in
/-- **Massless expansion of the three-dimensional kernel** (Supp. Prop. `prop:qeguvgaussiankernel`):
with `|p|² = p₁² + p₂² + p₃² ≤ 1/25` and `|X| ≤ 1/50`, the regular kernel (which is `K'₀` away from
its pole) satisfies
`K'₀(p, X) = −X + ½|p|² − (1/16) X|p|² + (1/32)|p|⁴ − (1/96) ∑ p_i⁴ + R`,
`|R| ≤ 2 (X²|p|² + |X||p|⁴ + |p|⁶)`. -/
theorem kernel3_expansion (p₁ p₂ p₃ X : ℝ) (hp : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 ≤ 1 / 25)
    (hX : |X| ≤ 1 / 50) :
    |kernelReg (1 - Real.cos (p₁ / 2)) (1 - Real.cos (p₂ / 2)) (1 - Real.cos (p₃ / 2)) (X / 4) -
        (-X + (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) / 2 - X * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) / 16 +
          (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) ^ 2 / 32 - (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4) / 96)| ≤
      2 * (X ^ 2 * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) + |X| * (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) ^ 2 +
        (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) ^ 3) := by
  set P := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 with hP
  set u₁ := 1 - Real.cos (p₁ / 2) with hu₁
  set u₂ := 1 - Real.cos (p₂ / 2) with hu₂
  set u₃ := 1 - Real.cos (p₃ / 2) with hu₃
  have q1 := sq_nonneg p₁; have q2 := sq_nonneg p₂; have q3 := sq_nonneg p₃
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨c1, d1⟩ := one_sub_cos_le (p₁ / 2)
  obtain ⟨c2, d2⟩ := one_sub_cos_le (p₂ / 2)
  obtain ⟨c3, d3⟩ := one_sub_cos_le (p₃ / 2)
  rw [← hu₁] at c1 d1; rw [← hu₂] at c2 d2; rw [← hu₃] at c3 d3
  have b1 : u₁ ≤ p₁ ^ 2 / 8 := by linarith [show (p₁ / 2) ^ 2 / 2 = p₁ ^ 2 / 8 by ring]
  have b2 : u₂ ≤ p₂ ^ 2 / 8 := by linarith [show (p₂ / 2) ^ 2 / 2 = p₂ ^ 2 / 8 by ring]
  have b3 : u₃ ≤ p₃ ^ 2 / 8 := by linarith [show (p₃ / 2) ^ 2 / 2 = p₃ ^ 2 / 8 by ring]
  have au1 : |u₁| = u₁ := abs_of_nonneg c1
  have au2 : |u₂| = u₂ := abs_of_nonneg c2
  have au3 : |u₃| = u₃ := abs_of_nonneg c3
  have hy : |X / 4| = |X| / 4 := by rw [abs_div]; norm_num
  have hR := kernelReg_bound u₁ u₂ u₃ (X / 4) (by rw [au1]; linarith) (by rw [au2]; linarith)
    (by rw [au3]; linarith) (by rw [hy]; linarith)
  rw [au1, au2, au3, hy] at hR
  -- Taylor pieces
  have t1 := u_expansion p₁ (by linarith)
  have t2 := u_expansion p₂ (by linarith)
  have t3 := u_expansion p₃ (by linarith)
  set e₁ := u₁ - (p₁ ^ 2 / 8 - p₁ ^ 4 / 384) with he₁
  set e₂ := u₂ - (p₂ ^ 2 / 8 - p₂ ^ 4 / 384) with he₂
  set e₃ := u₃ - (p₃ ^ 2 / 8 - p₃ ^ 4 / 384) with he₃
  have s4 : p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 ≤ P ^ 2 := by rw [hP]; nlinarith [mul_nonneg q1 q2, mul_nonneg q1 q3, mul_nonneg q2 q3]
  have s6 : p₁ ^ 6 + p₂ ^ 6 + p₃ ^ 6 ≤ P ^ 3 := by
    rw [hP]; nlinarith [mul_nonneg q1 q2, mul_nonneg q1 q3, mul_nonneg q2 q3,
      mul_nonneg (mul_nonneg q1 q2) q3, pow_nonneg q1 2, pow_nonneg q2 2, pow_nonneg q3 2]
  have s40 : 0 ≤ p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4 := by positivity
  have he : |e₁ + e₂ + e₃| ≤ P ^ 3 / 1000 := by
    refine (abs_add_three _ _ _).trans ?_; linarith
  set r := -(p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4) / 384 + (e₁ + e₂ + e₃) with hr
  have hs : u₁ + u₂ + u₃ = P / 8 + r := by rw [hr, he₁, he₂, he₃, hP]; ring
  have hP1 : P ≤ 1 / 25 := hp
  have hrb : |r| ≤ P ^ 2 / 300 := by
    rw [hr]; refine (abs_add_le _ _).trans ?_
    rw [neg_div, abs_neg, abs_div, abs_of_nonneg s40]
    have : P ^ 3 ≤ P ^ 2 / 25 := by nlinarith [sq_nonneg P]
    norm_num; linarith
  have hPT : (4 * (u₁ + u₂ + u₃) - 4 * (X / 4) + 2 * (u₁ + u₂ + u₃) ^ 2 - 2 * (X / 4) * (u₁ + u₂ + u₃)) -
      (-X + P / 2 - X * P / 16 + P ^ 2 / 32 - (p₁ ^ 4 + p₂ ^ 4 + p₃ ^ 4) / 96) =
      4 * (e₁ + e₂ + e₃) + 2 * r * (P / 4 + r) - X / 2 * r := by
    rw [hs, hr]; ring
  have hPTb : |4 * (e₁ + e₂ + e₃) + 2 * r * (P / 4 + r) - X / 2 * r| ≤ P ^ 3 + |X| * P ^ 2 := by
    have r0 := abs_nonneg r
    have k1 : |4 * (e₁ + e₂ + e₃)| ≤ 4 * (P ^ 3 / 1000) := by rw [abs_mul]; norm_num; linarith
    have k2 : |2 * r * (P / 4 + r)| ≤ 2 * (P ^ 2 / 300) * (P / 4 + P ^ 2 / 300) := by
      rw [abs_mul, abs_mul, abs_two]
      have : |P / 4 + r| ≤ P / 4 + P ^ 2 / 300 := (abs_add_le _ _).trans (by
        rw [abs_div, abs_of_nonneg hP0]; norm_num; linarith)
      exact mul_le_mul (by linarith) this (abs_nonneg _) (by positivity)
    have k3 : |X / 2 * r| ≤ |X| / 2 * (P ^ 2 / 300) := by
      rw [abs_mul, abs_div, abs_two]; exact mul_le_mul_of_nonneg_left hrb (by positivity)
    have : 2 * (P ^ 2 / 300) * (P / 4 + P ^ 2 / 300) ≤ P ^ 3 / 100 := by
      nlinarith [mul_le_mul_of_nonneg_left hP1 (pow_nonneg hP0 3), pow_nonneg hP0 3]
    calc _ ≤ |4 * (e₁ + e₂ + e₃) + 2 * r * (P / 4 + r)| + |X / 2 * r| := abs_sub _ _
      _ ≤ |4 * (e₁ + e₂ + e₃)| + |2 * r * (P / 4 + r)| + |X / 2 * r| := by
          gcongr; exact abs_add_le _ _
      _ ≤ P ^ 3 + |X| * P ^ 2 := by nlinarith [abs_nonneg X]
  -- the rational remainder in terms of P and X
  have hU : u₁ + u₂ + u₃ ≤ P / 8 := by rw [hP]; linarith
  have hU0 : 0 ≤ u₁ + u₂ + u₃ := by linarith
  have ax := abs_nonneg X
  have hRb : 128 * ((u₁ + u₂ + u₃) ^ 3 + 2 * (u₁ + u₂ + u₃) ^ 2 * (|X| / 4) +
      (u₁ + u₂ + u₃) * (X / 4) ^ 2) ≤ X ^ 2 * P + |X| * P ^ 2 + P ^ 3 := by
    have g1 : (u₁ + u₂ + u₃) ^ 3 ≤ (P / 8) ^ 3 := pow_le_pow_left₀ hU0 hU 3
    have g2 : (u₁ + u₂ + u₃) ^ 2 ≤ (P / 8) ^ 2 := pow_le_pow_left₀ hU0 hU 2
    have g3 : (u₁ + u₂ + u₃) * (X / 4) ^ 2 ≤ P / 8 * (X / 4) ^ 2 :=
      mul_le_mul_of_nonneg_right hU (sq_nonneg _)
    have g2' : (u₁ + u₂ + u₃) ^ 2 * (|X| / 4) ≤ (P / 8) ^ 2 * (|X| / 4) :=
      mul_le_mul_of_nonneg_right g2 (by positivity)
    nlinarith
  calc _ = |(kernelReg u₁ u₂ u₃ (X / 4) - (4 * (u₁ + u₂ + u₃) - 4 * (X / 4) +
          2 * (u₁ + u₂ + u₃) ^ 2 - 2 * (X / 4) * (u₁ + u₂ + u₃))) +
        (4 * (e₁ + e₂ + e₃) + 2 * r * (P / 4 + r) - X / 2 * r)| := by rw [← hPT]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by
        have := mul_nonneg (sq_nonneg X) hP0
        have := mul_nonneg ax (sq_nonneg P)
        linarith [hR, hRb, hPTb])

end QEG.PaperV.Partials
