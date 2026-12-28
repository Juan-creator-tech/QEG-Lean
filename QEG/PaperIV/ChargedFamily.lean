module

public import Mathlib

/-!
# Paper IV v88, Theorems 10.13 and 10.14: the primitive charged constructions and their order

* `factor_decomposition`, `projective_lift`, `primitive_iff`, `primitive_card` (Theorem 10.13): a
  construction of the sector `|n| = 1` is an occupation `k` of the unique radial mode and a value
  `ε ∈ ℤ₂` of the order-two projective character; its factor `r^k s^ε` is the product of
  `k + ε.val` primitive characters (multigraded (P3)), and the primitive constructions are exactly
  three.
* `charged_order` (Theorem 10.14): for `0 < α < 1/100`, any closed-return factor `c ∈ [1,2]` and any
  self-return factor `D ∈ [1,2]`,
  `1 < (3/(2α)) e^α f(α/5)^{1/2} c < (8π/α) e^{4α/3}/D`.
-/

@[expose] public section

open Real

namespace QEG.PaperIV.ChargedFamily

/-- **Factor decomposition (Proposition 10.8 (P3), multigraded form)**: the character of the
construction `(k, ε)` is `r^k · s^{ε}`, with `r` the primitive radial character and `s` the primitive
projective character (`s² = 1`), `ε` taken at its minimal lift `ε.val ∈ {0,1}`; it is the product of
`k + ε.val` primitive characters. -/
theorem factor_decomposition (r s : ℝ) (k : ℕ) (ε : ZMod 2) :
    r ^ k * s ^ ε.val = (List.replicate k r ++ List.replicate ε.val s).prod ∧
    (List.replicate k r ++ List.replicate ε.val s).length = k + ε.val := by
  simp [List.prod_append, List.prod_replicate]

/-- The minimal lift is well defined on `ℤ₂`: `s² = 1` makes `s^{ε.val}` the character of `ε`
for every integer representative. -/
theorem projective_lift {s : ℝ} (hs : s * s = 1) (q : ℤ) (hq : s ≠ 0) :
    s ^ q = s ^ ((q : ZMod 2).val) := by
  have hs2 : s ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hs
  have hq' : q = 2 * (q / 2) + q % 2 := by omega
  have hmod : ((q : ZMod 2).val : ℤ) = q % 2 := by
    rw [ZMod.val_intCast]; rfl
  rw [show s ^ ((q : ZMod 2).val) = s ^ (((q : ZMod 2).val : ℕ) : ℤ) by rw [zpow_natCast], hmod]
  conv_lhs => rw [hq', zpow_add₀ hq, zpow_mul, hs2, one_zpow, one_mul]

/-- The number of primitive characters in the factor of `(k, ε)`. -/
def primitiveCount (x : ℕ × ZMod 2) : ℕ := x.1 + x.2.val

/-- **Theorem 10.13**: the constructions whose factor is a single primitive character or none
(`primitiveCount ≤ 1`) are the ground closure `(0,0)`, the radial-interface construction `(1,0)`
and the terminal construction `(0,1)`. -/
theorem primitive_iff (x : ℕ × ZMod 2) :
    primitiveCount x ≤ 1 ↔ x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) := by
  obtain ⟨k, ε⟩ := x
  have hv : ε = 0 ∨ ε = 1 := (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) ε
  rcases hv with rfl | rfl
  · simp [primitiveCount, Prod.ext_iff]; omega
  · have : (1 : ZMod 2).val = 1 := rfl
    simp [primitiveCount, Prod.ext_iff, this]

theorem primitive_card :
    ({(0, 0), (1, 0), (0, 1)} : Finset (ℕ × ZMod 2)).card = 3 := by decide

/-- **Theorem 10.14 (order)**. -/
theorem charged_order {α c D : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 100) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hD1 : 1 ≤ D) (hD2 : D ≤ 2) :
    1 < 3 / (2 * α) * exp α * √((1 - α / 5) / (1 + α / 5)) * c ∧
    3 / (2 * α) * exp α * √((1 - α / 5) / (1 + α / 5)) * c < 8 * π / α * exp (4 * α / 3) / D := by
  set s := √((1 - α / 5) / (1 + α / 5))
  have hq0 : 0 < (1 - α / 5) / (1 + α / 5) := by apply div_pos <;> linarith
  have hq1 : (1 - α / 5) / (1 + α / 5) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hq2 : 81 / 100 ≤ (1 - α / 5) / (1 + α / 5) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hs1 : s ≤ 1 := by rw [show (1:ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hq1
  have hs2 : 9 / 10 ≤ s := by
    rw [show (9 / 10 : ℝ) = √(81 / 100) by
      rw [show (81 / 100 : ℝ) = (9 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hq2
  have he1 : 1 ≤ exp α := by simpa using Real.exp_le_exp.mpr hα0.le
  have he3 : exp α < 3 := by
    have := Real.exp_one_lt_d9
    have : exp α ≤ exp 1 := Real.exp_le_exp.mpr (by linarith)
    linarith
  have he4 : 1 ≤ exp (4 * α / 3) := by
    have := Real.exp_le_exp.mpr (show (0:ℝ) ≤ 4 * α / 3 by linarith); simpa using this
  have hA : 0 < 3 / (2 * α) := by positivity
  have hπ := Real.pi_gt_three
  constructor
  · have h1 : 3 / (2 * α) * (9 / 10) ≤ 3 / (2 * α) * exp α * s * c := by
      have : (9 / 10 : ℝ) ≤ exp α * s * c := by
        have : 9 / 10 ≤ s * 1 := by linarith
        calc (9 / 10 : ℝ) ≤ 1 * s * 1 := by linarith
          _ ≤ exp α * s * c := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right he1 (by linarith)) hc1 (by norm_num)
            positivity
      calc 3 / (2 * α) * (9 / 10) ≤ 3 / (2 * α) * (exp α * s * c) :=
            mul_le_mul_of_nonneg_left this hA.le
        _ = _ := by ring
    have h2 : 1 < 3 / (2 * α) * (9 / 10) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · have hupper : 3 / (2 * α) * exp α * s * c ≤ 3 / (2 * α) * 3 * 1 * 2 := by
      apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left he3.le hA.le) hs1 (by positivity)
        (by positivity)) hc2 (by linarith) (by positivity)
    have hlower : 8 * π / α * 1 / 2 ≤ 8 * π / α * exp (4 * α / 3) / D := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      have : 0 < 8 * π / α := by positivity
      nlinarith [mul_le_mul_of_nonneg_left he4 this.le]
    have hcmp : 3 / (2 * α) * 3 * 1 * 2 < 8 * π / α * 1 / 2 := by
      rw [show 3 / (2 * α) * 3 * 1 * 2 = 9 / α by field_simp; ring,
        show 8 * π / α * 1 / 2 = 4 * π / α by ring]
      exact div_lt_div_of_pos_right (by linarith) hα0
    linarith

end QEG.PaperIV.ChargedFamily
