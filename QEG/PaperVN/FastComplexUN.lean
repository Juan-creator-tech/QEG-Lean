module

public import QEG.PaperVN.FastStepN

/-!
# The vertex at complex chart coordinates (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», first part)

At complex chart coordinates `u = a + i b`, with `a` in the factor-two window and `|b_k| ≤ γ/4`, the vertex is
`V(u) = V(a) + i V(b)` (`vertZ`). Its real part at complex retained fields `|w| ≤ 1/√8` stays bounded below:

* `re_T4c_im`: `Im Q(x + i w) = 4T₄(x,x,x,w) − 4T₄(x,w,w,w)`;
* `im_shift_bound`: `|Im Q_b(x + iw)|/24 ≤ (9/16)γ[(|x|+|w|)⁴ − |x|⁴]` for `|b_k| ≤ γ/4`;
* `cell_re_lower2`: the cell bound with shift coefficient `81/16 γ`, `≥ −1.5·10⁵γ`;
* `re_vertZ_lower`: `Re V(u)(w) ≥ −1.2·10⁶γ`, the input of the interacting resolvent at complex `u`.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexU

open Matrix QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound QEG.N.Gravity.QuarticBeta
  QEG.PaperVN.EtaRemainder QEG.PaperVN.FastCell QEG.PaperVN.FastSector QEG.PaperVN.FastVertex QEG.PaperVN.QuarticStep

/-- **The vertex at complex chart coordinates** `u = a + i b`: `V(u) = V(a) + i V(b)`. -/
noncomputable def vertZ (u : Fin 3 → ℂ) (w : Fin 6 → ℂ) (z : Fin 42 → ℝ) : ℂ :=
  vertC (Lam (u 0).re (u 1).re (u 2).re) w z + Complex.I * vertC (Lam (u 0).im (u 1).im (u 2).im) w z

theorem vertZ_ofReal (a : Fin 3 → ℝ) (w : Fin 6 → ℂ) (z : Fin 42 → ℝ) :
    vertZ (fun k => (a k : ℂ)) w z = vertC (Lam (a 0) (a 1) (a 2)) w z := by
  unfold vertZ
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  have h0 : vertC (Lam 0 0 0) w z = 0 := by
    unfold vertC
    refine Finset.sum_eq_zero fun c _ => ?_
    have : T4c (Lam 0 0 0) = fun _ _ _ _ => 0 := by
      funext a b c d; unfold T4c; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      simp [Lam]
    rw [this]; simp
  rw [h0, mul_zero, add_zero]

/-- the polynomial minimum of the cell bound with shift coefficient `81/16` -/
theorem cell_poly_lower2 (t : ℝ) (ht : 0 ≤ t) :
    -150000 ≤ t ^ 4 / 8 - 81 / 16 * ((t + 0.3536) ^ 4 - t ^ 4) := by
  nlinarith [sq_nonneg (t - 43.3), sq_nonneg (t ^ 2 - 1876), mul_nonneg ht (sq_nonneg (t - 43.3)),
    sq_nonneg (t + 0.3536)]

/-- **Cell-by-cell bound with shift coefficient `81/16 γ`.** -/
theorem cell_re_lower2 (γ x w qx qxw : ℝ) (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hw1 : w ≤ 1 / Real.sqrt 8) (hlow : γ / 8 * x ^ 4 ≤ qx)
    (hshift : |qxw - qx| ≤ 81 / 16 * γ * ((x + w) ^ 4 - x ^ 4)) :
    -(150000 * γ) ≤ qxw := by
  have hs8 : (2.8284 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw2 : w ≤ 0.3536 := by
    calc w ≤ 1 / Real.sqrt 8 := hw1
      _ ≤ 1 / 2.8284 := one_div_le_one_div_of_le (by norm_num) hs8
      _ ≤ 0.3536 := by norm_num
  have mono : (x + w) ^ 4 - x ^ 4 ≤ (x + 0.3536) ^ 4 - x ^ 4 := by
    have : (x + w) ^ 4 ≤ (x + 0.3536) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  have P := cell_poly_lower2 x hx
  have hab := (abs_le.mp hshift).1
  nlinarith [mul_le_mul_of_nonneg_left mono (show 0 ≤ 81 / 16 * γ by positivity),
    mul_le_mul_of_nonneg_left P hγ]

/-- the imaginary part of the cell quartic at `x + i w` -/
theorem re_T4c_im {T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ} (hT : Sym4 T) (x w : Fin 6 → ℝ) :
    (T4c T (cpx x + Complex.I • cpx w) (cpx x + Complex.I • cpx w) (cpx x + Complex.I • cpx w)
      (cpx x + Complex.I • cpx w)).im = 4 * T4 T x x x w - 4 * T4 T x w w w := by
  rw [Qfc_add hT]
  simp only [T4c_smul1, T4c_smul2, T4c_smul3, T4c_smul4, T4c_cpx]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im, Complex.add_im]
  norm_num
  ring

/-- **The imaginary shift.** For `|b_k| ≤ γ/4`, `|Im Q_b(x + iw)|/24 ≤ (9/16)γ[(|x|+|w|)⁴ − |x|⁴]`. -/
theorem im_shift_bound {γ b0 b1 b2 : ℝ} (hγ : 0 ≤ γ) (h0 : |b0| ≤ γ / 4) (h1 : |b1| ≤ γ / 4)
    (h2 : |b2| ≤ γ / 4) (x w : Fin 6 → ℝ) :
    |(4 * T4 (Lam b0 b1 b2) x x x w - 4 * T4 (Lam b0 b1 b2) x w w w) / 24| ≤
      9 / 16 * γ * ((Real.sqrt (x ⬝ᵥ x) + Real.sqrt (w ⬝ᵥ w)) ^ 4 - Real.sqrt (x ⬝ᵥ x) ^ 4) := by
  set g := γ / 4
  have hg : 0 ≤ g := by positivity
  have g0 : |b0| ≤ 9 * g := by linarith
  have g1 : |b1| ≤ 6 * g := by linarith
  have g2 : |b2| ≤ g := h2
  set X := Real.sqrt (x ⬝ᵥ x); set W := Real.sqrt (w ⬝ᵥ w)
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have c1 := T4_Lam_le hg g0 g1 g2 x x x w
  have c2 := T4_Lam_le hg g0 g1 g2 x w w w
  have e : (X + W) ^ 4 - X ^ 4 = 4 * X ^ 3 * W + 6 * X ^ 2 * W ^ 2 + 4 * X * W ^ 3 + W ^ 4 := by ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24), div_le_iff₀ (by norm_num)]
  calc |4 * T4 (Lam b0 b1 b2) x x x w - 4 * T4 (Lam b0 b1 b2) x w w w|
      ≤ 4 * |T4 (Lam b0 b1 b2) x x x w| + 4 * |T4 (Lam b0 b1 b2) x w w w| := by
        refine le_trans (abs_sub _ _) ?_; rw [abs_mul, abs_mul]; norm_num
    _ ≤ 4 * (54 * g * ((X * X) * (X * W))) + 4 * (54 * g * ((X * W) * (W * W))) := by gcongr
    _ ≤ 9 / 16 * γ * (4 * X ^ 3 * W + 6 * X ^ 2 * W ^ 2 + 4 * X * W ^ 3 + W ^ 4) * 24 := by
        simp only [g]
        nlinarith [mul_nonneg hγ (mul_nonneg (pow_nonneg hX 2) (pow_nonneg hW 2)),
          mul_nonneg hγ (pow_nonneg hW 4)]

/-- **The real part of the vertex at complex chart coordinates is bounded below**: for `a` in the factor-two window
and `|b_k| ≤ γ/4`, `Re V(a + ib)(w) ≥ −1.2·10⁶γ` at every complex retained field `|w| ≤ 1/√8`. -/
theorem re_vertZ_lower {γ : ℝ} (hγ : 0 ≤ γ) (u : Fin 3 → ℂ) (l0 : 9 * γ / 2 ≤ (u 0).re)
    (l1 : 6 * γ / 2 ≤ (u 1).re) (l2 : γ / 2 ≤ (u 2).re) (h0 : |(u 0).re| ≤ 9 * (2 * γ))
    (h1 : |(u 1).re| ≤ 6 * (2 * γ)) (h2 : |(u 2).re| ≤ 2 * γ) (i0 : |(u 0).im| ≤ γ / 4)
    (i1 : |(u 1).im| ≤ γ / 4) (i2 : |(u 2).im| ≤ γ / 4)
    {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8) (z : Fin 42 → ℝ) :
    -(1.2e6 * γ) ≤ (vertZ u w z).re := by
  have hsum : (vertZ u w z).re = ∑ c, (((1 / 24 : ℂ) * T4c (Lam (u 0).re (u 1).re (u 2).re)
      (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c))).re -
      ((1 / 24 : ℂ) * T4c (Lam (u 0).im (u 1).im (u 2).im)
      (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c))).im) := by
    unfold vertZ vertC
    rw [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.im_sum,
      zero_mul, one_mul, zero_sub, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rw [hsum]
  have hq : ∀ c, -(150000 * γ) ≤ ((1 / 24 : ℂ) * T4c (Lam (u 0).re (u 1).re (u 2).re)
      (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c))).re -
      ((1 / 24 : ℂ) * T4c (Lam (u 0).im (u 1).im (u 2).im)
      (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c)) (w + cpx (fastEmb z c))).im :=
    fun c => by
    set y := fastEmb z c
    set xv := rev w + y
    set wv := imv w
    have hsplit : w + cpx y = cpx xv + Complex.I • cpx wv := by
      conv_lhs => rw [split_w w]
      funext i; simp [xv, wv, cpx]; ring
    rw [hsplit]
    have hre : ∀ (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ),
        ((1 / 24 : ℂ) * T4c T (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)
          (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)).re =
        (T4c T (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)
          (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)).re / 24 := fun T => by
      simp [Complex.mul_re]; ring
    have him : ∀ (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ),
        ((1 / 24 : ℂ) * T4c T (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)
          (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)).im =
        (T4c T (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)
          (cpx xv + Complex.I • cpx wv) (cpx xv + Complex.I • cpx wv)).im / 24 := fun T => by
      simp [Complex.mul_im]; ring
    rw [hre, him, re_T4c (Lam_sym4 _ _ _), re_T4c_im (Lam_sym4 _ _ _)]
    have hW : Real.sqrt (wv ⬝ᵥ wv) ≤ 1 / Real.sqrt 8 := (nrm_imv_le w).trans hw
    refine cell_re_lower2 γ (Real.sqrt (xv ⬝ᵥ xv)) (Real.sqrt (wv ⬝ᵥ wv))
      (T4 (Lam (u 0).re (u 1).re (u 2).re) xv xv xv xv / 24) _ hγ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      hW ?_ ?_
    · have := chart_lower hγ l0 l1 l2 xv
      rw [QEG.PaperVN.FastSector.Qf_T4] at this; linarith
    · have A := re_shift_bound (by linarith : (0 : ℝ) ≤ 2 * γ) h0 h1 h2 xv wv
      have B := im_shift_bound hγ i0 i1 i2 xv wv
      have e : (T4 (Lam (u 0).re (u 1).re (u 2).re) xv xv xv xv - 6 * T4 (Lam (u 0).re (u 1).re (u 2).re) xv xv wv wv +
          T4 (Lam (u 0).re (u 1).re (u 2).re) wv wv wv wv) / 24 -
          (4 * T4 (Lam (u 0).im (u 1).im (u 2).im) xv xv xv wv - 4 * T4 (Lam (u 0).im (u 1).im (u 2).im) xv wv wv wv) / 24 -
          T4 (Lam (u 0).re (u 1).re (u 2).re) xv xv xv xv / 24 =
          (-6 * T4 (Lam (u 0).re (u 1).re (u 2).re) xv xv wv wv + T4 (Lam (u 0).re (u 1).re (u 2).re) wv wv wv wv) / 24 -
          (4 * T4 (Lam (u 0).im (u 1).im (u 2).im) xv xv xv wv - 4 * T4 (Lam (u 0).im (u 1).im (u 2).im) xv wv wv wv) / 24 := by
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have : 9 / 4 * (2 * γ) + 9 / 16 * γ = 81 / 16 * γ := by ring
      nlinarith
  have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hq c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this
  linarith

end QEG.PaperVN.FastComplexU
