module

public import QEG.PaperVN.FastStdN

/-!
# The vertex at complex mode amplitudes (Paper V, Supplement, Lemma S1.44, step «Dependence on the block
parameters», third part)

In the fixed representation (`FastStdN`) the cell fields are `y_c = fastEmb(σ ⊙ g)_c` with the amplitudes
`σ_j = α_j + iβ_j`; at complex masses the amplitudes are complex, `|β_j| ≤ δα_j`. The imaginary part of a cell field is
then not bounded cell by cell, but it is controlled globally: the Walsh transform is an isometry from the modes to the
cells (`cells_parseval`), so `Σ_c |Im y_c|⁴ ≤ 8δ⁴ Σ_c |Re y_c|⁴`. Absorbing it in the positive quartic gives:

* `vertS`: the vertex at complex chart coordinates `u` and complex amplitudes `α + iβ`;
* `young_shift`: `(81/16)[(A+V)⁴ − A⁴] ≤ A⁴/256 + 7·10¹⁵ V⁴`;
* `cell_lower3`: the cell bound `≥ γ|X|⁴/32 − 1.17·10⁶γ − 7·10¹⁵γ V⁴` with an unbounded imaginary part `V`;
* `re_vertS_lower`: `Re V ≥ −10⁷γ` for `δ ≤ 10⁻⁵`.
-/

@[expose] public section

namespace QEG.PaperVN.FastComplexS

open Matrix QEG.PaperVN.FastComplex QEG.PaperVN.FastComplexBound QEG.N.Gravity.QuarticBeta
  QEG.PaperVN.EtaRemainder QEG.PaperVN.FastCell QEG.PaperVN.FastSector QEG.PaperVN.FastVertex
  QEG.PaperVN.QuarticStep QEG.PaperVN.FastComplexU QEG.PaperVN.FastSecond

/-- the entrywise product of amplitudes and standard coordinates -/
def amp (α g : Fin 42 → ℝ) : Fin 42 → ℝ := fun j => α j * g j

/-- the complex cell field `w + Re y_c + i Im y_c` -/
noncomputable def xiS (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) (g : Fin 42 → ℝ) (c : Fin 8) : Fin 6 → ℂ :=
  w + cpx (fastEmb (amp α g) c) + Complex.I • cpx (fastEmb (amp β g) c)

/-- **The vertex at complex chart coordinates `u` and complex amplitudes `α + iβ`.** -/
noncomputable def vertS (u : Fin 3 → ℂ) (α β : Fin 42 → ℝ) (w : Fin 6 → ℂ) (g : Fin 42 → ℝ) : ℂ :=
  ∑ c, ((1 / 24 : ℂ) * T4c (Lam (u 0).re (u 1).re (u 2).re) (xiS α β w g c) (xiS α β w g c) (xiS α β w g c)
      (xiS α β w g c) +
    Complex.I * ((1 / 24 : ℂ) * T4c (Lam (u 0).im (u 1).im (u 2).im) (xiS α β w g c) (xiS α β w g c)
      (xiS α β w g c) (xiS α β w g c)))

/-! ## Euclidean norms -/

theorem nrm_eq (a : Fin 6 → ℝ) : nrm a = ‖(WithLp.toLp 2 a : EuclideanSpace ℝ (Fin 6))‖ := by
  rw [EuclideanSpace.norm_eq]; unfold nrm
  congr 1; simp [dotProduct, sq]

theorem nrm_add_le (a b : Fin 6 → ℝ) : nrm (a + b) ≤ nrm a + nrm b := by
  rw [nrm_eq, nrm_eq, nrm_eq]
  exact norm_add_le _ _

theorem nrm_nonneg (a : Fin 6 → ℝ) : 0 ≤ nrm a := Real.sqrt_nonneg _

theorem nrm_sq (a : Fin 6 → ℝ) : nrm a ^ 2 = a ⬝ᵥ a := by
  unfold nrm; rw [Real.sq_sqrt]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem nrm_rev_le (w : Fin 6 → ℂ) : nrm (rev w) ≤ nc w := by
  unfold nrm nc absv
  refine Real.sqrt_le_sqrt ?_
  simp only [dotProduct, rev]
  refine Finset.sum_le_sum fun i _ => ?_
  have := Complex.abs_re_le_norm (w i)
  nlinarith [abs_nonneg (w i).re, sq_abs (w i).re]

/-- **The Walsh transform is an isometry from the modes to the cells.** -/
theorem cells_parseval (z : Fin 42 → ℝ) : ∑ c, nrm (fastEmb z c) ^ 2 = ∑ j, z j ^ 2 := by
  simp_rw [nrm_sq, dotProduct]
  rw [Finset.sum_comm]
  simp_rw [cell_cross z]
  rw [← Equiv.sum_comp QEG.Unification.Chain.fastIndex.symm (fun j => z j ^ 2), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-! ## Scalar inequalities -/

theorem poly16 (t : ℝ) (ht : 0 ≤ t) : -1.17e6 ≤ t ^ 4 / 16 - 81 / 16 * ((t + 0.3536) ^ 4 - t ^ 4) := by
  nlinarith [sq_nonneg (t - 86.28), sq_nonneg (t ^ 2 - 7444), mul_nonneg ht (sq_nonneg (t - 86.28)),
    sq_nonneg (t + 0.3536)]

/-- **Young's bound for the shift by an unbounded part.** -/
theorem young_shift (A V : ℝ) (hA : 0 ≤ A) (hV : 0 ≤ V) :
    81 / 16 * ((A + V) ^ 4 - A ^ 4) ≤ A ^ 4 / 256 + 7e15 * V ^ 4 := by
  have e : (A + V) ^ 4 - A ^ 4 = V * (4 * A ^ 3 + 6 * A ^ 2 * V + 4 * A * V ^ 2 + V ^ 3) := by ring
  rcases le_or_gt V (A / 6000) with h | h
  · have hV' : V * 6000 ≤ A := by linarith
    have h1 : 6 * A ^ 2 * V ≤ A ^ 3 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left hV' (sq_nonneg A)]
    have hV2 : (V * 6000) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) hV' 2
    have h2 : 4 * A * V ^ 2 ≤ A ^ 3 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left hV2 hA]
    have h3 : V ^ 3 ≤ A ^ 3 / 1000 := by
      have : V ^ 3 ≤ (A / 6000) ^ 3 := pow_le_pow_left₀ hV h 3
      nlinarith [pow_nonneg hA 3]
    have h4 : 4 * A ^ 3 + 6 * A ^ 2 * V + 4 * A * V ^ 2 + V ^ 3 ≤ 4.003 * A ^ 3 := by linarith
    rw [e]
    calc 81 / 16 * (V * (4 * A ^ 3 + 6 * A ^ 2 * V + 4 * A * V ^ 2 + V ^ 3))
        ≤ 81 / 16 * (A / 6000 * (4.003 * A ^ 3)) := by
          gcongr
      _ ≤ A ^ 4 / 256 + 7e15 * V ^ 4 := by nlinarith [pow_nonneg hA 4, pow_nonneg hV 4]
  · have hA' : A ≤ 6000 * V := by linarith
    have : (A + V) ^ 4 ≤ (6001 * V) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    nlinarith [pow_nonneg hA 4, pow_nonneg hV 4]

/-- **The cell bound with an unbounded imaginary part.** -/
theorem cell_lower3 (γ X W w1 V q qs : ℝ) (hγ : 0 ≤ γ) (hX : 0 ≤ X) (hW : 0 ≤ W) (hw1 : 0 ≤ w1)
    (hw1' : w1 ≤ 0.3536) (hV : 0 ≤ V) (hWle : W ≤ w1 + V) (hlow : γ / 8 * X ^ 4 ≤ q)
    (hshift : |qs - q| ≤ 81 / 16 * γ * ((X + W) ^ 4 - X ^ 4)) :
    γ * X ^ 4 / 32 - 1.2e6 * γ - 7e15 * γ * V ^ 4 ≤ qs := by
  set A := X + w1
  have hA : 0 ≤ A := by positivity
  have m1 : (X + W) ^ 4 ≤ (A + V) ^ 4 := pow_le_pow_left₀ (by linarith) (by simp only [A]; linarith) 4
  have Y := young_shift A V hA hV
  have hA4 : A ^ 4 ≤ 8 * X ^ 4 + 8 * w1 ^ 4 := by
    simp only [A]; nlinarith [sq_nonneg (X - w1), sq_nonneg (X + w1), mul_nonneg hX hw1, sq_nonneg (X ^ 2 - w1 ^ 2)]
  have hw4 : w1 ^ 4 ≤ 0.016 := by
    have : w1 ^ 4 ≤ 0.3536 ^ 4 := pow_le_pow_left₀ hw1 hw1' 4
    linarith [show (0.3536 : ℝ) ^ 4 ≤ 0.016 by norm_num]
  have mono : (X + w1) ^ 4 - X ^ 4 ≤ (X + 0.3536) ^ 4 - X ^ 4 := by
    have : (X + w1) ^ 4 ≤ (X + 0.3536) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
    linarith
  have P := poly16 X hX
  have hab := (abs_le.mp hshift).1
  -- the shift splits into the bounded and the unbounded part
  have S : 81 / 16 * ((X + W) ^ 4 - X ^ 4) ≤
      X ^ 4 / 32 + 0.001 + 7e15 * V ^ 4 + 81 / 16 * ((X + 0.3536) ^ 4 - X ^ 4) := by
    have : 81 / 16 * ((X + W) ^ 4 - X ^ 4) ≤
        81 / 16 * ((A + V) ^ 4 - A ^ 4) + 81 / 16 * ((X + w1) ^ 4 - X ^ 4) := by
      simp only [A]; nlinarith
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left S hγ, mul_le_mul_of_nonneg_left P hγ]

/-! ## Sums over the cells -/

theorem sq_sum_le_eight (a : Fin 8 → ℝ) : (∑ c, a c) ^ 2 ≤ 8 * ∑ c, a c ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_one] at this
  linarith

theorem sum_sq_le_sq_sum (a : Fin 8 → ℝ) (ha : ∀ c, 0 ≤ a c) : ∑ c, a c ^ 2 ≤ (∑ c, a c) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => a i * a j) (fun j _ => mul_nonneg (ha i) (ha j)) (Finset.mem_univ i)

theorem nrm_neg (a : Fin 6 → ℝ) : nrm (-a) = nrm a := by unfold nrm; simp [dotProduct]

/-- **The imaginary parts of the cell fields are controlled by their real parts**: with `|β_j| ≤ δα_j`,
`Σ_c |Im y_c|⁴ ≤ 8δ⁴ Σ_c |Re y_c|⁴`. -/
theorem im_cells_le {δ : ℝ} (hδ : 0 ≤ δ) (α β g : Fin 42 → ℝ) (hβ : ∀ j, |β j| ≤ δ * α j) :
    ∑ c, nrm (fastEmb (amp β g) c) ^ 4 ≤ 8 * δ ^ 4 * ∑ c, nrm (fastEmb (amp α g) c) ^ 4 := by
  have h2 : ∑ c, nrm (fastEmb (amp β g) c) ^ 2 ≤ δ ^ 2 * ∑ c, nrm (fastEmb (amp α g) c) ^ 2 := by
    rw [cells_parseval, cells_parseval, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [amp]
    have hb := hβ j
    have : β j ^ 2 ≤ (δ * α j) ^ 2 := by
      rw [← sq_abs (β j)]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (g j)]
  calc ∑ c, nrm (fastEmb (amp β g) c) ^ 4 = ∑ c, (nrm (fastEmb (amp β g) c) ^ 2) ^ 2 := by
        simp_rw [← pow_mul]
    _ ≤ (∑ c, nrm (fastEmb (amp β g) c) ^ 2) ^ 2 := sum_sq_le_sq_sum _ fun c => by positivity
    _ ≤ (δ ^ 2 * ∑ c, nrm (fastEmb (amp α g) c) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun c _ => by positivity) h2 2
    _ = δ ^ 4 * (∑ c, nrm (fastEmb (amp α g) c) ^ 2) ^ 2 := by ring
    _ ≤ δ ^ 4 * (8 * ∑ c, (nrm (fastEmb (amp α g) c) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (sq_sum_le_eight _) (by positivity)
    _ = 8 * δ ^ 4 * ∑ c, nrm (fastEmb (amp α g) c) ^ 4 := by
        simp_rw [← pow_mul]; ring

/-- **The real part of the vertex at complex amplitudes is bounded below.** For chart coordinates `u = a + ib` with
`a` in the factor-two window and `|b_k| ≤ γ/4`, amplitudes with `|β_j| ≤ δα_j`, `δ ≤ 10⁻⁵`, and retained fields
`|w| ≤ 1/√8`: `Re V ≥ −10⁷γ` at every point of the standard space. -/
theorem re_vertS_lower {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1e-5) (u : Fin 3 → ℂ)
    (l0 : 9 * γ / 2 ≤ (u 0).re) (l1 : 6 * γ / 2 ≤ (u 1).re) (l2 : γ / 2 ≤ (u 2).re)
    (h0 : |(u 0).re| ≤ 9 * (2 * γ)) (h1 : |(u 1).re| ≤ 6 * (2 * γ)) (h2 : |(u 2).re| ≤ 2 * γ)
    (i0 : |(u 0).im| ≤ γ / 4) (i1 : |(u 1).im| ≤ γ / 4) (i2 : |(u 2).im| ≤ γ / 4)
    (α β : Fin 42 → ℝ) (hβ : ∀ j, |β j| ≤ δ * α j) {w : Fin 6 → ℂ} (hw : nc w ≤ 1 / Real.sqrt 8)
    (g : Fin 42 → ℝ) : -(1e7 * γ) ≤ (vertS u α β w g).re := by
  have hs8 : (2.8284 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw3 : nc w ≤ 0.3536 := hw.trans ((one_div_le_one_div_of_le (by norm_num) hs8).trans (by norm_num))
  set Xc : Fin 8 → Fin 6 → ℝ := fun c => rev w + fastEmb (amp α g) c
  set Wc : Fin 8 → Fin 6 → ℝ := fun c => imv w + fastEmb (amp β g) c
  have hxi : ∀ c, xiS α β w g c = cpx (Xc c) + Complex.I • cpx (Wc c) := fun c => by
    unfold xiS
    conv_lhs => rw [split_w w]
    funext i; simp [Xc, Wc, cpx]; ring
  have hre : (vertS u α β w g).re = ∑ c, ((T4c (Lam (u 0).re (u 1).re (u 2).re) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c)) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c))).re / 24 -
      (T4c (Lam (u 0).im (u 1).im (u 2).im) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c)) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c))).im / 24) := by
    unfold vertS
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hxi c]
    simp [Complex.mul_re, Complex.mul_im]; ring
  rw [hre]
  set X : Fin 8 → ℝ := fun c => Real.sqrt (Xc c ⬝ᵥ Xc c)
  set V : Fin 8 → ℝ := fun c => nrm (fastEmb (amp β g) c)
  have hcell : ∀ c, γ * X c ^ 4 / 32 - 1.2e6 * γ - 7e15 * γ * V c ^ 4 ≤
      (T4c (Lam (u 0).re (u 1).re (u 2).re) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c)) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c))).re / 24 -
      (T4c (Lam (u 0).im (u 1).im (u 2).im) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c)) (cpx (Xc c) + Complex.I • cpx (Wc c))
      (cpx (Xc c) + Complex.I • cpx (Wc c))).im / 24 := by
    intro c
    rw [re_T4c (Lam_sym4 _ _ _), re_T4c_im (Lam_sym4 _ _ _)]
    have hWle : Real.sqrt (Wc c ⬝ᵥ Wc c) ≤ nrm (imv w) + V c := nrm_add_le _ _
    refine cell_lower3 γ (X c) (Real.sqrt (Wc c ⬝ᵥ Wc c)) (nrm (imv w)) (V c)
      (T4 (Lam (u 0).re (u 1).re (u 2).re) (Xc c) (Xc c) (Xc c) (Xc c) / 24) _ hγ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (nrm_nonneg _) ((nrm_imv_le w).trans hw3) (nrm_nonneg _) hWle ?_ ?_
    · have := chart_lower hγ l0 l1 l2 (Xc c)
      rw [QEG.PaperVN.FastSector.Qf_T4] at this; linarith
    · have A := re_shift_bound (by linarith : (0 : ℝ) ≤ 2 * γ) h0 h1 h2 (Xc c) (Wc c)
      have B := im_shift_bound hγ i0 i1 i2 (Xc c) (Wc c)
      set a := Lam (u 0).re (u 1).re (u 2).re
      set bb := Lam (u 0).im (u 1).im (u 2).im
      have e : (T4 a (Xc c) (Xc c) (Xc c) (Xc c) - 6 * T4 a (Xc c) (Xc c) (Wc c) (Wc c) +
          T4 a (Wc c) (Wc c) (Wc c) (Wc c)) / 24 -
          (4 * T4 bb (Xc c) (Xc c) (Xc c) (Wc c) - 4 * T4 bb (Xc c) (Wc c) (Wc c) (Wc c)) / 24 -
          T4 a (Xc c) (Xc c) (Xc c) (Xc c) / 24 =
          (-6 * T4 a (Xc c) (Xc c) (Wc c) (Wc c) + T4 a (Wc c) (Wc c) (Wc c) (Wc c)) / 24 -
          (4 * T4 bb (Xc c) (Xc c) (Xc c) (Wc c) - 4 * T4 bb (Xc c) (Wc c) (Wc c) (Wc c)) / 24 := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have : 9 / 4 * (2 * γ) + 9 / 16 * γ = 81 / 16 * γ := by ring
      nlinarith
  have hsum := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hcell c)
  -- the imaginary parts are absorbed
  have hx : ∀ c, nrm (fastEmb (amp α g) c) ^ 4 ≤ 8 * X c ^ 4 + 0.128 := by
    intro c
    have e : fastEmb (amp α g) c = Xc c + -rev w := by simp [Xc]
    have h1 : nrm (fastEmb (amp α g) c) ≤ X c + 0.3536 := by
      rw [e]; refine (nrm_add_le _ _).trans ?_; rw [nrm_neg]
      exact add_le_add le_rfl ((nrm_rev_le w).trans hw3)
    have hX0 : 0 ≤ X c := Real.sqrt_nonneg _
    have h2 : nrm (fastEmb (amp α g) c) ^ 4 ≤ (X c + 0.3536) ^ 4 := pow_le_pow_left₀ (nrm_nonneg _) h1 4
    nlinarith [sq_nonneg (X c - 0.3536), sq_nonneg (X c + 0.3536), sq_nonneg (X c ^ 2 - 0.125),
      mul_nonneg hX0 (sq_nonneg (X c))]
  have hV := im_cells_le hδ0 α β g hβ
  have hxs : ∑ c, nrm (fastEmb (amp α g) c) ^ 4 ≤ 8 * ∑ c, X c ^ 4 + 1.03 := by
    have := Finset.sum_le_sum (fun c (_ : c ∈ Finset.univ) => hx c)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    norm_num at this; linarith
  have hδ4 : δ ^ 4 ≤ 1e-20 := by
    have := pow_le_pow_left₀ hδ0 hδ 4; norm_num at this; linarith
  have hX4 : 0 ≤ ∑ c, X c ^ 4 := Finset.sum_nonneg fun c _ => by positivity
  have hV4 : ∑ c, V c ^ 4 ≤ 8 * 1e-20 * (8 * ∑ c, X c ^ 4 + 1.03) := by
    calc ∑ c, V c ^ 4 ≤ 8 * δ ^ 4 * ∑ c, nrm (fastEmb (amp α g) c) ^ 4 := hV
      _ ≤ 8 * 1e-20 * (8 * ∑ c, X c ^ 4 + 1.03) := by
        have h0' : 0 ≤ ∑ c, nrm (fastEmb (amp α g) c) ^ 4 := Finset.sum_nonneg fun c _ => by positivity
        nlinarith
  have hL : ∑ c, (γ * X c ^ 4 / 32 - 1.2e6 * γ - 7e15 * γ * V c ^ 4) =
      γ / 32 * ∑ c, X c ^ 4 - 9.6e6 * γ - 7e15 * γ * ∑ c, V c ^ 4 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
    push_cast; ring
  rw [hL] at hsum
  nlinarith [mul_le_mul_of_nonneg_left hV4 (by positivity : (0 : ℝ) ≤ 7e15 * γ), mul_nonneg hγ hX4]

end QEG.PaperVN.FastComplexS
