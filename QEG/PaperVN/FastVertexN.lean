module

public import QEG.PaperVN.EtaRemainderN
public import QEG.UnifN.QGRemainderMass

/-!
# The vertex of the fast block at complex collective coordinate and its vacuum vector
(Paper V, Supplement, Lemma S1.44, step «Rank-one Feshbach map»)

On the fast fields `y = (y_c)` of the eight cells, the step vertex at collective coordinate `s` along `v = X/√8` is
`V(s)(y) = Σ_c (1/24) Q(T)(s v + y_c)`, which by the binomial expansion (`cell_expand`) is the polynomial
`Σ_c Σ_k s^k (binomial) T₄(v^k, y_c^{4−k})/24` in `s`; this module defines it for complex `s` by that polynomial,
coefficient by coefficient the integrand of `vacPoly`. Then:

* `vert_le`: for the chart tensor in the factor-two window (`|u_ττ| ≤ 9g`, `|u_τS| ≤ 6g`, `|u_SS| ≤ g`), `|s| ≤ 1`
  and `|v| ≤ 1/√8`, the pointwise bound `|V(s)(y)| ≤ 18 g Σ_c (|y_c|⁴ + 1/4)` (quadrilinear bound `T4_Lam_le`, then
  `(t + 1/√8)⁴ ≤ 8(t⁴ + 1/4)`); with `g = 2γ` this is the bound `36γ Σ_c(|y_c|⁴ + 1/4)` of the text;
* `vac_vector_le`: the vacuum vector `V(s)|0⟩` (the function `V(s)` in `L²` of the free vacuum) has squared norm at
  most `(18g)² · 64 · M` when every cell has `E(|y_c|⁴ + 1/4)² ≤ M`; with the chi-square moments of variance `𝔳`,
  `M = 5760𝔳⁴ + 24𝔳² + 1/16`, this is the constant `a ≤ 36γ √(64 M)` of `StepRealization` (`vac_const_eq`).
-/

@[expose] public section

namespace QEG.PaperVN.FastVertex

open MeasureTheory Matrix QEG.PaperVN.FastSector QEG.N.Gravity.QuarticBeta

/-- the norm of a fast cell field -/
noncomputable def nrm (y : Fin 6 → ℝ) : ℝ := Real.sqrt (y ⬝ᵥ y)

theorem nrm_nonneg (y : Fin 6 → ℝ) : 0 ≤ nrm y := Real.sqrt_nonneg _

/-- **The vertex at complex collective coordinate**: the binomial polynomial in `s` of the cell quartics. -/
noncomputable def vert {ι : Type*} [Fintype ι] (T : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (y : ι → Fin 6 → ℝ) (s : ℂ) : ℂ :=
  ∑ j, (((T4 T (y j) (y j) (y j) (y j) / 24 : ℝ) : ℂ) + ((4 * T4 T v (y j) (y j) (y j) / 24 : ℝ) : ℂ) * s +
    ((6 * T4 T v v (y j) (y j) / 24 : ℝ) : ℂ) * s ^ 2 + ((4 * T4 T v v v (y j) / 24 : ℝ) : ℂ) * s ^ 3 +
    ((T4 T v v v v / 24 : ℝ) : ℂ) * s ^ 4)

/-- the elementary bound `(t + 1/√8)⁴ ≤ 8(t⁴ + 1/4)` for `t ≥ 0` -/
theorem binom_shift_le {t c : ℝ} (_ht : 0 ≤ t) (hc0 : 0 ≤ c) (hc : c ≤ 1 / Real.sqrt 8) :
    (t + c) ^ 4 ≤ 8 * (t ^ 4 + 1 / 4) := by
  have hs8 : (2.8284 : ℝ) ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hc1 : c ≤ 0.3536 := hc.trans ((one_div_le_one_div_of_le (by norm_num) hs8).trans (by norm_num))
  have h4 : c ^ 4 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hc0 hc1 4; norm_num at this ⊢; linarith
  nlinarith [sq_nonneg (t - c), sq_nonneg (t + c), mul_nonneg _ht hc0, sq_nonneg (t ^ 2 - c ^ 2),
    mul_nonneg (mul_nonneg _ht hc0) (sq_nonneg (t - c))]

/-- **One cell.** The modulus of the cell polynomial at `|s| ≤ 1` is at most `(9/4) g (|y| + |v|)⁴`. -/
theorem cell_le {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g)
    (v y : Fin 6 → ℝ) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖((T4 (Lam utt uts uss) y y y y / 24 : ℝ) : ℂ) + ((4 * T4 (Lam utt uts uss) v y y y / 24 : ℝ) : ℂ) * s +
      ((6 * T4 (Lam utt uts uss) v v y y / 24 : ℝ) : ℂ) * s ^ 2 +
      ((4 * T4 (Lam utt uts uss) v v v y / 24 : ℝ) : ℂ) * s ^ 3 +
      ((T4 (Lam utt uts uss) v v v v / 24 : ℝ) : ℂ) * s ^ 4‖ ≤ 9 / 4 * g * (nrm y + nrm v) ^ 4 := by
  set T := Lam utt uts uss
  set Y := nrm y; set W := nrm v
  have hY : 0 ≤ Y := nrm_nonneg y
  have hW : 0 ≤ W := nrm_nonneg v
  have b0 : |T4 T y y y y| ≤ 54 * g * ((Y * Y) * (Y * Y)) := T4_Lam_le hg h0 h1 h2 y y y y
  have b1 : |T4 T v y y y| ≤ 54 * g * ((W * Y) * (Y * Y)) := T4_Lam_le hg h0 h1 h2 v y y y
  have b2 : |T4 T v v y y| ≤ 54 * g * ((W * W) * (Y * Y)) := T4_Lam_le hg h0 h1 h2 v v y y
  have b3 : |T4 T v v v y| ≤ 54 * g * ((W * W) * (W * Y)) := T4_Lam_le hg h0 h1 h2 v v v y
  have b4 : |T4 T v v v v| ≤ 54 * g * ((W * W) * (W * W)) := T4_Lam_le hg h0 h1 h2 v v v v
  have p : ∀ n : ℕ, ‖s ^ n‖ ≤ 1 := fun n => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hs
  have t : ∀ (c : ℝ) (n : ℕ), ‖(c : ℂ) * s ^ n‖ ≤ |c| := fun c n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (p n)
  have t0 : ‖((T4 T y y y y / 24 : ℝ) : ℂ)‖ = |T4 T y y y y / 24| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  calc _ ≤ |T4 T y y y y / 24| + |4 * T4 T v y y y / 24| + |6 * T4 T v v y y / 24| +
        |4 * T4 T v v v y / 24| + |T4 T v v v v / 24| := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t0.le (t _ 1 |>.trans_eq'
            (by rw [pow_one])))) (t _ 2))) (t _ 3))) (t _ 4))
    _ ≤ 9 / 4 * g * (Y + W) ^ 4 := by
        simp only [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24),
          abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        nlinarith [mul_nonneg hg (mul_nonneg (pow_nonneg hY 3) hW),
          mul_nonneg hg (mul_nonneg (pow_nonneg hW 3) hY), mul_nonneg hg (mul_nonneg (sq_nonneg Y) (sq_nonneg W))]

/-- **The pointwise vertex bound.** In the factor-two window, for `|s| ≤ 1` and `|v| ≤ 1/√8`,
`|V(s)(y)| ≤ 18 g Σ_c (|y_c|⁴ + 1/4)`. -/
theorem vert_le {ι : Type*} [Fintype ι] {utt uts uss g : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g)
    (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g) {v : Fin 6 → ℝ} (hv : nrm v ≤ 1 / Real.sqrt 8) (y : ι → Fin 6 → ℝ)
    {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖vert (Lam utt uts uss) v y s‖ ≤ 18 * g * ∑ j, (nrm (y j) ^ 4 + 1 / 4) := by
  unfold vert
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (cell_le hg h0 h1 h2 v (y j) hs).trans ?_
  have := binom_shift_le (nrm_nonneg (y j)) (nrm_nonneg v) hv
  nlinarith

/-- **The vacuum vector.** Let `Y` be the fast fields of the eight cells under a probability law `P` (the free
vacuum), with `E(|y_c|⁴ + 1/4)² ≤ M` in every cell. In the factor-two window, for `|s| ≤ 1` and `|v| ≤ 1/√8`, the
function `V(s)` (the vacuum vector `V(s)|0⟩`) is square integrable with
`∫ |V(s)|² ≤ (18g)² · 64 · M` (pointwise bound `vert_le` and `(Σ_c n_c)² ≤ 8 Σ_c n_c²`). -/
theorem vac_vector_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {utt uts uss g M : ℝ} (hg : 0 ≤ g) (h0 : |utt| ≤ 9 * g) (h1 : |uts| ≤ 6 * g) (h2 : |uss| ≤ g)
    {v : Fin 6 → ℝ} (hv : nrm v ≤ 1 / Real.sqrt 8) (Y : Ω → Fin 8 → Fin 6 → ℝ) {s : ℂ} (hs : ‖s‖ ≤ 1)
    (hmeas : AEStronglyMeasurable (fun ω => ‖vert (Lam utt uts uss) v (Y ω) s‖ ^ 2) P)
    (hint : ∀ j, Integrable (fun ω => (nrm (Y ω j) ^ 4 + 1 / 4) ^ 2) P)
    (hM : ∀ j, ∫ ω, (nrm (Y ω j) ^ 4 + 1 / 4) ^ 2 ∂P ≤ M) :
    Integrable (fun ω => ‖vert (Lam utt uts uss) v (Y ω) s‖ ^ 2) P ∧
      ∫ ω, ‖vert (Lam utt uts uss) v (Y ω) s‖ ^ 2 ∂P ≤ (18 * g) ^ 2 * 64 * M := by
  set F : Ω → ℝ := fun ω => (18 * g) ^ 2 * (8 * ∑ j, (nrm (Y ω j) ^ 4 + 1 / 4) ^ 2)
  have pt : ∀ ω, ‖vert (Lam utt uts uss) v (Y ω) s‖ ^ 2 ≤ F ω := by
    intro ω
    have b := vert_le hg h0 h1 h2 hv (Y ω) hs
    have hsum : 0 ≤ ∑ j, (nrm (Y ω j) ^ 4 + 1 / 4) :=
      Finset.sum_nonneg fun j _ => by positivity
    have c8 := QEG.UnifN.cells_sq_le (fun j => nrm (Y ω j) ^ 4 + 1 / 4)
    calc ‖vert (Lam utt uts uss) v (Y ω) s‖ ^ 2 ≤ (18 * g * ∑ j, (nrm (Y ω j) ^ 4 + 1 / 4)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) b 2
      _ = (18 * g) ^ 2 * (∑ j, (nrm (Y ω j) ^ 4 + 1 / 4)) ^ 2 := by ring
      _ ≤ F ω := by simp only [F]; gcongr
  have hF : Integrable F P :=
    ((integrable_finsetSum _ fun j _ => hint j).const_mul 8).const_mul _
  have hI : Integrable (fun ω => ‖vert (Lam utt uts uss) v (Y ω) s‖ ^ 2) P :=
    hF.mono' hmeas (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact pt ω)
  refine ⟨hI, (integral_mono hI hF pt).trans ?_⟩
  simp only [F]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => hint j]
  have : ∑ j : Fin 8, ∫ ω, (nrm (Y ω j) ^ 4 + 1 / 4) ^ 2 ∂P ≤ 8 * M := by
    calc _ ≤ ∑ _j : Fin 8, M := Finset.sum_le_sum fun j _ => hM j
      _ = 8 * M := by simp
  nlinarith [sq_nonneg (18 * g)]

/-- **The vacuum constant of the step**: with the chi-square cell moments of variance `w`
(`M = 5760 w⁴ + 24 w² + 1/16`) and `g = 2γ`, `√((18g)² · 64 M) = 36γ √(64 M)`, the constant `a` of
`StepRealization`. -/
theorem vac_const_eq {γ w : ℝ} (hγ : 0 ≤ γ) :
    Real.sqrt ((18 * (2 * γ)) ^ 2 * 64 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16)) =
      36 * γ * Real.sqrt (64 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16)) := by
  rw [show (18 * (2 * γ)) ^ 2 * 64 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16) =
      (36 * γ) ^ 2 * (64 * (5760 * w ^ 4 + 24 * w ^ 2 + 1 / 16)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end QEG.PaperVN.FastVertex
