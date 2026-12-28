module

public import Mathlib
public import QEG.PaperVN.RunningConvexN
public import QEG.PaperVN.FastDomination

/-!
# Paper V: normalization of the running quartic and domination of its first derivative

* `V0r_scale`, `H1r_scale`, `H2r_scale`: the factors can be divided by any `M > 0` with the scale
  multiplied by `M`; with `M = max(A, B, C) ≤ 1 + 10⁻²⁴` (fine window) the factors lie in `[0, 1]`
  and the scale `q = γ₄ M` stays below `5.228·10⁻⁹⁶`.
* `qcell_lower`: `qcell ≥ m (p + s)²` for factors `≥ m ≥ 0`.
* `H1r_dom`: `|H₁| ≤ (9q/(2√8 t)) Ysq + (2t/(√8 m)) V₀` (the running analogue of `H1_dom`).
-/

@[expose] public section

open Finset Matrix

namespace QEG.PaperVN.RunningQuartic

theorem qcell_scale (A B C κ M : ℝ) (hM : M ≠ 0) (v : Fin 6 → ℝ) :
    qcell A B C κ v = M * qcell (A / M) (B / M) (C / M) κ v := by
  unfold qcell; field_simp

theorem qcell1_scale (A B C κ M : ℝ) (hM : M ≠ 0) (v h : Fin 6 → ℝ) :
    qcell1 A B C κ v h = M * qcell1 (A / M) (B / M) (C / M) κ v h := by
  unfold qcell1; field_simp

theorem qcell2_scale (A B C κ M : ℝ) (hM : M ≠ 0) (v h : Fin 6 → ℝ) :
    qcell2 A B C κ v h = M * qcell2 (A / M) (B / M) (C / M) κ v h := by
  unfold qcell2; field_simp

/-- **Normalization**: factors divided by `M`, scale multiplied by `M`. -/
theorem V0r_scale (A B C κ q M : ℝ) (hM : M ≠ 0) (y : Fin 8 → Fin 6 → ℝ) :
    V0r A B C κ q y = V0r (A / M) (B / M) (C / M) κ (q * M) y := by
  unfold V0r; simp only [qcell_scale A B C κ M hM, ← Finset.mul_sum]; ring

theorem H1r_scale (A B C κ q M : ℝ) (hM : M ≠ 0) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H1r A B C κ q e y = H1r (A / M) (B / M) (C / M) κ (q * M) e y := by
  unfold H1r; simp only [qcell1_scale A B C κ M hM, ← Finset.mul_sum]; ring

theorem H2r_scale (A B C κ q M : ℝ) (hM : M ≠ 0) (e : Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H2r A B C κ q e y = H2r (A / M) (B / M) (C / M) κ (q * M) e y := by
  unfold H2r; simp only [qcell2_scale A B C κ M hM, ← Finset.mul_sum]; ring

/-- **Lower envelope of the running cell quartic.** -/
theorem qcell_lower {A B C κ m : ℝ} (hm : 0 ≤ m) (hA : m ≤ A) (hB : m ≤ B) (hC : m ≤ C) (hκ : 0 ≤ κ)
    (v : Fin 6 → ℝ) : m * (pp v + ss κ v) ^ 2 ≤ qcell A B C κ v := by
  have p0 := pp_nonneg v; have s0 := ss_nonneg hκ v
  have e : qcell A B C κ v = A * pp v ^ 2 + 2 * B * pp v * ss κ v + C * ss κ v ^ 2 := by
    unfold qcell pp ss; ring
  rw [e]
  have a := mul_le_mul_of_nonneg_right hA (sq_nonneg (pp v))
  have b := mul_le_mul_of_nonneg_right hB (mul_nonneg p0 s0)
  have c := mul_le_mul_of_nonneg_right hC (sq_nonneg (ss κ v))
  nlinarith

/-- **Domination of the first derivative of the running quartic** by `Ysq` and the running quartic. -/
theorem H1r_dom {A B C κ q m : ℝ} (hm : 0 < m) (hmA : m ≤ A) (hmB : m ≤ B) (hmC : m ≤ C)
    (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hC1 : C ≤ 1) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hq : 0 < q)
    (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1) {t : ℝ} (ht : 0 < t) (y : Fin 8 → Fin 6 → ℝ) :
    |H1r A B C κ q e y| ≤ 9 * q / (2 * √8 * t) * QEG.PaperV.FastRealization.Ysq y +
      2 * t / (√8 * m) * V0r A B C κ q y := by
  have hA := hm.le.trans hmA; have hB := hm.le.trans hmB; have hC := hm.le.trans hmC
  have h8 : 0 < √8 := Real.sqrt_pos.2 (by norm_num)
  set a := t / √8 with ha
  have ha0 : 0 < a := by positivity
  set Q : Fin 8 → ℝ := fun c => pp (y c) + ss κ (y c)
  set X : Fin 8 → ℝ := fun c => Xabs κ (y c) (dir8 e)
  have hQ0 : ∀ c, 0 ≤ Q c := fun c => (cell_Q_le h0 h3 (y c)).1
  have hX0 : ∀ c, 0 ≤ X c := fun c => Xabs_nonneg h0 (y c) (dir8 e)
  have hX2 : ∀ c, X c ^ 2 ≤ 9 / 8 * (y c ⬝ᵥ y c) := fun c => by
    have := Xabs_sq h0 h3 (y c) (dir8 e); rw [dir8_sq e he] at this; simp only [X]; linarith
  have hQ2 : ∀ c, Q c ^ 2 ≤ qcell A B C κ (y c) / m := fun c => by
    rw [le_div_iff₀ hm]; have := qcell_lower hm.le hmA hmB hmC h0 (y c); simp only [Q]; linarith
  have hpt : ∀ c, Q c * X c ≤ (a * Q c ^ 2 + X c ^ 2 / a) / 2 := fun c => by
    have h := sq_nonneg (a * Q c - X c)
    rw [show (a * Q c ^ 2 + X c ^ 2 / a) / 2 = (a * (a * Q c ^ 2) + X c ^ 2) / (2 * a) by field_simp,
      le_div_iff₀ (by positivity)]
    nlinarith
  have h1 : |H1r A B C κ q e y| ≤ q * ∑ c, Q c * X c := by
    unfold H1r
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q / 4)]
    have := (Finset.abs_sum_le_sum_abs (fun c => qcell1 A B C κ (y c) (dir8 e)) Finset.univ).trans
      (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => qcell1_le hA hA1 hB hB1 hC hC1 h0 (y c) (dir8 e))
    have e4 : ∑ c, 4 * (pp (y c) + ss κ (y c)) * Xabs κ (y c) (dir8 e) = 4 * ∑ c, Q c * X c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by simp only [Q, X]; ring
    rw [e4] at this
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ q / 4)
    linarith
  have hYsq : QEG.PaperV.FastRealization.Ysq y = ∑ c, y c ⬝ᵥ y c := by
    unfold QEG.PaperV.FastRealization.Ysq; exact Finset.sum_congr rfl fun c _ => by simp [dotProduct, sq]
  have hV : ∑ c, qcell A B C κ (y c) = 4 / q * V0r A B C κ q y := by
    unfold V0r; field_simp
  have hs : ∑ c, Q c * X c ≤ a / 2 * ∑ c, Q c ^ 2 + 1 / (2 * a) * ∑ c, X c ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => (hpt c).trans (le_of_eq ?_)
    field_simp
  have hQs : ∑ c, Q c ^ 2 ≤ 4 / (q * m) * V0r A B C κ q y := by
    calc ∑ c, Q c ^ 2 ≤ ∑ c, qcell A B C κ (y c) / m := Finset.sum_le_sum fun c _ => hQ2 c
      _ = (∑ c, qcell A B C κ (y c)) / m := by rw [Finset.sum_div]
      _ = 4 / (q * m) * V0r A B C κ q y := by rw [hV]; field_simp
  have hXs : ∑ c, X c ^ 2 ≤ 9 / 8 * QEG.PaperV.FastRealization.Ysq y := by
    rw [hYsq, Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hX2 c
  calc |H1r A B C κ q e y| ≤ q * ∑ c, Q c * X c := h1
    _ ≤ q * (a / 2 * (4 / (q * m) * V0r A B C κ q y) + 1 / (2 * a) * (9 / 8 * QEG.PaperV.FastRealization.Ysq y)) := by
        gcongr; exact hs.trans (by gcongr)
    _ = _ := by
        rw [ha]
        have h82 : √8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
        field_simp
        rw [h82]; ring

end QEG.PaperVN.RunningQuartic
