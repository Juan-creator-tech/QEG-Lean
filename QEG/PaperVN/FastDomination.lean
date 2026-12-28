module

public import QEG.PaperV.FastForm
public import QEG.PaperVN.HigherOrder

/-!
# Paper V: pointwise domination of the fast multiplication operators by `QEG.PaperV.FastRealization.Ysq` and the quartic

For the form bounds of `FastForm` every multiplication operator of the mass derivative must be dominated pointwise
by `α QEG.PaperV.FastRealization.Ysq + β V0`:

* the mass operators (derivatives of the fast block in the trace and shear masses, `½Σ_c τ_c²` and `½Σ_c|S_c|²`,
  the fast frequencies being `ω² = |σ| + μ`): `|·| ≤ ½ QEG.PaperV.FastRealization.Ysq` (`massT_dom`, `massS_dom`);
* the quartic: `0 ≤ V0` (`V0_nonneg`);
* the first derivative of the cell quartic: for every `t > 0`,
  `|H1| ≤ (9γ/(2√8 t)) QEG.PaperV.FastRealization.Ysq + (2t/√8) V0` (`H1_dom`), from `|Q_c x_c| ≤ (t Q_c² + x_c²/t)/2`,
  `x_c = eᵀCy_c`, `x_c² ≤ 9|y_c|²`, `Σ_c Q_c² = 4V0/γ`.
-/

@[expose] public section

namespace QEG.PaperVN.FastRealization

open QEG.PaperV.FastRealization

open Matrix QEG.PaperVN.FastSector QEG.PaperV.Partials

/-- the trace mass operator `½ Σ_c τ_c²` -/
noncomputable def massT (y : Fin 8 → Fin 6 → ℝ) : ℝ := (1 / 2) * ∑ c, y c 0 ^ 2

/-- the shear mass operator `½ Σ_c |S_c|²` -/
noncomputable def massS (y : Fin 8 → Fin 6 → ℝ) : ℝ := (1 / 2) * ∑ c, ∑ i ∈ Finset.univ.erase (0 : Fin 6), y c i ^ 2

theorem Ysq_split (y : Fin 8 → Fin 6 → ℝ) :
    QEG.PaperV.FastRealization.Ysq y = ∑ c, y c 0 ^ 2 + ∑ c, ∑ i ∈ Finset.univ.erase (0 : Fin 6), y c i ^ 2 := by
  unfold QEG.PaperV.FastRealization.Ysq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]

theorem massT_dom (y : Fin 8 → Fin 6 → ℝ) : |massT y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y + 0 * V0 1 0 y := by
  have h1 : 0 ≤ ∑ c, y c 0 ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have h2 : 0 ≤ ∑ c, ∑ i ∈ Finset.univ.erase (0 : Fin 6), y c i ^ 2 :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold massT
  rw [abs_of_nonneg (by positivity), Ysq_split]
  linarith

theorem massS_dom (y : Fin 8 → Fin 6 → ℝ) : |massS y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y + 0 * V0 1 0 y := by
  have h1 : 0 ≤ ∑ c, y c 0 ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  have h2 : 0 ≤ ∑ c, ∑ i ∈ Finset.univ.erase (0 : Fin 6), y c i ^ 2 :=
    Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold massS
  rw [abs_of_nonneg (by positivity), Ysq_split]
  linarith

theorem V0_nonneg (κ γ : ℝ) (hγ : 0 ≤ γ) (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ V0 κ γ y := by
  unfold V0
  have : 0 ≤ ∑ c, (y c ⬝ᵥ (weightC κ *ᵥ y c)) ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
  positivity

/-- **The first derivative of the cell quartic is dominated by `QEG.PaperV.FastRealization.Ysq` and the quartic.** -/
theorem H1_dom (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 < γ) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {t : ℝ} (ht : 0 < t) (y : Fin 8 → Fin 6 → ℝ) :
    |H1 κ γ e y| ≤ 9 * γ / (2 * √8 * t) * QEG.PaperV.FastRealization.Ysq y + 2 * t / √8 * V0 κ γ y := by
  have h8 : 0 < √8 := Real.sqrt_pos.2 (by norm_num)
  set Q : Fin 8 → ℝ := fun c => y c ⬝ᵥ (weightC κ *ᵥ y c)
  set x : Fin 8 → ℝ := fun c => e ⬝ᵥ (weightC κ *ᵥ y c)
  have hx : ∀ c, x c ^ 2 ≤ 9 * (y c ⬝ᵥ y c) := fun c => by
    have := weightC_cs κ h0 h3 e (y c); rw [he] at this; simpa [x] using this
  have hpt : ∀ c, |Q c * x c| ≤ (t * Q c ^ 2 + x c ^ 2 / t) / 2 := fun c => by
    rw [abs_mul]
    have h := sq_nonneg (t * |Q c| - |x c|)
    have e1 : |Q c| ^ 2 = Q c ^ 2 := sq_abs _
    have e2 : |x c| ^ 2 = x c ^ 2 := sq_abs _
    have key : 2 * t * (|Q c| * |x c|) ≤ t * (t * Q c ^ 2) + x c ^ 2 := by
      have ex : (t * |Q c| - |x c|) ^ 2 = t * (t * |Q c| ^ 2) + |x c| ^ 2 - 2 * t * (|Q c| * |x c|) := by ring
      rw [ex, e1, e2] at h; linarith
    have e3 : (t * Q c ^ 2 + x c ^ 2 / t) / 2 = (t * (t * Q c ^ 2) + x c ^ 2) / (2 * t) := by
      field_simp
    rw [e3, le_div_iff₀ (by positivity)]
    linarith
  have hYsq : QEG.PaperV.FastRealization.Ysq y = ∑ c, y c ⬝ᵥ y c := by
    unfold QEG.PaperV.FastRealization.Ysq; exact Finset.sum_congr rfl fun c _ => by simp [dotProduct, sq]
  have hV : ∑ c, Q c ^ 2 = 4 / γ * V0 κ γ y := by
    unfold V0; field_simp; rfl
  unfold H1
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ / √8)]
  have hs : |∑ c, Q c * x c| ≤ t / 2 * ∑ c, Q c ^ 2 + 1 / (2 * t) * ∑ c, x c ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => (hpt c).trans (le_of_eq ?_)
    field_simp
  have hxs : ∑ c, x c ^ 2 ≤ 9 * QEG.PaperV.FastRealization.Ysq y := by
    rw [hYsq, Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hx c
  calc γ / √8 * |∑ c, Q c * x c| ≤ γ / √8 * (t / 2 * ∑ c, Q c ^ 2 + 1 / (2 * t) * ∑ c, x c ^ 2) := by gcongr
    _ ≤ γ / √8 * (t / 2 * (4 / γ * V0 κ γ y) + 1 / (2 * t) * (9 * QEG.PaperV.FastRealization.Ysq y)) := by
        rw [hV]; gcongr
    _ = 9 * γ / (2 * √8 * t) * QEG.PaperV.FastRealization.Ysq y + 2 * t / √8 * V0 κ γ y := by field_simp; ring

end QEG.PaperVN.FastRealization
