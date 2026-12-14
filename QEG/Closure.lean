module

public import QEG.Dynamic
public import QEG.Tail2

@[expose] public section

/-!
# QEG, Paper I: the static current is conserved (derived)

`Tail.StaticCurrent` asks `∂_j P^j = 0`. It is derived here: a localized source
(whose conservation laws follow from relabelling invariance, `localizedSource_of_relabelling`)
that does not change in time has a conserved static current.
-/

namespace QEG.Closure

open QEG.Moments

variable {D : ℕ}

/-- **The static current of a stationary localized source is conserved.** -/
theorem staticCurrent_of_source {K : Set (Fin D → ℝ)} {ρ : ℝ → (Fin D → ℝ) → ℝ}
    {P : ℝ → (Fin D → ℝ) → Fin D → ℝ} {S : ℝ → (Fin D → ℝ) → Fin D → Fin D → ℝ}
    {f : ℝ → (Fin D → ℝ) → Fin D → ℝ}
    (src : LocalizedSource K ρ P S f) {ρ0 : (Fin D → ℝ) → ℝ} {P0 : (Fin D → ℝ) → Fin D → ℝ}
    (hρ0 : ∀ t x, ρ t x = ρ0 x) (hP0 : ∀ t x, P t x = P0 x) :
    QEG.Tail.StaticCurrent K P0 := by
  refine ⟨src.compact, fun j => ?_, fun x j hx => ?_, fun x => ?_⟩
  · have h := (src.P_smooth j).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 1
      (fun x : Fin D → ℝ => ((0 : ℝ), x)))
    simpa [Function.comp_def, hP0] using h
  · rw [← hP0 0]; exact src.P_supp 0 x j hx
  · have h := src.cons_u 0 x
    have hc : (fun s => ρ s x) = fun _ => ρ0 x := funext fun s => hρ0 s x
    have hP : ∀ j, (fun y => P 0 y j) = fun y => P0 y j := fun j => funext fun y => by rw [hP0]
    simp only [hc, deriv_const, zero_add, hP] at h
    exact h

end QEG.Closure
