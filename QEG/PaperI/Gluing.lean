module

public import Mathlib

/-!
# Paper I, Appendix: one central action character and one history orientation across a connected
carrier

If the regional central characters `exp(i ε_A S/ħ_A)` and `exp(i ε_B S/ħ_B)` (`ε = ±1`, `ħ > 0`)
agree for every small common action increment, then `ε_A = ε_B` and `ħ_A = ħ_B`
(`orientation_and_unit_glue`); along a chain of overlapping regions the equality propagates
(`chain_glue`).
-/

@[expose] public section

namespace QEG.PaperI.Gluing

open Complex Filter Topology

theorem phase_deriv (c : ℝ) :
    HasDerivAt (fun s : ℝ => exp (I * ((c * s : ℝ) : ℂ))) (I * (c : ℂ)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => I * ((c * s : ℝ) : ℂ)) (I * (c : ℂ)) 0 := by
    have : HasDerivAt (fun s : ℝ => ((c * s : ℝ) : ℂ)) (c : ℂ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).ofReal_comp
    simpa using this.const_mul I
  simpa using h1.cexp

/-- **Propositions «One central action character» and «One history orientation across a connected
carrier».** -/
theorem orientation_and_unit_glue (εA εB ħA ħB : ℝ) (hεA : εA = 1 ∨ εA = -1)
    (hεB : εB = 1 ∨ εB = -1) (hA : 0 < ħA) (hB : 0 < ħB)
    (hglue : ∀ᶠ s in 𝓝 (0 : ℝ),
      exp (I * ((εA / ħA * s : ℝ) : ℂ)) = exp (I * ((εB / ħB * s : ℝ) : ℂ))) :
    εA = εB ∧ ħA = ħB := by
  have h1 := phase_deriv (εA / ħA)
  have h2 := phase_deriv (εB / ħB)
  have heq := h1.unique (h2.congr_of_eventuallyEq (hglue.mono fun s hs => hs))
  have hc : εA / ħA = εB / ħB := by
    have := mul_left_cancel₀ I_ne_zero heq
    exact_mod_cast this
  have hs : εA = εB := by
    rcases hεA with rfl | rfl <;> rcases hεB with rfl | rfl
    · rfl
    · have : (0 : ℝ) < 1 / ħA := by positivity
      have : -1 / ħB < 0 := by apply div_neg_of_neg_of_pos <;> linarith
      linarith
    · have : -1 / ħA < 0 := by apply div_neg_of_neg_of_pos <;> linarith
      have : (0 : ℝ) < 1 / ħB := by positivity
      linarith
    · rfl
  refine ⟨hs, ?_⟩
  rw [hs] at hc
  have hε : εB ≠ 0 := by rcases hεB with h | h <;> rw [h] <;> norm_num
  field_simp at hc
  linarith

/-- **Propagation along a chain of overlapping regions.** -/
theorem chain_glue {n : ℕ} (ε ħ : Fin (n + 1) → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hħ : ∀ i, 0 < ħ i)
    (hglue : ∀ i : Fin n, ∀ᶠ s in 𝓝 (0 : ℝ),
      exp (I * ((ε i.castSucc / ħ i.castSucc * s : ℝ) : ℂ)) =
        exp (I * ((ε i.succ / ħ i.succ * s : ℝ) : ℂ))) :
    ∀ i, ε i = ε 0 ∧ ħ i = ħ 0 := by
  intro i
  induction i using Fin.induction with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := orientation_and_unit_glue _ _ _ _ (hε _) (hε _) (hħ _) (hħ _) (hglue i)
    exact ⟨h1.symm.trans ih.1, h2.symm.trans ih.2⟩

end QEG.PaperI.Gluing
