module

public import Mathlib

/-!
# Paper IV, Supplemental Sections S1 and S11: the electron incidence block and stationary values

* Neutral copies of `IncidenceAndFrames.incidence_dim`, `uniform_mean` (proved here by
  transpositions, without `ChargedFactors`), `orbit_haar`.
* `stationary_schur_hilbert` (Thm S1.1 on a Hilbert slice): for a bounded, self-adjoint, positive
  `H` with bounded inverse `G`, `q' = −Gb` solves `Hq' + b = 0`, the Schur term `⟪b, Gb⟫` is
  nonnegative and vanishes iff `b = 0`.
-/

@[expose] public section

open TensorProduct

namespace QEG.PaperIV.ElectronTen

/-- `ℝ³_fill ⊗ ℝ³_emb ⊗ Ran P_⊥` has dimension `3·3·2 = 18`. -/
theorem incidence_dim :
    Module.finrank ℝ ((Fin 3 → ℝ) ⊗[ℝ] (Fin 3 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) = 18 := by
  simp [Module.finrank_tensorProduct]

/-- A weight on the eighteen incidences invariant under all permutations is constant; normalized,
it is `1/18`. -/
theorem uniform_mean (w : Fin 18 → ℝ) (hw : ∀ (σ : Equiv.Perm (Fin 18)) x, w (σ x) = w x)
    (hsum : ∑ x, w x = 1) (x : Fin 18) : w x = 1 / 18 := by
  have hc : ∀ y, w y = w x := fun y => by
    have := hw (Equiv.swap x y) x
    rw [Equiv.swap_apply_left] at this
    exact this
  have : ∑ y : Fin 18, w y = 18 * w x := by
    rw [Finset.sum_congr rfl (fun y _ => hc y)]; simp
  rw [this] at hsum; linarith

/-- The normalized Haar measure `dϑ/π` on `[0, π)` has mass one. -/
theorem orbit_haar : 1 / Real.pi * ∫ _θ in (0 : ℝ)..Real.pi, (1 : ℝ) = 1 := by
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  exact one_div_mul_cancel Real.pi_ne_zero

open scoped InnerProductSpace

/-- **Theorem S1.1, algebraic step on a Hilbert slice.** -/
theorem stationary_schur_hilbert {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H G : E →L[ℝ] E) (hHG : ∀ x, H (G x) = x) (hGH : ∀ x, G (H x) = x)
    (hsa : ∀ x y, ⟪H x, y⟫_ℝ = ⟪x, H y⟫_ℝ) (hpos : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫_ℝ)
    (b : E) (Eaa : ℝ) :
    H (-(G b)) + b = 0 ∧ Eaa + ⟪b, -(G b)⟫_ℝ = Eaa - ⟪b, G b⟫_ℝ ∧
    0 ≤ ⟪b, G b⟫_ℝ ∧ (⟪b, G b⟫_ℝ = 0 ↔ b = 0) := by
  have key : ⟪b, G b⟫_ℝ = ⟪H (G b), G b⟫_ℝ := by rw [hHG]
  refine ⟨by rw [map_neg, hHG]; abel, by rw [inner_neg_right]; ring, ?_, ?_⟩
  · rw [key]
    by_cases h : G b = 0
    · rw [h]; simp
    · exact (hpos _ h).le
  · constructor
    · intro h0
      by_contra hb
      have hG : G b ≠ 0 := fun h => hb (by rw [← hHG b, h, map_zero])
      have := hpos _ hG
      rw [← key, h0] at this
      exact lt_irrefl _ this
    · rintro rfl; simp

end QEG.PaperIV.ElectronTen
