module

public import QEG.PaperI.Bridge

/-!
# Persistence for `M ü + K u = 0` (Paper I, l. 1943)

The proposition as the text states it, for a retained system `M ü + K u = 0` with `M` invertible:
it is `persistence_variational_MK` for `W = M⁻¹ K`.
-/

@[expose] public section

namespace QEG.PaperI

open Matrix

/-- **Proposition «Persistence supplies a positive variational representative».** If every solution of
`M ü + K u = 0` (`M` invertible) is bounded in both history directions, there are a positive multiplier
`A` and a symmetric positive `A M⁻¹ K` with the same equations: `M a + K x = 0 ↔ A a + (A M⁻¹ K) x = 0`. -/
theorem persistence_MK (hBD : Cited.BoundedOrbitsDiagonal) (hRB : Cited.RecurrentLinearBounded) {n : ℕ}
    (M K : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M.det)
    (hbdd : ∀ u u' : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (u' t) t) →
      (∀ t, ∃ a, HasDerivAt u' a t ∧ M *ᵥ a + K *ᵥ u t = 0) → ∃ b, ∀ t, ‖u t‖ ≤ b) :
    ∃ A Km : Matrix (Fin n) (Fin n) ℝ, A.PosDef ∧ Km.PosDef ∧ Kmᵀ = Km ∧
      ∀ a x : Fin n → ℝ, M *ᵥ a + K *ᵥ x = 0 ↔ A *ᵥ a + Km *ᵥ x = 0 := by
  have key : ∀ a x : Fin n → ℝ, M *ᵥ a + K *ᵥ x = 0 ↔ a + (M⁻¹ * K) *ᵥ x = 0 := by
    intro a x
    constructor
    · intro h
      have := congrArg (fun v => M⁻¹ *ᵥ v) h
      simpa [mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hM] using this
    · intro h
      have := congrArg (fun v => M *ᵥ v) h
      simpa [mulVec_add, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv _ hM] using this
  obtain ⟨A, Km, hA, hK, hKs, h⟩ := persistence_variational_MK hBD hRB (M⁻¹ * K) fun u u' hu hu' =>
    hbdd u u' hu fun t => ⟨_, hu' t, (key _ _).mpr (by simp)⟩
  exact ⟨A, Km, hA, hK, hKs, fun a x => (key a x).trans (h a x)⟩

end QEG.PaperI
