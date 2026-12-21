module

public import Mathlib

/-!
# Paper I, Supplement, Proposition «The doubled Cauchy space carries a natural complex structure in
every dimension»

On `W_q ⊕ W_v` (`v = q̇/ω`), `𝕁(q, v) = (−v, q)` satisfies `𝕁² = −1`, commutes with the diagonal
action of every linear automorphism of `W` (in any dimension), and generates the Hamiltonian flow
`(q, v) ↦ (cos θ q − sin θ v, sin θ q + cos θ v)`; for `sin θ ≠ 0` that flow is induced by no
automorphism of `W` acting diagonally.
-/

@[expose] public section

namespace QEG.PaperI.Doubled

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The doubled complex structure. -/
def J (x : W × W) : W × W := (-x.2, x.1)

theorem J_sq (x : W × W) : J (J x) = -x := by
  simp [J]; rfl

/-- **Natural under every linear automorphism of `W`** (diagonal action). -/
theorem J_natural (g : W →ₗ[ℝ] W) (x : W × W) : J (g x.1, g x.2) = (g (J x).1, g (J x).2) := by
  simp [J]

/-- The Hamiltonian flow on the doubled Cauchy space. -/
noncomputable def flow (θ : ℝ) (x : W × W) : W × W :=
  (Real.cos θ • x.1 - Real.sin θ • x.2, Real.sin θ • x.1 + Real.cos θ • x.2)

theorem flow_eq (θ : ℝ) (x : W × W) : flow θ x = Real.cos θ • x + Real.sin θ • J x := by
  ext <;> simp [flow, J, sub_eq_add_neg, add_comm]

/-- **The flow is induced by no automorphism of `W` away from `sin θ = 0`**: a diagonal map
`(q, v) ↦ (g q, g v)` agreeing with the flow forces `sin θ = 0` (on a nonzero `W`). -/
theorem flow_not_diagonal [Nontrivial W] (θ : ℝ) (g : W →ₗ[ℝ] W)
    (h : ∀ x : W × W, flow θ x = (g x.1, g x.2)) : Real.sin θ = 0 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have h1 := congrArg Prod.fst (h (w, 0))
  have h2 := congrArg Prod.snd (h (w, 0))
  have h3 := congrArg Prod.fst (h (0, w))
  simp only [flow, smul_zero, sub_zero, add_zero, zero_add, map_zero] at h1 h2 h3
  -- `g w = cos θ w` from the first, `g 0 = 0 = sin θ w` from the second
  have : Real.sin θ • w = 0 := by rw [h2]
  exact (smul_eq_zero.mp this).resolve_right hw

end QEG.PaperI.Doubled
