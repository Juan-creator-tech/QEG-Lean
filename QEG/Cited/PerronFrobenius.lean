module

public import Mathlib

/-!
# Cited: the Perron–Frobenius theorem for ground states

Stated as a `Prop`, used only as an explicit hypothesis (see `CITED.md`). Its applicability to
the compact block of the cube (nonpositive hoppings that connect the electric lattice) is proved
in `QEG.PaperV.CubeBlock`.
-/

@[expose] public section

namespace QEG.Cited

open Matrix

/-- **Perron–Frobenius theorem for ground states** (cited: Reed–Simon IV, Thm. XIII.43; Glimm–Jaffe,
*Quantum Physics*, Thm. 3.3.2): for a real symmetric operator whose off-diagonal entries in a basis
are nonpositive and connect every pair of basis vectors, the ground state is simple and can be
chosen strictly positive in that basis. Stated here on a finite basis, the form used for each
truncation `|L_i| ≤ N` of the electric basis. -/
def PerronFrobeniusGround {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) : Prop :=
  H.IsSymm → (∀ i j, i ≠ j → H i j ≤ 0) →
  (∀ i j, Relation.ReflTransGen (fun a b => H a b ≠ 0) i j) →
  ∃ (E : ℝ) (ψ : ι → ℝ), (∀ i, 0 < ψ i) ∧ H *ᵥ ψ = E • ψ ∧
    (∀ (E' : ℝ) (φ : ι → ℝ), φ ≠ 0 → H *ᵥ φ = E' • φ → E ≤ E') ∧
    (∀ φ : ι → ℝ, H *ᵥ φ = E • φ → ∃ c : ℝ, φ = c • ψ)

end QEG.Cited
