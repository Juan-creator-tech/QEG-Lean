module

public import QEG.PaperVN.ParityN

/-!
# The cell-pair exchanges are symmetries of the fixed principal Hamiltonian
(Paper V, Supplemental Theorem S1.62(v); closes Theorem 14.6 and Corollary 14.7)

The proof of the text: «The cube automorphism group permutes vertices, oriented edges, and plaquettes. Every sum in
the operator is invariant under this permutation, while the local potential is identical on every cell and even under
`E ↦ −E`.» This module derives that invariance for the exchanges:

* `cubeAdj`, `cellX_adj`: two cells are adjacent when their labels differ in one bit; every exchange preserves
  adjacency;
* `cellX_invol`, `cellX_equiv`: every exchange is an involution, hence a permutation of the cells;
* `energy_invariant`: every energy of the form `Σ_c V(x_c) + Σ_{c ∼ c'} K(x_c, x_{c'})` (identical on-site term,
  nearest-neighbour coupling) is invariant under the relabelling `x ↦ x ∘ Π_j`;
* `electric_even`, `wilson_even`: the electric term `n²` and the Wilson term `cos θ` are even under the orientation
  reversal `n ↦ −n`, `θ ↦ −θ` induced on the edges.

The passage from the classical form to the operator (a unitary that preserves the closed quadratic form commutes with
its Friedrichs operator) is standard (Kato VI.2.6; cited with `SectorialResolvent`).
-/

@[expose] public section

namespace QEG.PaperVN.CubeSym

open QEG.PaperVN.Parity

/-- adjacency of cube cells: the labels differ in exactly one bit -/
def cubeAdj (c c' : Fin 8) : Prop := c.val ^^^ c'.val = 1 ∨ c.val ^^^ c'.val = 2 ∨ c.val ^^^ c'.val = 4

instance : DecidableRel cubeAdj := fun c c' => by unfold cubeAdj; infer_instance

/-- **Every exchange preserves adjacency.** -/
theorem cellX_adj (j : Fin 3) (c c' : Fin 8) : cubeAdj (cellX j c) (cellX j c') ↔ cubeAdj c c' := by
  revert j c c'; decide

/-- every exchange is an involution -/
theorem cellX_invol (j : Fin 3) (c : Fin 8) : cellX j (cellX j c) = c := by
  revert j c; decide

/-- the exchange as a permutation of the cells -/
def cellX_equiv (j : Fin 3) : Equiv.Perm (Fin 8) := ⟨cellX j, cellX j, cellX_invol j, cellX_invol j⟩

/-- **The energy is invariant.** For every on-site term `V` (the same on every cell) and nearest-neighbour coupling
`K`, `Σ_c V(x_c) + Σ_{c ∼ c'} K(x_c, x_{c'})` is unchanged by `x ↦ x ∘ Π_j`. -/
theorem energy_invariant {X : Type*} (V : X → ℝ) (K : X → X → ℝ) (x : Fin 8 → X) (j : Fin 3) :
    (∑ c, V (x (cellX j c)) + ∑ c, ∑ c', if cubeAdj c c' then K (x (cellX j c)) (x (cellX j c')) else 0) =
      ∑ c, V (x c) + ∑ c, ∑ c', if cubeAdj c c' then K (x c) (x c') else 0 := by
  congr 1
  · exact Equiv.sum_comp (cellX_equiv j) (fun c => V (x c))
  · set F : Fin 8 → Fin 8 → ℝ := fun a b => if cubeAdj a b then K (x a) (x b) else 0
    have h : ∀ c c', (if cubeAdj c c' then K (x (cellX j c)) (x (cellX j c')) else 0) =
        F (cellX j c) (cellX j c') := by
      intro c c'; simp only [F, cellX_adj]
    calc (∑ c, ∑ c', if cubeAdj c c' then K (x (cellX j c)) (x (cellX j c')) else 0)
        = ∑ c, ∑ c', F (cellX_equiv j c) (cellX_equiv j c') :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => h c c'
      _ = ∑ c, ∑ b, F (cellX_equiv j c) b :=
          Finset.sum_congr rfl fun c _ => Equiv.sum_comp (cellX_equiv j) (F (cellX_equiv j c))
      _ = ∑ a, ∑ b, F a b := Equiv.sum_comp (cellX_equiv j) (fun a => ∑ b, F a b)

/-- the electric term is even under orientation reversal -/
theorem electric_even (n : ℤ) : (-n) ^ 2 = n ^ 2 := by ring

/-- the Wilson term is even under orientation reversal -/
theorem wilson_even (θ : ℝ) : Real.cos (-θ) = Real.cos θ := Real.cos_neg θ

end QEG.PaperVN.CubeSym
