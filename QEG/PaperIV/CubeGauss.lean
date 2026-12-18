module

public import Mathlib
public import QEG.PaperV.CubeBlock

/-!
# Paper IV: conserved charged sectors on the cube

Theorem `thm:qegIVR0CubeGauss` (nonempty conserved charged sectors on the cube):

* `incidence`, `gauss`: the oriented vertex–edge incidence `d₀` of the cube and the Gauss operator
  `Ĝ = d₀ᵀ n̂` on electric integers;
* `boundary_boundary`: `d₁ d₀ = 0` with the face–edge incidence of `QEG.PaperV.CubeBlock`;
* `gauss_sum_zero`, `treeFlow`, `gauss_treeFlow`, `sector_nonempty_iff`: (i) the sector
  `ker(Ĝ - N)` is nonempty exactly when `N ∈ ℤ⁸` and `Σ_v N_v = 0` (a spanning-tree flow realizes
  every neutral integral charge);
* `path_norm`, `path_energy`: (iii) a unit source and sink joined by a simple path of length `ℓ`
  has trial cost `½E_*e²ℓ = 2παE_*ℓ`.
-/

@[expose] public section

namespace QEG.PaperIV.CubeGauss

open Matrix

/-- Oriented vertex–edge incidence of the cube: vertex `v ∈ Fin 8` is the binary point
`(v₂, v₁, v₀)`, the twelve edges are ordered as in `QEG.PaperV.CubeBlock.boundary` and oriented from
the smaller to the larger endpoint (`-1` at the tail, `+1` at the head). -/
def incidence : Matrix (Fin 12) (Fin 8) ℤ :=
  !![-1, 1, 0, 0, 0, 0, 0, 0;
     -1, 0, 1, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 1, 0, 0, 0;
     0, -1, 0, 1, 0, 0, 0, 0;
     0, -1, 0, 0, 0, 1, 0, 0;
     0, 0, -1, 1, 0, 0, 0, 0;
     0, 0, -1, 0, 0, 0, 1, 0;
     0, 0, 0, -1, 0, 0, 0, 1;
     0, 0, 0, 0, -1, 1, 0, 0;
     0, 0, 0, 0, -1, 0, 1, 0;
     0, 0, 0, 0, 0, -1, 0, 1;
     0, 0, 0, 0, 0, 0, -1, 1]

/-- The Gauss operator on electric integers: `Ĝ = d₀ᵀ n̂`, the net electric flux into each vertex. -/
def gauss (m : Fin 12 → ℤ) : Fin 8 → ℤ := incidenceᵀ *ᵥ m

/-- **The boundary of a boundary vanishes**: `d₁ d₀ = 0` for the face–edge incidence of
`CubeBlock` and the edge–vertex incidence above. -/
theorem boundary_boundary :
    QEG.PaperV.CubeBlock.boundary * incidence.map (Int.cast : ℤ → ℚ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [QEG.PaperV.CubeBlock.boundary, incidence, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The total charge of any electric configuration vanishes. -/
theorem gauss_sum_zero (m : Fin 12 → ℤ) : ∑ v, gauss m v = 0 := by
  simp [gauss, incidence, mulVec, dotProduct, Fin.sum_univ_succ]; ring

/-- A spanning-tree flow realizing the charges `N`. -/
def treeFlow (N : Fin 8 → ℤ) : Fin 12 → ℤ :=
  ![N 1 + N 3 + N 7 + N 5, N 2 + N 6, N 4, N 3 + N 7, N 5, 0, N 6, N 7, 0, 0, 0, 0]

theorem gauss_treeFlow (N : Fin 8 → ℤ) (hN : ∑ v, N v = 0) : gauss (treeFlow N) = N := by
  rw [Fin.sum_univ_eight] at hN
  ext v; fin_cases v <;>
    simp [gauss, treeFlow, incidence, mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

/-- **Nonempty charged sectors** (Thm. `thm:qegIVR0CubeGauss`(i)): the joint eigenvalues of the
link electric operators are the integer configurations `m ∈ ℤ¹²` (Fourier basis of `L²(𝕋¹²)`), so
`ker(Ĝ - N) ≠ 0` exactly when `N = d₀ᵀ m` for some `m`; and this happens if and only if `N` is
integral with `Σ_v N_v = 0`. -/
theorem sector_nonempty_iff (N : Fin 8 → ℝ) :
    (∃ m : Fin 12 → ℤ, (fun v => (gauss m v : ℝ)) = N) ↔
      ∃ k : Fin 8 → ℤ, (fun v => (k v : ℝ)) = N ∧ ∑ v, k v = 0 := by
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨gauss m, rfl, gauss_sum_zero m⟩
  · rintro ⟨k, rfl, hk⟩; exact ⟨treeFlow k, by rw [gauss_treeFlow k hk]⟩

/-- A unit source and sink joined by a simple edge path of length `ℓ`: a flow with entries in
`{-1, 0, 1}` supported on `ℓ` edges has `‖m‖² = ℓ`, so the trial bound `½E_*e²‖m‖²` of
Thm. `thm:qegIVR0CubeGauss`(iii) is `½E_*e²ℓ`, that is `2παE_*ℓ` at `e² = 4πα`. -/
theorem path_norm (m : Fin 12 → ℤ) (S : Finset (Fin 12)) (hS : ∀ e ∈ S, m e = 1 ∨ m e = -1)
    (hout : ∀ e ∉ S, m e = 0) : ∑ e, (m e : ℝ) ^ 2 = S.card := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun e _ he => by simp [hout e he])]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases hS e he with h | h <;> simp [h]

theorem path_energy (E α ℓ : ℝ) : 1 / 2 * E * (4 * Real.pi * α) * ℓ = 2 * Real.pi * α * E * ℓ := by
  ring

end QEG.PaperIV.CubeGauss
