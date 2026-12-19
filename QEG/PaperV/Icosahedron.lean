module

public import Mathlib

/-!
# Paper V: the three distances of the selected shell

Cor. `cor:qegpackuniversaloptimality`: `vert`, `d2`, `three_distances` (squared distances `4`,
`4φ + 4`, `4φ + 8` between distinct vertices), `on_sphere`, `golden`; with the `5`-design property the
shell is sharp, and universally optimal by Cohn–Kumar (cited).
-/

@[expose] public section
namespace QEG.PaperV.Icosahedron
open Real

/-- The twelve vertices `(0, ±1, ±φ)` and their cyclic permutations. -/
noncomputable def vert (φ : ℝ) : Fin 12 → Fin 3 → ℝ := ![
  ![0, 1, φ], ![0, -1, φ], ![0, 1, -φ], ![0, -1, -φ],
  ![1, φ, 0], ![-1, φ, 0], ![1, -φ, 0], ![-1, -φ, 0],
  ![φ, 0, 1], ![φ, 0, -1], ![-φ, 0, 1], ![-φ, 0, -1]]

noncomputable def d2 (φ : ℝ) (i j : Fin 12) : ℝ := ∑ k, (vert φ i k - vert φ j k) ^ 2

/-- **The icosahedron has three distances** (Cor. `cor:qegpackuniversaloptimality`): between distinct
vertices the squared distance is `4`, `4φ + 4` or `4φ + 8`; with the spherical `5`-design property
(Thm. `thm:qegpackingclassification`) it is sharp, and universally optimal by Cohn–Kumar (cited). -/
theorem three_distances {φ : ℝ} (g : φ ^ 2 = φ + 1) (i j : Fin 12) (h : i ≠ j) :
    d2 φ i j = 4 ∨ d2 φ i j = 4 * φ + 4 ∨ d2 φ i j = 4 * φ + 8 := by
  fin_cases i <;> fin_cases j <;> simp [d2, vert, Fin.sum_univ_three] at h ⊢ <;>
    first
    | (left; linarith [g])
    | (right; left; linarith [g])
    | (right; right; linarith [g])

theorem on_sphere {φ : ℝ} (g : φ ^ 2 = φ + 1) (i : Fin 12) : ∑ k, vert φ i k ^ 2 = φ + 2 := by
  fin_cases i <;> simp [vert, Fin.sum_univ_three] <;> linarith [g]

end QEG.PaperV.Icosahedron

namespace QEG.PaperV.Icosahedron
/-- The golden ratio satisfies the hypothesis. -/
theorem golden : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
end QEG.PaperV.Icosahedron
