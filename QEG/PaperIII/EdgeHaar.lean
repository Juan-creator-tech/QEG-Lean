module

public import QEG.PaperIII.CubeSpectra

/-!
# Paper III, Corollary 8.20: the first-Haar operator on the edges

The oriented reflections `T_i` of the cube act on vertex functions by `R_i` and on edge cochains by signed
permutations (an edge along `i` is reversed, the others are carried to the parallel edge), compatibly with the
incidence, `d₀ R_i = T_i d₀` (`reflection_compatible`). On the coexact edge space `Σ_i (I − T_i)/2 = ½ d₁ᵀd₁`
(`edge_haar`), the edge counterpart of `Σ_i (I − T_i)/2 = |σ| = ½ d₀ᵀd₀` on vertex functions (`vertex_haar`).
-/

@[expose] public section

open Matrix

namespace QEG.PaperIII.Cube

/-- reflection `0` on vertex functions -/
def Rv0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 1, 0]

/-- reflection `0` on edge cochains -/
def Te0 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

/-- reflection `1` on vertex functions -/
def Rv1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0]

/-- reflection `1` on edge cochains -/
def Te1 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- reflection `2` on vertex functions -/
def Rv2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 1;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0]

/-- reflection `2` on edge cochains -/
def Te2 : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1]

theorem reflection_compatible : d0 * Rv0 = Te0 * d0 ∧ d0 * Rv1 = Te1 * d0 ∧ d0 * Rv2 = Te2 * d0 := by decide

/-- **`Σ_i (I − T_i)/2 = ½ d₁ᵀd₁` on the coexact edge space** (twice: `Σ_i (I − T_i) = d₁ᵀd₁`). -/
theorem edge_haar : ∀ k : Fin 6, ((1 - Te0) + (1 - Te1) + (1 - Te2)) *ᵥ (d1ᵀ *ᵥ faceVec k) =
    (d1ᵀ * d1) *ᵥ (d1ᵀ *ᵥ faceVec k) := by decide

/-- **`Σ_i (I − R_i)/2 = ½ d₀ᵀd₀` on vertex functions** (twice). -/
theorem vertex_haar : (1 - Rv0) + (1 - Rv1) + (1 - Rv2) = d0ᵀ * d0 := by decide

/-- **The upper character carries `A_μ = 3`**: `d₀ᵀd₀ w₁₁₁ = 6 w₁₁₁` (`walshVec 7` is `w₁₁₁`), so `½ d₀ᵀd₀` has the
eigenvalue `3` on it (the `3` of `torsional_modulus_factor`). -/
theorem upper_character : (d0ᵀ * d0) *ᵥ walshVec 7 = (2 * 3 : ℤ) • walshVec 7 := by decide

end QEG.PaperIII.Cube
