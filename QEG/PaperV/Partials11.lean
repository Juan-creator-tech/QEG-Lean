module

public import Mathlib
public import QEG.PaperV.DarkSector

/-!
# Paper V: Gaussian expectations of the one-step trace–shear coupling map

Supp. Thm. `thm:qeguvcouplingmap`: `quartic_decomposition`, `weightC`, `covK`,
`gaussian_invariants`, `retained_quadratic`, `tadpoles`, `weight_counts`, `fast_variance`.
-/

@[expose] public section

open Matrix

namespace QEG.PaperV.Partials

open QEG.PaperV

/-! ## One-step trace–shear coupling map: Gaussian expectations (Supp. Thm. `thm:qeguvcouplingmap`) -/

/-- **Quartic decomposition** (Supp. eq. `eq:qeguvquarticdecomposition`): for a symmetric `C`, with
`ξ_c = a u + y_c` and `∑_c y_c = 0`,
`∑ (ξ_cᵀCξ_c)² = n a⁴ A² + ∑ D_c² + 2a² A ∑ D_c + 4a² ∑ B_c² + 4a ∑ B_c D_c`,
`A = uᵀCu`, `B_c = uᵀCy_c`, `D_c = y_cᵀCy_c` (with `a = 1/√n`: `A²/n`, `2A/n`, `4/n`, `4/√n`). -/
theorem quartic_decomposition {m : Type*} [Fintype m] {ι : Type*} (s : Finset ι)
    (C : Matrix m m ℝ) (hC : Cᵀ = C) (a : ℝ) (u : m → ℝ) (y : ι → m → ℝ)
    (hy : ∑ c ∈ s, y c = 0) :
    ∑ c ∈ s, ((a • u + y c) ⬝ᵥ (C *ᵥ (a • u + y c))) ^ 2 =
      s.card * a ^ 4 * (u ⬝ᵥ (C *ᵥ u)) ^ 2 + ∑ c ∈ s, (y c ⬝ᵥ (C *ᵥ y c)) ^ 2 +
      2 * a ^ 2 * (u ⬝ᵥ (C *ᵥ u)) * ∑ c ∈ s, (y c ⬝ᵥ (C *ᵥ y c)) +
      4 * a ^ 2 * ∑ c ∈ s, (u ⬝ᵥ (C *ᵥ y c)) ^ 2 +
      4 * a * ∑ c ∈ s, (u ⬝ᵥ (C *ᵥ y c)) * (y c ⬝ᵥ (C *ᵥ y c)) := by
  have hsym : ∀ v w : m → ℝ, w ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ (C *ᵥ w) := by
    intro v w
    rw [dotProduct_mulVec, ← mulVec_transpose, hC, dotProduct_comm]
  have hB : ∑ c ∈ s, (u ⬝ᵥ (C *ᵥ y c)) = 0 := by
    rw [← dotProduct_sum, ← mulVec_sum, hy, mulVec_zero, dotProduct_zero]
  have hpt : ∀ c ∈ s, ((a • u + y c) ⬝ᵥ (C *ᵥ (a • u + y c))) ^ 2 =
      a ^ 4 * (u ⬝ᵥ (C *ᵥ u)) ^ 2 + (y c ⬝ᵥ (C *ᵥ y c)) ^ 2 +
      2 * a ^ 2 * (u ⬝ᵥ (C *ᵥ u)) * (y c ⬝ᵥ (C *ᵥ y c)) + 4 * a ^ 2 * (u ⬝ᵥ (C *ᵥ y c)) ^ 2 +
      4 * a * (u ⬝ᵥ (C *ᵥ y c)) * (y c ⬝ᵥ (C *ᵥ y c)) +
      4 * a ^ 3 * (u ⬝ᵥ (C *ᵥ u)) * (u ⬝ᵥ (C *ᵥ y c)) := by
    intro c _
    have h := hsym u (y c)
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, h]
    ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hB]
  have e : ∑ x ∈ s, 4 * a * (u ⬝ᵥ (C *ᵥ y x)) * (y x ⬝ᵥ (C *ᵥ y x)) =
      4 * a * ∑ c ∈ s, (u ⬝ᵥ (C *ᵥ y c)) * (y c ⬝ᵥ (C *ᵥ y c)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]; ring

/-- The trace–shear weight `C = diag(3, κ_V I₅)` and the fast covariance `K = diag(v_τ, v_S I₅)`. -/
def weightC (κ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![3, κ, κ, κ, κ, κ]
def covK (vτ vS : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := diagonal ![vτ, vS, vS, vS, vS, vS]

/-- **The Gaussian invariants**: `tr(CK) = Θ = 3v_τ + 5κ_V v_S` and
`tr((CK)²) = Ξ = 9v_τ² + 5κ_V² v_S²`; by Wick's theorem (cited) `⟨D_c⟩ = Θ`,
`⟨D_c²⟩ = Θ² + 2Ξ`, `⟨B_c²⟩ = uᵀCKCu`, `⟨B_c D_c⟩ = 0`. -/
theorem gaussian_invariants (κ vτ vS : ℝ) :
    (weightC κ * covK vτ vS).trace = 3 * vτ + 5 * κ * vS ∧
    ((weightC κ * covK vτ vS) * (weightC κ * covK vτ vS)).trace = 9 * vτ ^ 2 + 5 * κ ^ 2 * vS ^ 2 := by
  simp only [weightC, covK, diagonal_mul_diagonal, Matrix.trace, diag_apply, diagonal_apply_eq,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  constructor <;> simp <;> ring

/-- `uᵀ C K C u = 9 v_τ τ² + κ_V² v_S |S|²` for `u = (τ, S)`. -/
theorem retained_quadratic (κ vτ vS : ℝ) (u : Fin 6 → ℝ) :
    u ⬝ᵥ ((weightC κ * covK vτ vS * weightC κ) *ᵥ u) =
      9 * vτ * u 0 ^ 2 + κ ^ 2 * vS * (u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + u 4 ^ 2 + u 5 ^ 2) := by
  simp only [weightC, covK, diagonal_mul_diagonal, mulVec_diagonal, dotProduct, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp; ring

/-- **The tadpoles** (eqs. `eq:qeguvtraceflow`, `eq:qeguvshearflow`, `eq:qeguvvacuumflow`): on the
`2 × 2 × 2` block (`n = 8`) the fast expectation of the quartic is
`A²/8 + 8(Θ² + 2Ξ) + 2AΘ + 4uᵀCKCu`, i.e. `A²/8 + 8(Θ² + 2Ξ) + 2(3Θ + 18v_τ)τ² + 2(κ_VΘ + 2κ_V²v_S)|S|²`
with `A = 3τ² + κ_V|S|²`. -/
theorem tadpoles (κ vτ vS τ S2 : ℝ) :
    let Θ := 3 * vτ + 5 * κ * vS
    let Ξ := 9 * vτ ^ 2 + 5 * κ ^ 2 * vS ^ 2
    let A := 3 * τ ^ 2 + κ * S2
    A ^ 2 / 8 + 8 * (Θ ^ 2 + 2 * Ξ) + 2 / 8 * A * (8 * Θ) + 4 / 8 * (8 * (9 * vτ * τ ^ 2 + κ ^ 2 * vS * S2)) =
      A ^ 2 / 8 + 8 * (Θ ^ 2 + 2 * Ξ) + 2 * (3 * Θ + 18 * vτ) * τ ^ 2 +
        2 * (κ * Θ + 2 * κ ^ 2 * vS) * S2 := by
  intro Θ Ξ A
  simp only [A]; ring

/-- **Fast-vacuum variance** (eq. `eq:qeguvfastvariance`): the seven nonzero characters of the cube
have weights `1, 1, 1, 2, 2, 2, 3`; the ground-state variance `1/(2ω)` of a mode of frequency
`√(|σ| + μ)`, averaged over the eight cells, sums to
`𝔳(μ) = (1/16)(3/√(1+μ) + 3/√(2+μ) + 1/√(3+μ))`. -/
theorem weight_counts :
    (Finset.univ.filter fun s : Fin 3 → ZMod 2 => wtc s = 1).card = 3 ∧
    (Finset.univ.filter fun s : Fin 3 → ZMod 2 => wtc s = 2).card = 3 ∧
    (Finset.univ.filter fun s : Fin 3 → ZMod 2 => wtc s = 3).card = 1 := by
  decide

theorem fast_variance (μ : ℝ) :
    (1 / 8) * (3 * (1 / (2 * √(1 + μ))) + 3 * (1 / (2 * √(2 + μ))) + 1 / (2 * √(3 + μ))) =
      1 / 16 * (3 / √(1 + μ) + 3 / √(2 + μ) + 1 / √(3 + μ)) := by
  ring

end QEG.PaperV.Partials
