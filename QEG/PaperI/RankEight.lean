module

public import QEG.FPGeneral

/-!
# Paper I, Appendix, Proposition «Explicit rank-eight orbit–response reduction»

On the `d = 3` carrier (signature `(+,−,−,−)`), at the covector `k = (k_u, k_n, 0, 0)` and in the
adapted decomposition `h = (φ, b, ψ; B_A, E_A; τ, t^TT)`:

* `rank_eight_form`: the unique invariant quadratic form (the Fierz–Pauli combination, normalized by
  `−½`) is
  `¼(k_n² − k_u²)τ² − τΞ + Σ_A (k_n B_A − k_u E_A)² + (k_u² − k_n²)|t^TT|²`
  with `Ξ = k_n²φ − 2k_u k_n b + k_u²ψ`, for every `h` (no chart restriction);
* `invariants_gauge`: `Ξ`, `k_n B_A − k_u E_A`, `τ` and `t^TT` are unchanged by the relabellings
  `δh = 2k_{(μ}ξ_{ν)}`;
* `rank_eight_det`: the restriction to `(τ, Ξ, A^cmp_1, A^cmp_2)` is
  `[[¼(k_n² − k_u²), −½], [−½, 0]] ⊕ ρ_k² 1`, of determinant `−¼ ρ_k⁴ ≠ 0` for `k ≠ 0`.
-/

@[expose] public section

namespace QEG.PaperI.RankEight

open Matrix QEG.FPGeneral

/-- The carrier metric (inverse metric) in signature `(+,−,−,−)`. -/
def Mη : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

/-- The adapted decomposition of a symmetric tensor. -/
noncomputable def hAd (φ b ψ B₂ B₃ E₂ E₃ τ t₁ t₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![φ, b, B₂, B₃; b, ψ, E₂, E₃; B₂, E₂, τ / 2 + t₁, t₂; B₃, E₃, t₂, τ / 2 - t₁]

/-- **The invariant form in the adapted coordinates.** -/
theorem rank_eight_form (ku kn φ b ψ B₂ B₃ E₂ E₃ τ t₁ t₂ : ℝ) :
    -(1 / 2) * Lgen (M := Mη) ![-1, 2, -2, 1] ![ku, kn, 0, 0] (hAd φ b ψ B₂ B₃ E₂ E₃ τ t₁ t₂) =
      (1 / 4) * (kn ^ 2 - ku ^ 2) * τ ^ 2 - τ * (kn ^ 2 * φ - 2 * ku * kn * b + ku ^ 2 * ψ) +
        ((kn * B₂ - ku * E₂) ^ 2 + (kn * B₃ - ku * E₃) ^ 2) +
          (ku ^ 2 - kn ^ 2) * (t₁ ^ 2 + t₂ ^ 2) := by
  have c0 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 0 = -1 := rfl
  have c1 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 1 = 2 := rfl
  have c2 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 2 = -2 := rfl
  have c3 : (![-1, 2, -2, 1] : Fin 4 → ℝ) 3 = 1 := rfl
  simp only [Lgen, c0, c1, c2, c3, I1, I2, I3, I4, k2, trace, diag, mulVec, dotProduct,
    Matrix.mul_apply, Fin.sum_univ_four, Mη, hAd]
  simp
  ring

/-- **The comparison invariants are relabelling invariant**: under
`δ(φ, b, ψ, B_A, E_A) = (2k_uξ_u, k_nξ_u + k_uξ_n, 2k_nξ_n, k_uξ_A, k_nξ_A)`. -/
theorem invariants_gauge (ku kn φ b ψ B E ξu ξn ξA : ℝ) :
    kn ^ 2 * (φ + 2 * ku * ξu) - 2 * ku * kn * (b + (kn * ξu + ku * ξn)) +
        ku ^ 2 * (ψ + 2 * kn * ξn) = kn ^ 2 * φ - 2 * ku * kn * b + ku ^ 2 * ψ ∧
      kn * (B + ku * ξA) - ku * (E + kn * ξA) = kn * B - ku * E := by
  constructor <;> ring

/-- **The reduced form is nondegenerate**: `det C(k) = −¼ ρ_k⁴`. -/
theorem rank_eight_det (ku kn : ℝ) :
    (!![(1 / 4) * (kn ^ 2 - ku ^ 2), -(1 / 2), 0, 0; -(1 / 2), 0, 0, 0;
        0, 0, ku ^ 2 + kn ^ 2, 0; 0, 0, 0, ku ^ 2 + kn ^ 2] : Matrix (Fin 4) (Fin 4) ℝ).det =
      -(1 / 4) * (ku ^ 2 + kn ^ 2) ^ 2 := by
  have e : (![0, 0, 0, ku ^ 2 + kn ^ 2] : Fin 4 → ℝ) (Fin.succAbove 1 2) = ku ^ 2 + kn ^ 2 := rfl
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, e]
  ring

theorem rank_eight_det_ne (ku kn : ℝ) (hk : ku ≠ 0 ∨ kn ≠ 0) :
    -(1 / 4) * (ku ^ 2 + kn ^ 2) ^ 2 ≠ 0 := by
  have : 0 < ku ^ 2 + kn ^ 2 := by
    rcases hk with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg kn]
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith [sq_nonneg ku]
  have : 0 < (ku ^ 2 + kn ^ 2) ^ 2 := by positivity
  linarith

end QEG.PaperI.RankEight
