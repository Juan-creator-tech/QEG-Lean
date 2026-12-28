module

public import Mathlib

/-!
# The canonical branch of the nucleonic cavity (Paper IV, Suppl. Lemma «Canonical branch of the cavity»)

Mathlib-only.  On the canonical branch the bridge is `J_N = ζJ₀` with `J₀` an equivariant isometry
(Thm S11.15 (i)); a unit vertex amplitude `ζ² = 1` (main Prop. 10.8 (P1)) gives `J_N†J_N = 1`
(`canonical_bridge`), and a unit source amplitude `ξ² = 1` on a unit axial datum gives `‖s_N‖² = 1`
(`canonical_source`).  The order count `A_N = 0` is a reading of the text (one insertion per
factor `α`), not a Lean statement.
-/

@[expose] public section

namespace QEG.PaperIV.CavityN

open Matrix

/-- **Unit bridge**: `(ζJ₀)ᵀ(ζJ₀) = 1` when `J₀ᵀJ₀ = 1` and `ζ² = 1`. -/
theorem canonical_bridge {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (J₀ : Matrix n m ℝ) (ζ : ℝ) (hJ : J₀ᵀ * J₀ = 1) (hζ : ζ ^ 2 = 1) :
    (ζ • J₀)ᵀ * (ζ • J₀) = 1 := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hJ, smul_smul, ← sq, hζ, one_smul]

/-- **Unit source**: `‖ξ u‖² = 1` for a unit vector `u` and `ξ² = 1`. -/
theorem canonical_source {n : Type*} [Fintype n] (u : n → ℝ) (ξ : ℝ) (hu : u ⬝ᵥ u = 1)
    (hξ : ξ ^ 2 = 1) : (ξ • u) ⬝ᵥ (ξ • u) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul]; nlinarith

end QEG.PaperIV.CavityN
