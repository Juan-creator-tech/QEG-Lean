module

public import QEG.PaperV.SupplementII
public import QEG.PaperV.SupplementIV
public import QEG.PaperV.Partials2

/-!
# Exact local Hessian and local admissibility (Paper V, Supplement, Prop. S3.1)

For `V(x, S) = ρ[a x²/2 + b‖S‖²/2 + λ(x² + κ‖S‖²)²/4]` on `ℝ ⊕ Sym²₀` (`fullV`):

* `general_line`: along any line `(x + tv, S + tT)` the potential is an explicit quartic in `t`; its `t²`
  coefficient is `½D²V[(v, T)]` with `D²V[(v, T)] = ρ[a v² + b‖T‖² + 2λ(xv + κ⟨S, T⟩)² + λ(x² + κ‖S‖²)(v² + κ‖T‖²)]`;
* `hessian_floor`: for `a, b, λ, κ > 0`, `D²V[(v, T)] ≥ ρ min{a, b}(v² + ‖T‖²)` (eq. `qeguvglobalhessianfloor`);
* the tangential eigenvalue `λ_⊥` and the trace–radial block `H_∥` are `tangential_eigenvalue` and `radial_block`
  (`PaperV/Partials2`), the partials `radW_partials` and the block floor `radial_hessian_floor`
  (`PaperV/SupplementIV`); all neutral (Mathlib only).
-/

@[expose] public section

namespace QEG.PaperVN.HessianFloor

open QEG.PaperV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second directional derivative (Hessian quadratic form) of `fullV` at `(x, S)` in direction `(v, T)`. -/
noncomputable def hessQ (ρ a b lam κ x v : ℝ) (S T : E) : ℝ :=
  ρ * (a * v ^ 2 + b * ‖T‖ ^ 2 + 2 * lam * (x * v + κ * inner ℝ S T) ^ 2 +
    lam * (x ^ 2 + κ * ‖S‖ ^ 2) * (v ^ 2 + κ * ‖T‖ ^ 2))

/-- **The potential along a line**: `V(x + tv, S + tT) = V + t·c₁ + (t²/2)·D²V[(v, T)] + t³c₃ + t⁴c₄`. -/
theorem general_line (ρ a b lam κ x v t : ℝ) (S T : E) :
    fullV ρ a b lam κ (x + t * v, S + t • T) = fullV ρ a b lam κ (x, S) +
      t * (ρ * (a * x * v + b * inner ℝ S T + lam * (x ^ 2 + κ * ‖S‖ ^ 2) * (x * v + κ * inner ℝ S T))) +
      t ^ 2 / 2 * hessQ ρ a b lam κ x v S T +
      t ^ 3 * (ρ * lam * (x * v + κ * inner ℝ S T) * (v ^ 2 + κ * ‖T‖ ^ 2)) +
      t ^ 4 * (ρ * lam / 4 * (v ^ 2 + κ * ‖T‖ ^ 2) ^ 2) := by
  have hn : ‖S + t • T‖ ^ 2 = ‖S‖ ^ 2 + 2 * t * inner ℝ S T + t ^ 2 * ‖T‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simp only [fullV, srcQ, hn, hessQ]
  ring

/-- **The global Hessian floor** (eq. `qeguvglobalhessianfloor`): `D²V ≥ ρ min{a, b}·1`. -/
theorem hessian_floor {ρ a b lam κ : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a) (hb : 0 < b) (hl : 0 < lam) (hκ : 0 < κ)
    (x v : ℝ) (S T : E) :
    ρ * min a b * (v ^ 2 + ‖T‖ ^ 2) ≤ hessQ ρ a b lam κ x v S T := by
  unfold hessQ
  have hma := min_le_left a b
  have hmb := min_le_right a b
  have h1 : 0 ≤ 2 * lam * (x * v + κ * inner ℝ S T) ^ 2 := by positivity
  have h2 : 0 ≤ lam * (x ^ 2 + κ * ‖S‖ ^ 2) * (v ^ 2 + κ * ‖T‖ ^ 2) := by positivity
  have h3 : min a b * (v ^ 2 + ‖T‖ ^ 2) ≤ a * v ^ 2 + b * ‖T‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hma) (sq_nonneg v),
      mul_nonneg (sub_nonneg.mpr hmb) (sq_nonneg ‖T‖)]
  have : min a b * (v ^ 2 + ‖T‖ ^ 2) ≤ a * v ^ 2 + b * ‖T‖ ^ 2 + 2 * lam * (x * v + κ * inner ℝ S T) ^ 2 +
      lam * (x ^ 2 + κ * ‖S‖ ^ 2) * (v ^ 2 + κ * ‖T‖ ^ 2) := by linarith
  calc ρ * min a b * (v ^ 2 + ‖T‖ ^ 2) = ρ * (min a b * (v ^ 2 + ‖T‖ ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hρ

end QEG.PaperVN.HessianFloor
