module

public import QEG.Unmarked

@[expose] public section

/-!
# Paper II, Section 6: no cosmological term on the unmarked carrier

On a four-dimensional chart, a change of unit `G ↦ cG` (`c > 0`) multiplies the scalar
curvature by `c⁻¹` (Paper I, `scalar_smul`) and the density `√|det G|` by `c²`.

* `sqrt_det_smul`: `√|det (cG)| = c² √|det G|`.
* `density_covariant`: the Einstein–Hilbert density with cosmological coefficient,
  `(R - 2Λ)√|det G|`, is covariant under a change of unit, multiplying by `c` (the change
  of the action unit), exactly when the coefficient is carried along as `Λ ↦ c⁻¹ Λ`.
* `cosmological_zero_of_unitfree`: a cosmological coefficient generated from data that no
  change of unit alters vanishes. A cosmological constant is therefore a datum of the
  state, never a parameter of the primitive action.
-/

namespace QEG.PaperII

open Matrix QEG.Connection QEG.Readings

/-- The cosmological coefficient: a quantity of weight `-1` under a change of unit. -/
@[ext] structure Cosmo where
  lam : ℝ

noncomputable instance instCosmoAction : MulAction ℝˣ Cosmo where
  smul c s := ⟨((c : ℝ))⁻¹ * s.lam⟩
  one_smul s := by
    obtain ⟨l⟩ := s
    show (⟨((1 : ℝˣ) : ℝ)⁻¹ * l⟩ : Cosmo) = ⟨l⟩
    simp
  mul_smul c d s := by
    obtain ⟨l⟩ := s
    show (⟨(((c * d : ℝˣ) : ℝ))⁻¹ * l⟩ : Cosmo) = ⟨(c : ℝ)⁻¹ * ((d : ℝ)⁻¹ * l)⟩
    rw [Units.val_mul, mul_inv, mul_assoc]

/-- The density changes by `c²` in four dimensions. -/
theorem sqrt_det_smul (c : ℝ) (hc : 0 < c) (g : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt |(c • g).det| = c ^ 2 * Real.sqrt |g.det| := by
  rw [det_smul, Fintype.card_fin, abs_mul, Real.sqrt_mul (abs_nonneg _)]
  rw [abs_of_pos (by positivity), show c ^ 4 = (c ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- **Covariance of the gravitational density under a change of unit.** -/
theorem density_covariant (c : ℝ) (hc : 0 < c) (G : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hG : ∀ x, (G x).det ≠ 0) (Λ : ℝ) (x : Fin 4 → ℝ) :
    (scalar (fun y => c • G y) x - 2 * (c⁻¹ * Λ)) * Real.sqrt |(c • G x).det| =
      c * ((scalar G x - 2 * Λ) * Real.sqrt |(G x).det|) := by
  rw [scalar_smul c hc.ne' G hG x, sqrt_det_smul c hc]
  field_simp

/-- **No cosmological term on the unmarked carrier.** -/
theorem cosmological_zero_of_unitfree {R : Type*} [MulAction ℝˣ R] {r : R}
    (hr : ∀ k ∈ Units.posSubgroup ℝ, k • r = r) (Λ : ℝ) (hgen : Generated ℝˣ r (⟨Λ⟩ : Cosmo)) :
    Λ = 0 := by
  have h := fixed_of_unmarked (Units.posSubgroup ℝ) hr hgen (Units.mk0 2 two_ne_zero)
    (show (0 : ℝ) < 2 by norm_num)
  have := congrArg Cosmo.lam h
  change ((2 : ℝ))⁻¹ * Λ = Λ at this
  linarith

end QEG.PaperII
