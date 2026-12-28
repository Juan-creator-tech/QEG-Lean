module

public import Mathlib
public import QEG.PaperV.SupplementIII

/-!
# Paper IV, Supplement §S5: the convex trace–shear family (neutral copy of the `Partials3` lemma,
importing only `PaperV.SupplementII`), and independence of two Yukawa profiles
-/

@[expose] public section

open Filter Topology

namespace QEG.PaperIV.TraceShearN

/-! ## A convex trace–shear family (Supp. Prop. `prop:qegIVlegacyHessian`) -/

/-- **(i)–(iii)**: the family `U = ρ[a x²/2 + b‖S‖²/2 + λ(x² + κ‖S‖²)²/4]` is Paper V's `fullV`,
strictly convex (`fullV_strictConvex`) and coercive (`fullV_coercive`); with `κ = 1`, `ρλ = 4c₄`
its quartic part is `c₄ Q_src²` and with `b = 0`, `ρa = 2c₂` it is `c₂x² + c₄Q_src²`; along a TT
direction `U(0, tS) = ρb t²‖S‖²/2 + ρλκ² t⁴‖S‖⁴/4`, so the Hessian at the origin on a TT plane is
`ρb`. -/
theorem trace_shear_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ a b lam κ : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 ≤ b) (hl : 0 < lam) (hκ : 0 < κ) :
    StrictConvexOn ℝ Set.univ (QEG.PaperV.fullV (E := E) ρ a b lam κ) ∧
    (∀ M : ℝ, ∃ C, ∀ p : ℝ × E, QEG.PaperV.fullV ρ a b lam κ p ≤ M → ‖p‖ ≤ C) ∧
    (∀ (c₂ c₄ : ℝ) (p : ℝ × E), κ = 1 → ρ * lam = 4 * c₄ → b = 0 → ρ * a = 2 * c₂ →
      QEG.PaperV.fullV ρ a b lam κ p = c₂ * p.1 ^ 2 + c₄ * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ 2) ∧
    (∀ (S : E) (t : ℝ), QEG.PaperV.fullV ρ a b lam κ (0, t • S) =
      ρ * b / 2 * t ^ 2 * ‖S‖ ^ 2 + ρ * lam * κ ^ 2 / 4 * t ^ 4 * ‖S‖ ^ 4) := by
  refine ⟨QEG.PaperV.fullV_strictConvex hρ ha.le hb hl hκ,
    fun M => QEG.PaperV.fullV_coercive hρ ha hb hl hκ M, fun c₂ c₄ p h1 h2 h3 h4 => ?_,
    fun S t => ?_⟩
  · simp only [QEG.PaperV.fullV, QEG.PaperV.srcQ, h1, h3]
    have e1 : ρ * (a / 2 * p.1 ^ 2) = c₂ * p.1 ^ 2 := by
      have : ρ * a / 2 = c₂ := by linarith
      calc ρ * (a / 2 * p.1 ^ 2) = ρ * a / 2 * p.1 ^ 2 := by ring
        _ = c₂ * p.1 ^ 2 := by rw [this]
    have e2 : ρ * (lam / 4) = c₄ := by linarith
    calc ρ * (a / 2 * p.1 ^ 2 + 0 / 2 * ‖p.2‖ ^ 2 + lam / 4 * (p.1 ^ 2 + 1 * ‖p.2‖ ^ 2) ^ 2)
        = ρ * (a / 2 * p.1 ^ 2) + ρ * (lam / 4) * (p.1 ^ 2 + ‖p.2‖ ^ 2) ^ 2 := by ring
      _ = _ := by rw [e1, e2]
  · simp only [QEG.PaperV.fullV, QEG.PaperV.srcQ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring

/-- **Two Yukawa profiles with different ranges are independent** (Prop S5.5): if
`c₁e^{−ar}/r + c₂e^{−br}/r = 0` for all `r > 0` and `a ≠ b`, then `c₁ = c₂ = 0`. -/
theorem yukawa_independent {a b c₁ c₂ : ℝ} (hab : a ≠ b)
    (h : ∀ r : ℝ, 0 < r → c₁ * Real.exp (-a * r) / r + c₂ * Real.exp (-b * r) / r = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h' : ∀ r : ℝ, 0 < r → c₁ * Real.exp (-a * r) + c₂ * Real.exp (-b * r) = 0 := by
    intro r hr
    have := h r hr
    rw [← add_div, div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 hr.ne'
  have e1 := h' 1 one_pos
  have e2 := h' 2 two_pos
  -- with X = e^{-a}, Y = e^{-b}: c₁X + c₂Y = 0, c₁X² + c₂Y² = 0
  set X := Real.exp (-a) with hX
  set Y := Real.exp (-b) with hY
  have hX2 : Real.exp (-a * 2) = X ^ 2 := by rw [hX, ← Real.exp_natCast_mul]; ring_nf
  have hY2 : Real.exp (-b * 2) = Y ^ 2 := by rw [hY, ← Real.exp_natCast_mul]; ring_nf
  simp only [mul_one] at e1
  rw [hX2, hY2] at e2
  have hXY : X ≠ Y := by
    intro hxy
    apply hab
    have := Real.exp_injective hxy
    linarith
  have hXpos : 0 < X := Real.exp_pos _
  have hYpos : 0 < Y := Real.exp_pos _
  -- c₂Y(Y − X) = 0 from e2 − X·e1
  have k : c₂ * Y * (Y - X) = 0 := by nlinarith [e1, e2]
  have hc2 : c₂ = 0 := by
    rcases mul_eq_zero.mp k with h1 | h1
    · rcases mul_eq_zero.mp h1 with h2 | h2
      · exact h2
      · exact absurd h2 hYpos.ne'
    · exact absurd (sub_eq_zero.mp h1).symm hXY
  refine ⟨?_, hc2⟩
  rw [hc2, zero_mul, add_zero] at e1
  rcases mul_eq_zero.mp e1 with h1 | h1
  · exact h1
  · exact absurd h1 hXpos.ne'

/-- **Strict convexity of the two-zone surrogate** (Prop S4.5): for `A, B > 0`,
`T(r) = A/r² + Br²` is strictly convex on `(0, ∞)`, since `T'' = 6A/r⁴ + 2B > 0`. -/
theorem tube_strictConvex {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun r : ℝ => A / r ^ 2 + B * r ^ 2) := by
  have hz := strictConvexOn_zpow (m := -2) (by decide) (by decide)
  have hq : ConvexOn ℝ Set.univ (fun r : ℝ => r ^ 2) := Even.convexOn_pow ⟨1, rfl⟩
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have h1 := hz.2 hx hy hxy ha hb hab
  have h2 := hq.2 (Set.mem_univ x) (Set.mem_univ y) ha.le hb.le hab
  simp only [smul_eq_mul, zpow_neg, zpow_ofNat] at h1 h2 ⊢
  have e : ∀ r : ℝ, A / r ^ 2 = A * (r ^ 2)⁻¹ := fun r => div_eq_mul_inv _ _
  rw [e, e, e]
  nlinarith [mul_lt_mul_of_pos_left h1 hA, mul_le_mul_of_nonneg_left h2 hB.le]

end QEG.PaperIV.TraceShearN
