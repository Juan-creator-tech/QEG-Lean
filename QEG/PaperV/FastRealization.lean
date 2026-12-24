module

public import QEG.PaperV.GroundPerturbation

/-!
# Paper V: the Schrödinger realization of the fast block and the relative bounds of its multiplication operators

The fast block acts on functions of the 48 fast components `y`. Its quadratic part `H₀` is a sum of harmonic
oscillators; the quartic `V`, the derivatives `A = H′`, `B = H″` of the cell quartic and the mass operator `N` act as
multiplication by functions of `y`. Abstract realization (`Realization`):

* `mul f` is the multiplication by `f`, linear in `f`, and monotone in norm: `|f| ≤ g` pointwise gives
  `‖mul f ψ‖ ≤ ‖mul g ψ‖` (definition of a multiplication operator);
* `osc`: `ω_min²‖Ysq ψ‖ ≤ 2‖H₀ψ‖ + b₀‖ψ‖` (harmonic oscillator: `(p² + ω²q²)² ≥ ω⁴q⁴ − 2ω²` from `[q, p] = i`, and the
  cross terms of commuting positive oscillators are positive; cited);
* `ims`: `2⟨H₀ψ, Vψ⟩ ≥ −k ⟨ψ, Ysq ψ⟩` (integration by parts, `2Re⟨−½Δψ, Vψ⟩ = ∫V|∇ψ|² − ½∫(ΔV)|ψ|²`, with the
  harmonic potential and `V` nonnegative and `ΔV ≤ 2k Ysq`; cited).

Derived: `‖H₀ψ‖` and `‖Vψ‖` are bounded by `‖(H₀ + V)ψ‖ + c‖ψ‖` (`H0_rel`, `V_rel`), and then every multiplication by a
function dominated by `α Ysq + β V0` is relatively bounded (`mul_rel`).
-/

@[expose] public section

namespace QEG.PaperV.FastRealization

open RealInnerProductSpace

/-- the squared norm of the fast components -/
def Ysq (y : Fin 8 → Fin 6 → ℝ) : ℝ := ∑ c, ∑ i, y c i ^ 2

theorem Ysq_nonneg (y : Fin 8 → Fin 6 → ℝ) : 0 ≤ Ysq y := by unfold Ysq; positivity

/-- **The Schrödinger realization of the fast block.** -/
structure Realization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  mul : ((Fin 8 → Fin 6 → ℝ) → ℝ) → E →ₗ[ℝ] E
  mul_add : ∀ f g, mul (f + g) = mul f + mul g
  mul_smul : ∀ (c : ℝ) f, mul (c • f) = c • mul f
  mono : ∀ f g ψ, (∀ y, |f y| ≤ g y) → ‖mul f ψ‖ ≤ ‖mul g ψ‖
  H₀ : E →ₗ[ℝ] E
  V0 : (Fin 8 → Fin 6 → ℝ) → ℝ
  ω2 : ℝ
  hω2 : 0 < ω2
  b₀ : ℝ
  hb₀ : 0 ≤ b₀
  osc : ∀ ψ, ω2 * ‖mul Ysq ψ‖ ≤ 2 * ‖H₀ ψ‖ + b₀ * ‖ψ‖
  k : ℝ
  hk : 0 ≤ k
  ims : ∀ ψ, -(k * ⟪ψ, mul Ysq ψ⟫) ≤ 2 * ⟪H₀ ψ, mul V0 ψ⟫

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Realization E)

/-- the full block `H = H₀ + V` -/
def Realization.H : E →ₗ[ℝ] E := R.H₀ + R.mul R.V0

/-- the constant of the relative bounds -/
noncomputable def Realization.cst : ℝ := R.k * (2 / R.ω2) + Real.sqrt (R.k * (R.b₀ / R.ω2))

theorem Realization.cst_nonneg : 0 ≤ R.cst := by
  unfold Realization.cst
  have := R.hω2; have := R.hk; have := R.hb₀
  positivity

/-- `‖Ysq ψ‖ ≤ (2/ω²)‖H₀ψ‖ + (b₀/ω²)‖ψ‖` -/
theorem Realization.Ysq_le (ψ : E) : ‖R.mul Ysq ψ‖ ≤ 2 / R.ω2 * ‖R.H₀ ψ‖ + R.b₀ / R.ω2 * ‖ψ‖ := by
  have h := R.osc ψ
  have hω := R.hω2
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hω]
  linarith

/-- the expansion of `‖Hψ‖²` and its lower bound -/
theorem Realization.H_sq_ge (ψ : E) :
    ‖R.H₀ ψ‖ ^ 2 + ‖R.mul R.V0 ψ‖ ^ 2 - R.k * (‖ψ‖ * (2 / R.ω2 * ‖R.H₀ ψ‖ + R.b₀ / R.ω2 * ‖ψ‖)) ≤
      ‖R.H ψ‖ ^ 2 := by
  have e : ‖R.H ψ‖ ^ 2 = ‖R.H₀ ψ‖ ^ 2 + ‖R.mul R.V0 ψ‖ ^ 2 + 2 * ⟪R.H₀ ψ, R.mul R.V0 ψ⟫ := by
    simp only [Realization.H, LinearMap.add_apply]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_comm (R.mul R.V0 ψ) (R.H₀ ψ)]
    ring
  have hi := R.ims ψ
  have hcs : ⟪ψ, R.mul Ysq ψ⟫ ≤ ‖ψ‖ * (2 / R.ω2 * ‖R.H₀ ψ‖ + R.b₀ / R.ω2 * ‖ψ‖) :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (R.Ysq_le ψ) (norm_nonneg _))
  have := mul_le_mul_of_nonneg_left hcs R.hk
  linarith

/-- **`H₀` is bounded relative to `H`**: `‖H₀ψ‖ ≤ ‖Hψ‖ + c‖ψ‖`. -/
theorem Realization.H0_rel (ψ : E) : ‖R.H₀ ψ‖ ≤ ‖R.H ψ‖ + R.cst * ‖ψ‖ := by
  have h := R.H_sq_ge ψ
  set X := ‖R.H₀ ψ‖
  set Z := ‖R.H ψ‖
  set n := ‖ψ‖
  have hX := norm_nonneg (R.H₀ ψ)
  have hZ := norm_nonneg (R.H ψ)
  have hn := norm_nonneg ψ
  have hω := R.hω2
  set a := R.k * (2 / R.ω2)
  set b := R.k * (R.b₀ / R.ω2)
  have ha : 0 ≤ a := by have := R.hk; positivity
  have hb : 0 ≤ b := by have := R.hk; have := R.hb₀; positivity
  have hq : X ^ 2 ≤ Z ^ 2 + a * n * X + b * n ^ 2 := by
    have hV := sq_nonneg ‖R.mul R.V0 ψ‖
    have : R.k * (n * (2 / R.ω2 * X + R.b₀ / R.ω2 * n)) = a * n * X + b * n ^ 2 := by ring
    linarith
  -- `X ≤ Z + (a + √b) n`
  have hs : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  have hsb := Real.sqrt_nonneg b
  show X ≤ Z + (a + Real.sqrt b) * n
  by_contra hcon
  push_neg at hcon
  have h1 : (Z + (a + Real.sqrt b) * n) ^ 2 < X ^ 2 := by
    have : 0 ≤ Z + (a + Real.sqrt b) * n := by positivity
    nlinarith
  nlinarith [mul_nonneg ha hn, mul_nonneg hsb hn, mul_nonneg (mul_nonneg ha hn) hZ,
    mul_nonneg (mul_nonneg hsb hn) hZ, mul_nonneg (mul_nonneg ha hn) (mul_nonneg hsb hn)]

/-- **`V` is bounded relative to `H`**: `‖Vψ‖ ≤ ‖Hψ‖ + c‖ψ‖`. -/
theorem Realization.V_rel (ψ : E) : ‖R.mul R.V0 ψ‖ ≤ ‖R.H ψ‖ + R.cst * ‖ψ‖ := by
  have h := R.H_sq_ge ψ
  have h0 := R.H0_rel ψ
  set X := ‖R.H₀ ψ‖
  set Y := ‖R.mul R.V0 ψ‖
  set Z := ‖R.H ψ‖
  set n := ‖ψ‖
  have hX := norm_nonneg (R.H₀ ψ)
  have hY := norm_nonneg (R.mul R.V0 ψ)
  have hZ := norm_nonneg (R.H ψ)
  have hn := norm_nonneg ψ
  have hc := R.cst_nonneg
  have hω := R.hω2
  set a := R.k * (2 / R.ω2)
  set b := R.k * (R.b₀ / R.ω2)
  have ha : 0 ≤ a := by have := R.hk; positivity
  have hb : 0 ≤ b := by have := R.hk; have := R.hb₀; positivity
  have hcst : R.cst = a + Real.sqrt b := rfl
  have hs : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb
  have hsb := Real.sqrt_nonneg b
  have hq : Y ^ 2 ≤ Z ^ 2 + a * n * X + b * n ^ 2 := by
    have : R.k * (n * (2 / R.ω2 * X + R.b₀ / R.ω2 * n)) = a * n * X + b * n ^ 2 := by ring
    nlinarith [sq_nonneg X]
  -- with `X ≤ Z + (a + √b) n`: `Y² ≤ Z² + a n Z + (a(a+√b) + b) n² ≤ (Z + (a+√b) n)²`
  have hq2 : Y ^ 2 ≤ (Z + R.cst * n) ^ 2 := by
    rw [hcst]
    have := mul_le_mul_of_nonneg_left h0 (mul_nonneg ha hn)
    rw [hcst] at this
    nlinarith [mul_nonneg ha hn, mul_nonneg hsb hn, mul_nonneg (mul_nonneg hsb hn) hZ,
      mul_nonneg (mul_nonneg ha hn) (mul_nonneg hsb hn)]
  exact (pow_le_pow_iff_left₀ hY (by positivity) (by norm_num)).1 hq2

/-- **Relative bound of a dominated multiplication operator**: if `|f| ≤ α Ysq + β V0` pointwise (`α, β ≥ 0`), then
`‖mul f ψ‖ ≤ (α(2/ω²) + β)‖Hψ‖ + (α((2/ω²)c + b₀/ω²) + βc)‖ψ‖`. -/
theorem Realization.mul_rel (hV0 : ∀ y, 0 ≤ R.V0 y) (f : (Fin 8 → Fin 6 → ℝ) → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf : ∀ y, |f y| ≤ α * Ysq y + β * R.V0 y) (ψ : E) :
    ‖R.mul f ψ‖ ≤ (α * (2 / R.ω2) + β) * ‖R.H ψ‖ +
      (α * (2 / R.ω2 * R.cst + R.b₀ / R.ω2) + β * R.cst) * ‖ψ‖ := by
  have hm := R.mono f (α • Ysq + β • R.V0) ψ (fun y => by simpa using hf y)
  rw [R.mul_add, R.mul_smul, R.mul_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply] at hm
  have t := hm.trans (norm_add_le _ _)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ] at t
  have h1 := R.Ysq_le ψ
  have h2 := R.H0_rel ψ
  have h3 := R.V_rel ψ
  have hω := R.hω2
  have hn := norm_nonneg ψ
  have hc := R.cst_nonneg
  have h12 : ‖R.mul Ysq ψ‖ ≤ 2 / R.ω2 * ‖R.H ψ‖ + (2 / R.ω2 * R.cst + R.b₀ / R.ω2) * ‖ψ‖ := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 / R.ω2)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h12 hα, mul_le_mul_of_nonneg_left h3 hβ]

end QEG.PaperV.FastRealization
