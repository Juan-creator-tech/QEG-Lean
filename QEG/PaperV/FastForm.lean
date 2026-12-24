module

public import QEG.PaperV.FastRealization

/-!
# Paper V: form bounds of the multiplication operators of the fast block, measured from the zero point

The relative bounds of `FastRealization` carry the zero-point energy of the oscillators, which grows with the trace
mass. Measured from the zero point, mode by mode, the bounds are uniform. Abstract realization (`FormRealization`):

* `mul f` is the multiplication by `f`, linear in `f`;
* `wcs` (weighted Cauchy–Schwarz, definition of a multiplication operator on `L²`): `|f| ≤ g` pointwise gives
  `|⟨φ, fχ⟩| ≤ √⟨φ, gφ⟩ √⟨χ, gχ⟩` (`|∫ f φχ| ≤ ∫ g|φ||χ| ≤ (∫ g φ²)^{1/2} (∫ g χ²)^{1/2}`);
* `Ysq_form`: `⟨ψ, Ysq ψ⟩ ≤ c_Y ⟨ψ, (H₀ − e₀)ψ⟩ + s_Y ‖ψ‖²` with `c_Y = 2/ω_min²`, `s_Y = Σ_j 1/ω_j`
  (harmonic oscillator, mode by mode: `½ω_j²q_j² ≤ H_j = ½p_j² + ½ω_j²q_j²` and `H_j ≥ ω_j/2`, so
  `q_j² ≤ (2/ω_j²)(H_j − ω_j/2) + 1/ω_j`; cited). For the fast block every frequency is at least
  `√(1 + μ) ≥ 0.86`, so `c_Y ≤ 2/0.86²` and `s_Y ≤ 48/0.86` for every mass of the flow domain.

Derived (`form_dom`): for `H = H₀ + V`, `V = mul V0` with `V0 ≥ 0`, and a ground energy `e₀ ≤ E ≤ e₀ + δE`, every
multiplication by `f` with `|f| ≤ α Ysq + β V0` obeys the form bound
`|⟨φ, fχ⟩| ≤ √(a h(φ) + b‖φ‖²) √(a h(χ) + b‖χ‖²)`, `h(ψ) = ⟨ψ, (H − E)ψ⟩`, `a = αc_Y + β`, `b = a δE + α s_Y`.
-/

@[expose] public section

namespace QEG.PaperV.FastRealization

open RealInnerProductSpace QEG.PaperV.GroundPerturbation

/-- **The form realization of the fast block.** -/
structure FormRealization (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  mul : ((Fin 8 → Fin 6 → ℝ) → ℝ) → E →ₗ[ℝ] E
  mul_add : ∀ f g, mul (f + g) = mul f + mul g
  mul_smul : ∀ (c : ℝ) f, mul (c • f) = c • mul f
  wcs : ∀ f g φ χ, (∀ y, |f y| ≤ g y) → |⟪φ, mul f χ⟫| ≤ √⟪φ, mul g φ⟫ * √⟪χ, mul g χ⟫
  H₀ : E →ₗ[ℝ] E
  e₀ : ℝ
  cY : ℝ
  sY : ℝ
  hcY : 0 ≤ cY
  hsY : 0 ≤ sY
  Ysq_form : ∀ ψ, ⟪ψ, mul Ysq ψ⟫ ≤ cY * ⟪ψ, H₀ ψ - e₀ • ψ⟫ + sY * ‖ψ‖ ^ 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : FormRealization E)

/-- a nonnegative multiplication has a nonnegative form (from `wcs` with `f = g`) -/
theorem FormRealization.form_nonneg {g : (Fin 8 → Fin 6 → ℝ) → ℝ} (hg : ∀ y, 0 ≤ g y) (ψ : E) :
    0 ≤ ⟪ψ, R.mul g ψ⟫ := by
  have h := R.wcs g g ψ ψ (fun y => by rw [abs_of_nonneg (hg y)])
  by_contra hc
  push_neg at hc
  rw [Real.sqrt_eq_zero'.2 hc.le, zero_mul] at h
  linarith [abs_pos.2 hc.ne]

/-- the form of a combination of multiplications -/
theorem FormRealization.form_comb (α β : ℝ) (f g : (Fin 8 → Fin 6 → ℝ) → ℝ) (ψ : E) :
    ⟪ψ, R.mul (α • f + β • g) ψ⟫ = α * ⟪ψ, R.mul f ψ⟫ + β * ⟪ψ, R.mul g ψ⟫ := by
  rw [R.mul_add, R.mul_smul, R.mul_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    inner_add_right, inner_smul_right, inner_smul_right]

/-- `H₀ − e₀` is nonnegative for a gapped ground state -/
theorem gapped_shift_nonneg {H₀ : E →ₗ[ℝ] E} {Ω₀ : E} {e₀ Δ : ℝ} (G : Gapped H₀ Ω₀ e₀ Δ) (hΔ : 0 ≤ Δ) (ψ : E) :
    0 ≤ ⟪ψ, H₀ ψ - e₀ • ψ⟫ := by
  set c := ⟪Ω₀, ψ⟫
  set φ := ψ - c • Ω₀
  have hφ : ⟪φ, Ω₀⟫ = 0 := decomp G ψ
  have hψ : ψ = c • Ω₀ + φ := by simp [φ]
  have hs := form_split G c φ hφ
  have hg := G.gap φ hφ
  have hφ' : ⟪Ω₀, φ⟫ = 0 := by rw [real_inner_comm]; exact hφ
  have hn : ‖ψ‖ ^ 2 = c ^ 2 + ‖φ‖ ^ 2 := by
    rw [hψ, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, G.unit, hφ, hφ']
    ring
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
  rw [← hψ] at hs
  have := mul_nonneg hΔ (sq_nonneg ‖φ‖)
  nlinarith

/-- **Form bound of a dominated multiplication, measured from the ground energy.** -/
theorem FormRealization.form_dom {Ω₀ : E} {Δ : ℝ} (G : Gapped R.H₀ Ω₀ R.e₀ Δ) (hΔ : 0 ≤ Δ)
    {V0 : (Fin 8 → Fin 6 → ℝ) → ℝ} (hV0 : ∀ y, 0 ≤ V0 y) {Eg δE : ℝ} (hδ0 : R.e₀ ≤ Eg)
    (hδE : Eg - R.e₀ ≤ δE) (f : (Fin 8 → Fin 6 → ℝ) → ℝ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hf : ∀ y, |f y| ≤ α * Ysq y + β * V0 y) (φ χ : E) :
    |⟪φ, R.mul f χ⟫| ≤
      √((α * R.cY + β) * ⟪φ, (R.H₀ + R.mul V0) φ - Eg • φ⟫ + ((α * R.cY + β) * δE + α * R.sY) * ‖φ‖ ^ 2) *
      √((α * R.cY + β) * ⟪χ, (R.H₀ + R.mul V0) χ - Eg • χ⟫ + ((α * R.cY + β) * δE + α * R.sY) * ‖χ‖ ^ 2) := by
  set g := α • Ysq + β • V0
  have hfg : ∀ y, |f y| ≤ g y := fun y => by simpa [g] using hf y
  have key : ∀ ψ : E, ⟪ψ, R.mul g ψ⟫ ≤
      (α * R.cY + β) * ⟪ψ, (R.H₀ + R.mul V0) ψ - Eg • ψ⟫ + ((α * R.cY + β) * δE + α * R.sY) * ‖ψ‖ ^ 2 := by
    intro ψ
    rw [R.form_comb]
    have hY := R.Ysq_form ψ
    have h0 := gapped_shift_nonneg G hΔ ψ
    have hV := R.form_nonneg hV0 ψ
    have e : ⟪ψ, (R.H₀ + R.mul V0) ψ - Eg • ψ⟫ =
        ⟪ψ, R.H₀ ψ - R.e₀ • ψ⟫ + ⟪ψ, R.mul V0 ψ⟫ - (Eg - R.e₀) * ‖ψ‖ ^ 2 := by
      simp only [LinearMap.add_apply, inner_sub_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    rw [e]
    have hn := sq_nonneg ‖ψ‖
    have hcY := R.hcY
    have hd : (Eg - R.e₀) * ‖ψ‖ ^ 2 ≤ δE * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_right hδE hn
    have hd0 : 0 ≤ (Eg - R.e₀) * ‖ψ‖ ^ 2 := mul_nonneg (by linarith) hn
    nlinarith [mul_le_mul_of_nonneg_left hY hα, mul_nonneg hα hcY, mul_nonneg (mul_nonneg hα hcY) h0,
      mul_nonneg hβ hV, mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ α * R.cY + β),
      mul_nonneg (mul_nonneg hα hcY) hd0, mul_nonneg hβ hd0]
  exact (R.wcs f g φ χ hfg).trans
    (mul_le_mul (Real.sqrt_le_sqrt (key φ)) (Real.sqrt_le_sqrt (key χ)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Asymmetric form bound of the quartic**: `|⟨φ, Vχ⟩| ≤ √(h(φ) + δE‖φ‖²) √⟨χ, Vχ⟩`. -/
theorem FormRealization.form_V {Ω₀ : E} {Δ : ℝ} (G : Gapped R.H₀ Ω₀ R.e₀ Δ) (hΔ : 0 ≤ Δ)
    {V0 : (Fin 8 → Fin 6 → ℝ) → ℝ} (hV0 : ∀ y, 0 ≤ V0 y) {Eg δE : ℝ} (hδ0 : R.e₀ ≤ Eg)
    (hδE : Eg - R.e₀ ≤ δE) (φ χ : E) :
    |⟪φ, R.mul V0 χ⟫| ≤ √(1 * ⟪φ, (R.H₀ + R.mul V0) φ - Eg • φ⟫ + δE * ‖φ‖ ^ 2) * √⟪χ, R.mul V0 χ⟫ := by
  have h := R.wcs V0 V0 φ χ (fun y => by rw [abs_of_nonneg (hV0 y)])
  refine h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have h0 := gapped_shift_nonneg G hΔ φ
  have e : ⟪φ, (R.H₀ + R.mul V0) φ - Eg • φ⟫ =
      ⟪φ, R.H₀ φ - R.e₀ • φ⟫ + ⟪φ, R.mul V0 φ⟫ - (Eg - R.e₀) * ‖φ‖ ^ 2 := by
    simp only [LinearMap.add_apply, inner_sub_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  rw [e]
  have := mul_le_mul_of_nonneg_right hδE (sq_nonneg ‖φ‖)
  linarith

end QEG.PaperV.FastRealization
