module

public import Mathlib

/-!
# The gap of the dressed fast operator (Lemma S-dressed (b))

CJP supplement, Lemma S-dressed (b). In the ground-state representation of `H_f'` a fast state `y`
orthogonal to `ψ₀` is `y = h ψ₀`, with `⟨y, (H_f' - E₀) y⟩ = ½ ∫ |∇h|² ψ₀²` and `|y|² = Var(h)` in the
measure `ψ₀²`. By (a), `ψ₀ = e^{-φ}` with `φ = ½ yᵀWy + v`, `v` convex, so `∇²φ = W + ∇²v ≥ W ≥ Δ_f`.
The Brascamp–Lieb inequality (cited) gives `Var(h) ≤ ∫ ∇h·(2∇²φ)⁻¹∇h ψ₀²`, and the matrix bound
`⟨w, A⁻¹w⟩ ≤ |w|²/Δ` for `A ≥ Δ` (`inv_quad_le`) turns it into the Poincaré inequality
`Var(h) ≤ (1/(2Δ_f)) ∫ |∇h|² ψ₀²` (`poincare_from_bl`), that is `H_f' - E₀ ≥ Δ_f` on the complement of
`ψ₀` (`fast_gap`).
-/

@[expose] public section

namespace QEG.N.Gravity.FastGapBL

open Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `A ≥ Δ` in forms (`Δ > 0`) then `⟨w, A⁻¹ w⟩ ≤ |w|²/Δ`. -/
theorem inv_quad_le (A : Matrix n n ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hA : ∀ v : n → ℝ, Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) (w : n → ℝ) :
    w ⬝ᵥ (A⁻¹ *ᵥ w) ≤ (w ⬝ᵥ w) / Δ := by
  have hinj : Function.Injective A.mulVec := by
    intro a b hab
    have hz : A *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    have := hA (a - b)
    rw [hz, dotProduct_zero] at this
    have h0 : (a - b) ⬝ᵥ (a - b) = 0 := le_antisymm (by nlinarith) (by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)
  have hU : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
    ((Matrix.mulVec_injective_iff_isUnit).mp hinj)
  set v := A⁻¹ *ᵥ w
  have hAv : A *ᵥ v = w := by simp [v, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hU]
  have h1 := hA v
  rw [hAv] at h1
  -- `w ⬝ v = v ⬝ w ≤ |v||w|`; combine with `Δ|v|² ≤ v⬝w`
  have hcs : (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ v) * (w ⬝ᵥ w) := by
    have := real_inner_mul_inner_self_le (WithLp.toLp 2 v : EuclideanSpace ℝ n) (WithLp.toLp 2 w)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp, star_trivial] at this
    rw [sq]; simpa [dotProduct_comm] using this
  have hvv : 0 ≤ v ⬝ᵥ v := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hww : 0 ≤ w ⬝ᵥ w := by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [dotProduct_comm] 
  rw [le_div_iff₀ hΔ]
  -- (v⬝w) Δ ≤ w⬝w:  Δ (v⬝w)² ≤ Δ (v⬝v)(w⬝w) ≤ (v⬝w)(w⬝w)
  have hvw0 : 0 ≤ v ⬝ᵥ w := le_trans (mul_nonneg hΔ.le hvv) h1
  rcases hvw0.eq_or_lt with h | h
  · rw [← h]; nlinarith
  · have : Δ * (v ⬝ᵥ w) ^ 2 ≤ (v ⬝ᵥ w) * (w ⬝ᵥ w) := by nlinarith
    nlinarith

/-- **Poincaré inequality from Brascamp–Lieb.** -/
theorem poincare_from_bl {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → n → ℝ)
    (A : Ω → Matrix n n ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hA : ∀ ω v, Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A ω *ᵥ v)) (Var : ℝ)
    (hBL : Var ≤ ∫ ω, g ω ⬝ᵥ ((2 • A ω)⁻¹ *ᵥ g ω) ∂μ)
    (hi1 : Integrable (fun ω => g ω ⬝ᵥ ((2 • A ω)⁻¹ *ᵥ g ω)) μ)
    (hi2 : Integrable (fun ω => g ω ⬝ᵥ g ω) μ) :
    Var ≤ 1 / (2 * Δ) * ∫ ω, g ω ⬝ᵥ g ω ∂μ := by
  have hpt : ∀ ω, g ω ⬝ᵥ ((2 • A ω)⁻¹ *ᵥ g ω) ≤ 1 / (2 * Δ) * (g ω ⬝ᵥ g ω) := fun ω => by
    have := inv_quad_le (2 • A ω) (by positivity : 0 < 2 * Δ) (fun v => by
      rw [Matrix.smul_mulVec, dotProduct_smul, nsmul_eq_mul]; push_cast; nlinarith [hA ω v]) (g ω)
    rw [div_eq_mul_one_div, mul_comm] at this; exact this
  calc Var ≤ ∫ ω, g ω ⬝ᵥ ((2 • A ω)⁻¹ *ᵥ g ω) ∂μ := hBL
    _ ≤ ∫ ω, 1 / (2 * Δ) * (g ω ⬝ᵥ g ω) ∂μ := integral_mono hi1 (hi2.const_mul _) hpt
    _ = 1 / (2 * Δ) * ∫ ω, g ω ⬝ᵥ g ω ∂μ := integral_const_mul _ _

/-- The Hessian `W + ∇²v` with `W ≥ Δ` and `∇²v ≥ 0` (convexity of `v`) is at least `Δ`. -/
theorem hessian_lower (W V : Matrix n n ℝ) {Δ : ℝ} (hW : ∀ v, Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (W *ᵥ v))
    (hV : ∀ v, 0 ≤ v ⬝ᵥ (V *ᵥ v)) (v : n → ℝ) : Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((W + V) *ᵥ v) := by
  rw [Matrix.add_mulVec, dotProduct_add]; linarith [hW v, hV v]

/-- **Gap of the dressed fast operator.** In the ground-state representation every fast state `y`
in the complement `R` of `ψ₀` is `h_y ψ₀`, with gradient field `g_y = ∇h_y`, in the fixed measure
`μ = ψ₀²`; the Hessian of `φ = -log ψ₀` is `W + ∇²v` with `W ≥ Δ_f` and `∇²v ≥ 0` (convexity of `v`,
Lemma S-dressed (a)). The Brascamp–Lieb inequality for `μ` (cited) bounds `|y|² = Var_μ(h_y)`, and
`⟨y, H_f' y⟩ ≥ (E₀ + Δ_f) |y|²` follows. -/
theorem fast_gap {E : Type*} [AddCommGroup E] [Module ℝ E] (Hp Nf : LinearMap.BilinForm ℝ E)
    (R : Set E) (E₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : E → Ω → n → ℝ) (W : Matrix n n ℝ) (hW : ∀ v, Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (W *ᵥ v))
    (Hv : Ω → Matrix n n ℝ) (hHv : ∀ ω v, 0 ≤ v ⬝ᵥ (Hv ω *ᵥ v))
    (hdir : ∀ y ∈ R, Hp y y - E₀ * Nf y y = 1 / 2 * ∫ ω, g y ω ⬝ᵥ g y ω ∂μ)
    (hBL : ∀ y ∈ R, Nf y y ≤ ∫ ω, g y ω ⬝ᵥ ((2 • (W + Hv ω))⁻¹ *ᵥ g y ω) ∂μ)
    (hi1 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ ((2 • (W + Hv ω))⁻¹ *ᵥ g y ω)) μ)
    (hi2 : ∀ y, Integrable (fun ω => g y ω ⬝ᵥ g y ω) μ) :
    ∀ y ∈ R, Δ * Nf y y ≤ Hp y y - E₀ * Nf y y := by
  intro y hy
  have := poincare_from_bl μ (g y) (fun ω => W + Hv ω) hΔ
    (fun ω v => hessian_lower W (Hv ω) hW (hHv ω) v) (Nf y y) (hBL y hy) (hi1 y) (hi2 y)
  rw [hdir y hy]
  have hpos : 0 < 2 * Δ := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos] at this
  nlinarith

/-- A diagonal frequency matrix with frequencies at least `Δ` is at least `Δ`. -/
theorem diag_lower (w : n → ℝ) {Δ : ℝ} (hw : ∀ i, Δ ≤ w i) (v : n → ℝ) :
    Δ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Matrix.diagonal w *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hw i, mul_self_nonneg (v i)]

end QEG.N.Gravity.FastGapBL
