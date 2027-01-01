module

public import Mathlib

/-!
# Uniform retained–fast Hessian bound (Paper V, Supplement, Prop. S3.7)

On the Haar pair with retained `u = q₊` and fast `v = q₋`, the two-cell quartic is
`(ν λ/4)[(½(u+v)ᵀC(u+v))² + (½(u−v)ᵀC(u−v))²]` with `C = diag(3, κ_V, …, κ_V)` (weights `0 < Cᵢ ≤ C_* = max{3, κ_V}`).

* `quartic_line`: along `v = t w` it is `(νλ/4)[a²/2 + t²(a c + 2b²) + t⁴c²/2]`, `a = uᵀCu`, `b = uᵀCw`,
  `c = wᵀCw`: no term linear in `t`, so the retained–fast off-diagonal Hessian vanishes at `q₋ = 0`, and the
  fast–fast Hessian shift is `(νλ/2)(a c + 2b²)`;
* `shift_bound`: for `|u|² ≤ R²`, `(νλ/2)(ac + 2b²) ≤ (3/2)νλC_*²R²|w|²` (Cauchy–Schwarz `b² ≤ ac`);
* `eta_hess`: divided by the fast floor `f ≥ 1 − νb₋ > 0`, `η_{2,Hess} ≤ 3νλC_*²R²/(2(1 − νb₋))`
  (eq. `qeguvmixingmapbound`).
-/

@[expose] public section

namespace QEG.PaperVN.MixingHess

variable {n : Type*} [Fintype n]

/-- The weighted form `xᵀCy`. -/
def form (C : n → ℝ) (x y : n → ℝ) : ℝ := ∑ i, C i * x i * y i

/-- The two-cell quartic. -/
noncomputable def quartic (ν lam : ℝ) (C u v : n → ℝ) : ℝ :=
  ν * lam / 4 * ((form C (u + v) (u + v) / 2) ^ 2 + (form C (u - v) (u - v) / 2) ^ 2)

theorem form_add (C x y z : n → ℝ) : form C (x + y) z = form C x z + form C y z := by
  simp only [form, Pi.add_apply, ← Finset.sum_add_distrib]; congr 1; funext i; ring

theorem form_comm (C x y : n → ℝ) : form C x y = form C y x := by
  simp only [form]; congr 1; funext i; ring

theorem form_smul (C x y : n → ℝ) (t : ℝ) : form C x (t • y) = t * form C x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr 1; funext i; ring

/-- **The quartic along a fast line**: no linear term. -/
theorem quartic_line (ν lam t : ℝ) (C u w : n → ℝ) :
    quartic ν lam C u (t • w) = ν * lam / 4 * (form C u u ^ 2 / 2 +
      t ^ 2 * (form C u u * form C w w + 2 * form C u w ^ 2) + t ^ 4 * form C w w ^ 2 / 2) := by
  have gen : ∀ s : ℝ, form C (u + s • w) (u + s • w) =
      form C u u + 2 * s * form C u w + s ^ 2 * form C w w := by
    intro s
    simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; funext i; ring
  have hp := gen t
  have hm : form C (u - t • w) (u - t • w) = form C u u - 2 * t * form C u w + t ^ 2 * form C w w := by
    rw [show u - t • w = u + (-t) • w by rw [neg_smul, sub_eq_add_neg], gen]; ring
  unfold quartic; rw [hp, hm]; ring

theorem cauchy_schwarz {C : n → ℝ} (hC : ∀ i, 0 ≤ C i) (u w : n → ℝ) :
    form C u w ^ 2 ≤ form C u u * form C w w := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (C i) * u i)
    (fun i => Real.sqrt (C i) * w i)
  have e : ∀ i, Real.sqrt (C i) ^ 2 = C i := fun i => Real.sq_sqrt (hC i)
  unfold form
  convert h using 2 <;> [skip; (congr 1; funext i; rw [mul_pow, e]; ring);
    (congr 1; funext i; rw [mul_pow, e]; ring)]
  congr 1; funext i; rw [show Real.sqrt (C i) * u i * (Real.sqrt (C i) * w i) =
    Real.sqrt (C i) ^ 2 * u i * w i by ring, e]

theorem form_le {C : n → ℝ} {Cs : ℝ} (hC : ∀ i, 0 ≤ C i) (hCs : ∀ i, C i ≤ Cs) (x : n → ℝ) :
    0 ≤ form C x x ∧ form C x x ≤ Cs * ∑ i, x i ^ 2 := by
  unfold form
  refine ⟨Finset.sum_nonneg fun i _ => by have := hC i; nlinarith [sq_nonneg (x i)], ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith [hCs i, sq_nonneg (x i)]

/-- **The fast–fast Hessian shift bound**: `(νλ/2)(ac + 2b²) ≤ (3/2)νλC_*²R²|w|²`. -/
theorem shift_bound {ν lam Cs R : ℝ} (hν : 0 ≤ ν) (hl : 0 ≤ lam) (hCs0 : 0 ≤ Cs) {C : n → ℝ}
    (hC : ∀ i, 0 ≤ C i) (hCs : ∀ i, C i ≤ Cs) (u w : n → ℝ) (hu : ∑ i, u i ^ 2 ≤ R ^ 2) :
    ν * lam / 2 * (form C u u * form C w w + 2 * form C u w ^ 2) ≤
      3 / 2 * ν * lam * Cs ^ 2 * R ^ 2 * ∑ i, w i ^ 2 := by
  obtain ⟨ha0, ha⟩ := form_le hC hCs u
  obtain ⟨hc0, hc⟩ := form_le hC hCs w
  have hb := cauchy_schwarz hC u w
  have ha' : form C u u ≤ Cs * R ^ 2 := le_trans ha (mul_le_mul_of_nonneg_left hu hCs0)
  have hac : form C u u * form C w w ≤ Cs * R ^ 2 * (Cs * ∑ i, w i ^ 2) :=
    mul_le_mul ha' hc hc0 (by positivity)
  have h3 : form C u u * form C w w + 2 * form C u w ^ 2 ≤ 3 * (Cs ^ 2 * R ^ 2 * ∑ i, w i ^ 2) := by
    nlinarith
  have hk : 0 ≤ ν * lam / 2 := by positivity
  calc ν * lam / 2 * (form C u u * form C w w + 2 * form C u w ^ 2)
      ≤ ν * lam / 2 * (3 * (Cs ^ 2 * R ^ 2 * ∑ i, w i ^ 2)) := mul_le_mul_of_nonneg_left h3 hk
    _ = _ := by ring

/-- **Prop. S3.7** (eq. `qeguvmixingmapbound`): a fast–fast Hessian shift of norm `N ≤ (3/2)νλC_*²R²` over the fast
floor `f ≥ 1 − νb₋ > 0` (row S 1832) gives `η = N/f ≤ 3νλC_*²R²/(2(1 − νb₋))`. -/
theorem eta_hess {N f ν lam Cs R bm : ℝ} (hN0 : 0 ≤ N) (hN : N ≤ 3 / 2 * ν * lam * Cs ^ 2 * R ^ 2)
    (hfl : 1 - ν * bm ≤ f) (hpos : 0 < 1 - ν * bm) :
    N / f ≤ 3 * ν * lam * Cs ^ 2 * R ^ 2 / (2 * (1 - ν * bm)) := by
  have hf : 0 < f := lt_of_lt_of_le hpos hfl
  calc N / f ≤ N / (1 - ν * bm) := div_le_div_of_nonneg_left hN0 hpos hfl
    _ ≤ (3 / 2 * ν * lam * Cs ^ 2 * R ^ 2) / (1 - ν * bm) := div_le_div_of_nonneg_right hN hpos.le
    _ = _ := by field_simp

end QEG.PaperVN.MixingHess
