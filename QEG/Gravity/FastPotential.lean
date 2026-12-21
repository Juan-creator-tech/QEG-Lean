module

public import QEG.Gravity.CoeffDerived
public import QEG.PaperV.RunningVertex

/-!
# The quartic fast potential and its lower bound by `κ⁻ F₀`

CJP supplement, Lemma S-dressed (a) and (e). On each cell `c` the quartic potential is
`λ₁ τ_c⁴ + λ₂ τ_c² s_c² + λ₃ s_c⁴`, with the trace coordinate `τ_c = y_{c,0}` and
`s_c² = Σ_{i≥1} y_{c,i}²`. On the ray `(λ₁, λ₂, λ₃) = γ (9, 6, 1)` it is `γ D_c²`, with
`D_c = 3τ_c² + s_c²` (`quartic_ray`). If every coupling is at least `κ⁻/γ` times its ray value,
then `H₄ ≥ κ⁻ Σ_c D_c² ≥ κ⁻ F₀` (`quartic_lower`), the input `hH4` of `form_bound_e`; the harmonic
part `½ Σ ω² y²` with frequencies `ω ≥ Δ` gives the input `hVf` (`harmonic_lower`).
-/

@[expose] public section

namespace QEG.Gravity.FastPotential

open CoeffDerived

/-- `s_c² = Σ_{i≥1} y_{c,i}²`. -/
noncomputable def s2 (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : ℝ := ∑ i : Fin 6, if i = 0 then 0 else y c i ^ 2

/-- The quartic fast potential with couplings `l`. -/
noncomputable def H4 (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  ∑ c, (l 0 * y c 0 ^ 4 + l 1 * y c 0 ^ 2 * s2 y c + l 2 * s2 y c ^ 2)

theorem Dc_eq (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : Dc y c = 3 * y c 0 ^ 2 + s2 y c := by
  simp only [Dc, s2, cw, Fin.sum_univ_six]; norm_num; ring

/-- **On the ray the quartic potential is `γ Σ_c D_c²`.** -/
theorem quartic_ray (γ : ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H4 ![9 * γ, 6 * γ, γ] y = γ * ∑ c, Dc y c ^ 2 := by
  simp only [H4, Dc_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  simp; ring

theorem s2_nonneg (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) : 0 ≤ s2 y c :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- **Lower bound of the quartic potential**: couplings at least `κ⁻/γ` times their ray values give
`H₄ ≥ κ⁻ F₀`. -/
theorem quartic_lower (γ κm : ℝ) (hγ : 0 < γ) (hκm : 0 ≤ κm) (l : Fin 3 → ℝ)
    (h0 : κm / γ * (9 * γ) ≤ l 0) (h1 : κm / γ * (6 * γ) ≤ l 1) (h2 : κm / γ * γ ≤ l 2)
    (y : Fin 8 → Fin 6 → ℝ) : κm * F0 y ≤ H4 l y := by
  have hray : κm * ∑ c, Dc y c ^ 2 ≤ H4 l y := by
    rw [Finset.mul_sum]; simp only [H4]
    apply Finset.sum_le_sum; intro c _
    rw [Dc_eq]
    have hs := s2_nonneg y c
    have e0 : κm / γ * (9 * γ) = 9 * κm := by field_simp
    have e1 : κm / γ * (6 * γ) = 6 * κm := by field_simp
    have e2 : κm / γ * γ = κm := by field_simp
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have a0 : 0 ≤ y c 0 ^ 4 := by positivity
    have a1 : 0 ≤ y c 0 ^ 2 * s2 y c := by positivity
    have a2 : 0 ≤ s2 y c ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h0 a0, mul_le_mul_of_nonneg_right h1 a1,
      mul_le_mul_of_nonneg_right h2 a2]
  have hF : κm * F0 y ≤ κm * ∑ c, Dc y c ^ 2 := by
    unfold F0
    have : 0 ≤ ∑ c, Dc y c ^ 2 := Finset.sum_nonneg fun c _ => sq_nonneg _
    nlinarith
  linarith

/-- The harmonic fast potential `½ Σ ω² y²`. -/
noncomputable def Vharm (ω : Fin 8 → Fin 6 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  1 / 2 * ∑ c, ∑ i, ω c i ^ 2 * y c i ^ 2

/-- **Lower bound of the harmonic part**: frequencies at least `Δ` give `V ≥ (Δ²/2)|y|²`. -/
theorem harmonic_lower (Δ : ℝ) (hΔ : 0 ≤ Δ) (ω : Fin 8 → Fin 6 → ℝ) (hω : ∀ c i, Δ ≤ ω c i)
    (y : Fin 8 → Fin 6 → ℝ) : Δ ^ 2 / 2 * N y ≤ Vharm ω y := by
  simp only [Vharm, N, nc, Finset.mul_sum]
  apply Finset.sum_le_sum; intro c _
  apply Finset.sum_le_sum; intro i _
  have : Δ ^ 2 ≤ ω c i ^ 2 := pow_le_pow_left₀ hΔ (hω c i) 2
  nlinarith [sq_nonneg (y c i)]

/-- **The lower bound with the quartic read as `κ F₀` on the ray.** Couplings at least `κ⁻/γ` times
their ray values give `H₄ ≥ 4κ⁻F₀`; the bound `κ⁻ F₀ ≤ H₄` therefore holds both when the quartic of
step `n` is `H4 λ` (ray value `γ Σ_c D_c²`) and when it is `¼ H4 λ` (ray value `γ F₀`). -/
theorem quartic_lower_strong (γ κm : ℝ) (hγ : 0 < γ) (hκm : 0 ≤ κm) (l : Fin 3 → ℝ)
    (h0 : κm / γ * (9 * γ) ≤ l 0) (h1 : κm / γ * (6 * γ) ≤ l 1) (h2 : κm / γ * γ ≤ l 2)
    (y : Fin 8 → Fin 6 → ℝ) : κm * F0 y ≤ 1 / 4 * H4 l y := by
  have hray : κm * ∑ c, Dc y c ^ 2 ≤ H4 l y := by
    rw [Finset.mul_sum]; simp only [H4]
    apply Finset.sum_le_sum; intro c _
    rw [Dc_eq]
    have hs := s2_nonneg y c
    have e0 : κm / γ * (9 * γ) = 9 * κm := by field_simp
    have e1 : κm / γ * (6 * γ) = 6 * κm := by field_simp
    have e2 : κm / γ * γ = κm := by field_simp
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have a0 : 0 ≤ y c 0 ^ 4 := by positivity
    have a1 : 0 ≤ y c 0 ^ 2 * s2 y c := by positivity
    have a2 : 0 ≤ s2 y c ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h0 a0, mul_le_mul_of_nonneg_right h1 a1,
      mul_le_mul_of_nonneg_right h2 a2]
  unfold F0; linarith

/-- The Hessian form of `A a⁴ + B a² s + C s²` along a direction, with `s = |Y|²`. -/
theorem hess_nonneg (A B C a da s ds e2 : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : B ^ 2 ≤ 24 * A * C) (hs : 0 ≤ s) (he : 0 ≤ e2) (hcs : ds ^ 2 ≤ 4 * s * e2) :
    0 ≤ 12 * A * a ^ 2 * da ^ 2 + 2 * B * s * da ^ 2 + 4 * B * a * da * ds + 2 * B * a ^ 2 * e2 +
      2 * C * ds ^ 2 + 4 * C * s * e2 := by
  set x := a * da
  -- (i) s da² + a² e2 ≥ |x ds|
  have h1 : |x * ds| ≤ s * da ^ 2 + a ^ 2 * e2 := by
    have hp : 0 ≤ s * da ^ 2 + a ^ 2 * e2 := by positivity
    have hsq : |x * ds| ^ 2 ≤ (s * da ^ 2 + a ^ 2 * e2) ^ 2 := by
      rw [sq_abs]
      have k1 : 0 ≤ x ^ 2 * (4 * s * e2 - ds ^ 2) := mul_nonneg (sq_nonneg x) (by linarith)
      have k2 : (s * da ^ 2 + a ^ 2 * e2) ^ 2 - 4 * s * e2 * x ^ 2 = (s * da ^ 2 - a ^ 2 * e2) ^ 2 := by
        simp only [x]; ring
      nlinarith [sq_nonneg (s * da ^ 2 - a ^ 2 * e2)]
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hp two_ne_zero).mp hsq
  -- (ii) 12A x² - 2B|x||ds| + 2C ds² ≥ 0
  have h2 : 0 ≤ 12 * A * x ^ 2 - 2 * B * |x * ds| + 2 * C * ds ^ 2 := by
    rw [abs_mul]
    have hx := sq_abs x; have hd := sq_abs ds
    rw [← hx, ← hd]
    set u := |x|; set v := |ds|
    have key : 12 * A * (12 * A * u ^ 2 - 2 * B * (u * v) + 2 * C * v ^ 2) =
        (12 * A * u - B * v) ^ 2 + (24 * A * C - B ^ 2) * v ^ 2 := by ring
    rcases hA.eq_or_lt with h0 | hpos
    · have hB0 : B = 0 := by
        have : B ^ 2 ≤ 0 := by rw [← h0] at hBC; linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm this (sq_nonneg B))
      rw [hB0]; nlinarith [sq_nonneg v]
    · have : 0 ≤ 12 * A * (12 * A * u ^ 2 - 2 * B * (u * v) + 2 * C * v ^ 2) := by
        rw [key]; nlinarith [sq_nonneg (12 * A * u - B * v), sq_nonneg v]
      exact (mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < 12 * A)).mp this
  have h3 : -(4 * B * |x * ds|) ≤ 4 * B * x * ds := by
    have := neg_abs_le (x * ds); nlinarith
  have hx2 : 12 * A * a ^ 2 * da ^ 2 = 12 * A * x ^ 2 := by simp only [x]; ring
  have hx3 : 4 * B * a * da * ds = 4 * B * x * ds := by simp only [x]; ring
  rw [hx2, hx3]
  nlinarith [mul_nonneg hB (abs_nonneg (x * ds)), mul_nonneg (mul_nonneg hC hs) he]

theorem quartic_poly_deriv (c0 c1 c2 c3 c4 : ℝ) :
    deriv (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4) =
      fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 := by
  funext t
  have h := ((((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
    ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)).add
    ((hasDerivAt_pow 4 t).const_mul c4)
  convert h.deriv using 1
  · rfl
  · simp; ring

theorem cubic_poly_deriv (d0 d1 d2 d3 : ℝ) :
    deriv (fun t : ℝ => d0 + d1 * t + d2 * t ^ 2 + d3 * t ^ 3) =
      fun t => d1 + 2 * d2 * t + 3 * d3 * t ^ 2 := by
  funext t
  have h := (((hasDerivAt_const t d0).add ((hasDerivAt_id t).const_mul d1)).add
    ((hasDerivAt_pow 2 t).const_mul d2)).add ((hasDerivAt_pow 3 t).const_mul d3)
  convert h.deriv using 1
  · rfl
  · simp; ring

/-- **Convexity along a line.** -/
theorem line_convex (A B C a da s ds e2 : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : B ^ 2 ≤ 24 * A * C) (he : 0 ≤ e2) (hcs : ds ^ 2 ≤ 4 * s * e2)
    (hst : ∀ t : ℝ, 0 ≤ s + t * ds + t ^ 2 * e2) :
    ConvexOn ℝ Set.univ (fun t : ℝ => A * (a + t * da) ^ 4 +
      B * (a + t * da) ^ 2 * (s + t * ds + t ^ 2 * e2) + C * (s + t * ds + t ^ 2 * e2) ^ 2) := by
  set c0 := A * a ^ 4 + B * a ^ 2 * s + C * s ^ 2
  set c1 := 4 * A * a ^ 3 * da + B * (2 * a * da * s + a ^ 2 * ds) + 2 * C * s * ds
  set c2 := 6 * A * a ^ 2 * da ^ 2 + B * (da ^ 2 * s + 2 * a * da * ds + a ^ 2 * e2) +
    C * (ds ^ 2 + 2 * s * e2)
  set c3 := 4 * A * a * da ^ 3 + B * (da ^ 2 * ds + 2 * a * da * e2) + 2 * C * ds * e2
  set c4 := A * da ^ 4 + B * da ^ 2 * e2 + C * e2 ^ 2
  have hf : (fun t : ℝ => A * (a + t * da) ^ 4 + B * (a + t * da) ^ 2 * (s + t * ds + t ^ 2 * e2) +
      C * (s + t * ds + t ^ 2 * e2) ^ 2) =
      fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 := by
    funext t; simp only [c0, c1, c2, c3, c4]; ring
  rw [hf]
  have d1 := quartic_poly_deriv c0 c1 c2 c3 c4
  have d2 := cubic_poly_deriv c1 (2 * c2) (3 * c3) (4 * c4)
  apply convexOn_univ_of_deriv2_nonneg
  · fun_prop
  · rw [d1]; fun_prop
  · intro t
    rw [Function.iterate_succ_apply', Function.iterate_one, d1]
    rw [show (fun t : ℝ => c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3) =
      (fun t : ℝ => c1 + (2 * c2) * t + (3 * c3) * t ^ 2 + (4 * c4) * t ^ 3) from rfl, d2]
    have hq := hess_nonneg A B C (a + t * da) da (s + t * ds + t ^ 2 * e2) (ds + 2 * t * e2) e2
      hA hB hC hBC (hst t) he (by nlinarith [hcs])
    simp only [c2, c3, c4]
    nlinarith [hq]

/-- Masking the trace coordinate. -/
def mask (z : Fin 6 → ℝ) (i : Fin 6) : ℝ := if i = 0 then 0 else z i

/-- The quartic of one cell, `A τ⁴ + B τ² s² + C s⁴`. -/
noncomputable def cellQ (A B C : ℝ) (z : Fin 6 → ℝ) : ℝ :=
  A * z 0 ^ 4 + B * z 0 ^ 2 * (∑ i, mask z i ^ 2) + C * (∑ i, mask z i ^ 2) ^ 2

theorem mask_add_smul (y d : Fin 6 → ℝ) (t : ℝ) (i : Fin 6) :
    mask (y + t • d) i = mask y i + t * mask d i := by
  simp only [mask, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- **Convexity of the quartic of a cell** when `B² ≤ 24AC`. -/
theorem cellQ_convex (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hBC : B ^ 2 ≤ 24 * A * C) : ConvexOn ℝ Set.univ (cellQ A B C) := by
  refine ⟨convex_univ, fun y _ x _ b a hb ha hab => ?_⟩
  -- the point `b • y + a • x = y + a • (x - y)`
  set d := x - y
  have hpt : b • y + a • x = y + a • d := by
    simp only [d]; rw [show b = 1 - a by linarith]; module
  set s := ∑ i, mask y i ^ 2
  set ds := 2 * ∑ i, mask y i * mask d i
  set e2 := ∑ i, mask d i ^ 2
  have hline : ∀ t : ℝ, cellQ A B C (y + t • d) = A * (y 0 + t * d 0) ^ 4 +
      B * (y 0 + t * d 0) ^ 2 * (s + t * ds + t ^ 2 * e2) + C * (s + t * ds + t ^ 2 * e2) ^ 2 := by
    intro t
    have hS : ∑ i, mask (y + t • d) i ^ 2 = s + t * ds + t ^ 2 * e2 := by
      simp only [mask_add_smul, s, ds, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    simp only [cellQ, hS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have he : 0 ≤ e2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ds ^ 2 ≤ 4 * s * e2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => mask y i) (fun i => mask d i)
    simp only [ds, s, e2]; nlinarith
  have hst : ∀ t : ℝ, 0 ≤ s + t * ds + t ^ 2 * e2 := by
    intro t
    have : s + t * ds + t ^ 2 * e2 = ∑ i, mask (y + t • d) i ^ 2 := by
      simp only [mask_add_smul, s, ds, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
  set g : ℝ → ℝ := fun t => A * (y 0 + t * d 0) ^ 4 +
      B * (y 0 + t * d 0) ^ 2 * (s + t * ds + t ^ 2 * e2) + C * (s + t * ds + t ^ 2 * e2) ^ 2
  have hc := (line_convex A B C (y 0) (d 0) s ds e2 hA hB hC hBC he hcs hst).2
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hb ha hab
  have hy : cellQ A B C y = g 0 := by
    have := hline 0; rw [zero_smul, add_zero] at this; rw [this]
  have hx : cellQ A B C x = g 1 := by
    have := hline 1; rw [one_smul, show y + d = x by simp [d]] at this; exact this
  rw [hpt, hline, hy, hx]
  calc g a = g (b • (0 : ℝ) + a • (1 : ℝ)) := by simp
    _ ≤ b • g 0 + a • g 1 := hc
    _ = b * g 0 + a * g 1 := by simp [smul_eq_mul]


theorem H4_eq_cell (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H4 l y = ∑ c, cellQ (l 0) (l 1) (l 2) (y c) := by
  simp only [H4, cellQ]
  apply Finset.sum_congr rfl; intro c _
  have : s2 y c = ∑ i, mask (y c) i ^ 2 := by
    simp only [s2, mask]; apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp
  rw [this]

/-- **Convexity of the quartic fast potential** (Lemma S-dressed (a)): couplings with
`λ₂² ≤ 24 λ₁ λ₃` give a convex `H₄`. -/
theorem H4_convex (l : Fin 3 → ℝ) (h0 : 0 ≤ l 0) (h1 : 0 ≤ l 1) (h2 : 0 ≤ l 2)
    (hBC : l 1 ^ 2 ≤ 24 * l 0 * l 2) : ConvexOn ℝ Set.univ (H4 l) := by
  have hc := cellQ_convex (l 0) (l 1) (l 2) h0 h1 h2 hBC
  have : H4 l = fun y => ∑ c, cellQ (l 0) (l 1) (l 2) (y c) := funext (H4_eq_cell l)
  rw [this]
  refine ⟨convex_univ, fun y _ x _ a b ha hb hab => ?_⟩
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro c _
  exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-! ## The running cell quartic of Paper V -/

/-- **The fast quartic of step `n`, as in Paper V**: the running cell quartic
`(1/24) Σ_c Λ(λ)(y_c)⁴`, with `Λ` the quartic chart of the three running couplings. -/
noncomputable def H4V (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : ℝ :=
  1 / 24 * ∑ c, PaperV.QuarticStep.Qf (QuarticBeta.Lam (l 0) (l 1) (l 2)) (y c)

theorem sh_eq_s2 (y : Fin 8 → Fin 6 → ℝ) (c : Fin 8) :
    PaperV.FastSector.sh (y c) (y c) = s2 y c := by
  simp [PaperV.FastSector.sh, s2, Fin.sum_univ_six]; ring

/-- **Paper V's running quartic is one quarter of `H4`**: `(1/24) Λ(λ)(ξ)⁴ =
¼(λ₁τ⁴ + λ₂τ²s² + λ₃s⁴)`; on the ray `γ(9, 6, 1)` it is `(γ/4) D_c² = γ F₀` per cell. -/
theorem H4V_eq (l : Fin 3 → ℝ) (y : Fin 8 → Fin 6 → ℝ) : H4V l y = 1 / 4 * H4 l y := by
  simp only [H4V, H4, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [PaperV.FastSector.Qf_T4, PaperV.FastSector.T4_Lam]
  simp only [PaperV.FastSector.Ppair, sh_eq_s2]
  ring

theorem H4V_ray (γ : ℝ) (y : Fin 8 → Fin 6 → ℝ) :
    H4V ![9 * γ, 6 * γ, γ] y = γ * F0 y := by
  rw [H4V_eq, quartic_ray]; unfold F0; ring

/-- **Lower bound of Paper V's quartic**: `κ⁻ F₀ ≤ H₄`. -/
theorem H4V_lower (γ κm : ℝ) (hγ : 0 < γ) (hκm : 0 ≤ κm) (l : Fin 3 → ℝ)
    (h0 : κm / γ * (9 * γ) ≤ l 0) (h1 : κm / γ * (6 * γ) ≤ l 1) (h2 : κm / γ * γ ≤ l 2)
    (y : Fin 8 → Fin 6 → ℝ) : κm * F0 y ≤ H4V l y := by
  rw [H4V_eq]; exact quartic_lower_strong γ κm hγ hκm l h0 h1 h2 y

/-- **Upper bound of Paper V's quartic**: couplings at most `κ⁺/γ` times their ray values give
`H₄ ≤ (9κ⁺/4)|y|⁴`, the pointwise input of the storage expectation. -/
theorem H4V_upper (γ κp : ℝ) (hγ : 0 < γ) (l : Fin 3 → ℝ) (hl0 : 0 ≤ l 0) (hl1 : 0 ≤ l 1)
    (hl2 : 0 ≤ l 2) (h0 : l 0 ≤ κp / γ * (9 * γ)) (h1 : l 1 ≤ κp / γ * (6 * γ))
    (h2 : l 2 ≤ κp / γ * γ) (y : Fin 8 → Fin 6 → ℝ) : H4V l y ≤ 9 * κp / 4 * N y ^ 2 := by
  have e0 : κp / γ * (9 * γ) = 9 * κp := by field_simp
  have e1 : κp / γ * (6 * γ) = 6 * κp := by field_simp
  have e2 : κp / γ * γ = κp := by field_simp
  rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
  have hcell : ∀ c, l 0 * y c 0 ^ 4 + l 1 * y c 0 ^ 2 * s2 y c + l 2 * s2 y c ^ 2 ≤
      κp * Dc y c ^ 2 := by
    intro c
    rw [Dc_eq]
    have hs := s2_nonneg y c
    have a0 : 0 ≤ y c 0 ^ 4 := by positivity
    have a1 : 0 ≤ y c 0 ^ 2 * s2 y c := by positivity
    have a2 : 0 ≤ s2 y c ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h0 a0, mul_le_mul_of_nonneg_right h1 a1,
      mul_le_mul_of_nonneg_right h2 a2]
  have hκ : 0 ≤ κp := by linarith
  have hD : ∑ c, Dc y c ^ 2 ≤ 9 * N y ^ 2 := by
    have hDn : ∀ c, Dc y c ≤ 3 * nc y c := fun c => (Dc_bounds y c).2
    have hD0 : ∀ c, 0 ≤ Dc y c := fun c => le_trans (nc_nonneg y c) (Dc_bounds y c).1
    calc ∑ c, Dc y c ^ 2 ≤ (∑ c, Dc y c) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
          refine (Finset.sum_le_sum fun c _ => ?_)
          rw [sq]
          exact Finset.single_le_sum (f := fun c' => Dc y c * Dc y c')
            (fun c' _ => mul_nonneg (hD0 c) (hD0 c')) (Finset.mem_univ c)
      _ ≤ (3 * N y) ^ 2 := by
          have h1 : ∑ c, Dc y c ≤ 3 * N y := by
            unfold N; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hDn c
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun c _ => hD0 c) h1 2
      _ = 9 * N y ^ 2 := by ring
  rw [H4V_eq]; simp only [H4]
  calc 1 / 4 * ∑ c, (l 0 * y c 0 ^ 4 + l 1 * y c 0 ^ 2 * s2 y c + l 2 * s2 y c ^ 2)
      ≤ 1 / 4 * ∑ c, κp * Dc y c ^ 2 := by gcongr with c; exact hcell c
    _ = κp / 4 * ∑ c, Dc y c ^ 2 := by rw [← Finset.mul_sum]; ring
    _ ≤ κp / 4 * (9 * N y ^ 2) := by gcongr
    _ = 9 * κp / 4 * N y ^ 2 := by ring

theorem H4V_convex (l : Fin 3 → ℝ) (h0 : 0 ≤ l 0) (h1 : 0 ≤ l 1) (h2 : 0 ≤ l 2)
    (hBC : l 1 ^ 2 ≤ 24 * l 0 * l 2) : ConvexOn ℝ Set.univ (H4V l) := by
  have hc := H4_convex l h0 h1 h2 hBC
  have : H4V l = fun y => (1 / 4 : ℝ) • H4 l y := funext fun y => by rw [H4V_eq, smul_eq_mul]
  rw [this]; exact hc.smul (by norm_num)

end QEG.Gravity.FastPotential
