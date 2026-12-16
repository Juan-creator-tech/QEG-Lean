module

public import Mathlib

/-!
# Quantum gravity, tanda 29: the third-order Feshbach remainder from the positivity of the quartic

The quartic storage of the carrier is positive: by the exact Riesz storage law it is `c₄ Q²` with
`c₄ > 0`. With this positivity the Feshbach expansion of the block step needs neither a truncation of
the fast oscillators nor a series. With `A = Q H₀ Q - E ≥ Δ > 0`, `B = Q W Q ≥ 0`, `R₀ = A⁻¹` and
`R = (A + B)⁻¹`, the resolvent identity applied twice is exact,
`R = R₀ - R₀ B R₀ + R₀ B R B R₀`: its first three terms give the first-, second- and third-order
terms of the Feshbach operator, and the remainder satisfies `0 ≤ ⟨v, R₀BRBR₀ v⟩ ≤ ⟨R₀v, B R₀v⟩`.
The statements hold for linear operators on any real inner product space, so every bound below is
independent of the dimension of the fast space.

* `psd_cauchy_schwarz`: `⟨u, B z⟩² ≤ ⟨u, B u⟩⟨z, B z⟩` for a symmetric positive `B`;
* `inverse_symm`, `inverse_nonneg`: the inverse of a symmetric positive operator is symmetric and
  positive;
* `resolvent_identity`, `resolvent_two_step`: the exact two-step resolvent identity;
* `schur_quotient_le`: `⟨Bu, R Bu⟩ ≤ ⟨u, Bu⟩`;
* `third_order_remainder`: `0 ≤ ⟨v, R₀BRBR₀ v⟩ ≤ ⟨R₀ v, B R₀ v⟩`;
* `resolvent_norm`: `‖R₀ v‖ ≤ ‖v‖/Δ`;
* `third_order_bound`: the remainder is at most `V_B ‖v‖²/Δ²` when the quadratic form of `B` is at
  most `V_B` on `R₀ v`;
* `diag_support`, `shift_support`, `schur_test`: a propagator diagonal in the number of fast quanta
  keeps the number of quanta, an insertion of degree four raises it by at most four, and the
  quadratic form of a symmetric matrix is bounded by its row sums; so the vectors that enter the
  remainder carry at most eight fast quanta;
* `third_order_carrier`: at the carrier point (`D = 42`, `x² ≤ 18`, `U ≤ 5·10⁻⁹⁵`, `Δ ≥ 2`)
  `ε = V/Δ ≤ 1.6·10⁻⁸⁴`, the remainder is at most `V ε² ≤ 8·10⁻²⁵²`, and its relative size
  `𝔎 (V/U) ε²` is at most `10⁻¹²⁰` for every `𝔎 ≤ 10³⁰`.
-/

@[expose] public section

namespace QEG.Gravity.PositiveRemainder

open Real InnerProductSpace

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- A symmetric operator. -/
def Symm (T : E →ₗ[ℝ] E) : Prop := ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫

/-- A positive operator. -/
def Pos (T : E →ₗ[ℝ] E) : Prop := ∀ x, 0 ≤ ⟪x, T x⟫

/-- **Cauchy–Schwarz for a positive symmetric operator.** -/
theorem psd_cauchy_schwarz (B : E →ₗ[ℝ] E) (hs : Symm B) (hp : Pos B) (u z : E) :
    ⟪u, B z⟫ ^ 2 ≤ ⟪u, B u⟫ * ⟪z, B z⟫ := by
  have hzu : ⟪z, B u⟫ = ⟪u, B z⟫ := by rw [real_inner_comm, ← hs, real_inner_comm]
  have hq : ∀ t : ℝ, 0 ≤ ⟪z, B z⟫ * (t * t) + 2 * ⟪u, B z⟫ * t + ⟪u, B u⟫ := by
    intro t
    have h := hp (u + t • z)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hzu] at h
    nlinarith [h]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

/-- **The inverse of a symmetric operator is symmetric.** -/
theorem inverse_symm (T R : E →ₗ[ℝ] E) (hs : Symm T) (hR : ∀ x, T (R x) = x) :
    Symm R := by
  intro x y
  calc ⟪R x, y⟫ = ⟪R x, T (R y)⟫ := by rw [hR]
    _ = ⟪T (R x), R y⟫ := (hs _ _).symm
    _ = ⟪x, R y⟫ := by rw [hR]

/-- **The inverse of a positive operator is positive.** -/
theorem inverse_nonneg (T R : E →ₗ[ℝ] E) (hp : Pos T) (hs : Symm T) (hR : ∀ x, T (R x) = x) :
    Pos R := by
  intro x
  have h := hp (R x)
  calc 0 ≤ ⟪R x, T (R x)⟫ := h
    _ = ⟪T (R x), R x⟫ := (hs _ _).symm
    _ = ⟪x, R x⟫ := by rw [hR]

/-- **Resolvent identities.** `R₀ x = R x + R₀ (B (R x))` and `R₀ x = R x + R (B (R₀ x))`. -/
theorem resolvent_identity (A B R R₀ : E →ₗ[ℝ] E)
    (hR : ∀ x, (A + B) (R x) = x) (hR' : ∀ x, R ((A + B) x) = x)
    (hR₀ : ∀ x, A (R₀ x) = x) (hR₀' : ∀ x, R₀ (A x) = x) (x : E) :
    R₀ x = R x + R₀ (B (R x)) ∧ R₀ x = R x + R (B (R₀ x)) := by
  constructor
  · have h := congrArg R₀ (hR x)
    rw [LinearMap.add_apply, map_add, hR₀'] at h
    rw [h]
  · have h := hR' (R₀ x)
    rw [LinearMap.add_apply, hR₀, map_add] at h
    exact h.symm

/-- **Exact two-step resolvent identity.** `R = R₀ - R₀BR₀ + R₀BRBR₀`. -/
theorem resolvent_two_step (A B R R₀ : E →ₗ[ℝ] E)
    (hR : ∀ x, (A + B) (R x) = x) (hR' : ∀ x, R ((A + B) x) = x)
    (hR₀ : ∀ x, A (R₀ x) = x) (hR₀' : ∀ x, R₀ (A x) = x) (x : E) :
    R x = R₀ x - R₀ (B (R₀ x)) + R₀ (B (R (B (R₀ x)))) := by
  have h3 := (resolvent_identity A B R R₀ hR hR' hR₀ hR₀' x).2
  -- `R x = R₀ x - R (B (R₀ x))`, and `R (B R₀ x) = R₀ (B R₀ x) - R₀ (B R (B R₀ x))`
  have hRx : R x = R₀ x - R (B (R₀ x)) := eq_sub_of_add_eq h3.symm
  have h4 := (resolvent_identity A B R R₀ hR hR' hR₀ hR₀' (B (R₀ x))).1
  have hRB : R (B (R₀ x)) = R₀ (B (R₀ x)) - R₀ (B (R (B (R₀ x)))) := eq_sub_of_add_eq h4.symm
  calc R x = R₀ x - R (B (R₀ x)) := hRx
    _ = R₀ x - (R₀ (B (R₀ x)) - R₀ (B (R (B (R₀ x))))) := by rw [← hRB]
    _ = _ := by abel

/-- **Schur quotient.** For `A ≥ 0`, `B ≥ 0` symmetric and `R = (A + B)⁻¹`,
`⟨Bu, R Bu⟩ ≤ ⟨u, Bu⟩`. -/
theorem schur_quotient_le (A B R : E →ₗ[ℝ] E) (hAs : Symm A) (hAp : Pos A) (hBs : Symm B)
    (hBp : Pos B) (hR : ∀ x, (A + B) (R x) = x) (u : E) :
    ⟪B u, R (B u)⟫ ≤ ⟪u, B u⟫ := by
  have hTs : Symm (A + B) := by
    intro x y; simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hAs x y, hBs x y]
  have hTp : Pos (A + B) := by
    intro x; simp only [LinearMap.add_apply, inner_add_right]; linarith [hAp x, hBp x]
  set w := B u
  set z := R w
  have hs0 : 0 ≤ ⟪w, z⟫ := inverse_nonneg (A + B) R hTp hTs hR w
  have hsB : ⟪w, z⟫ = ⟪u, B z⟫ := hBs u z
  have hcs := psd_cauchy_schwarz B hBs hBp u z
  have hzB : ⟪z, B z⟫ ≤ ⟪w, z⟫ := by
    have h1 : ⟪z, (A + B) z⟫ = ⟪z, w⟫ := by simp only [z, hR]
    have h2 : ⟪z, (A + B) z⟫ = ⟪z, A z⟫ + ⟪z, B z⟫ := by
      simp only [LinearMap.add_apply, inner_add_right]
    have h1' : ⟪z, w⟫ = ⟪w, z⟫ := real_inner_comm _ _
    linarith [hAp z]
  have ha : 0 ≤ ⟪u, B u⟫ := hBp u
  rw [← hsB] at hcs
  nlinarith [mul_le_mul_of_nonneg_left hzB ha]

/-- **Third-order remainder.** `0 ≤ ⟨v, R₀BRBR₀ v⟩ ≤ ⟨R₀ v, B R₀ v⟩`. -/
theorem third_order_remainder (A B R R₀ : E →ₗ[ℝ] E) (hAs : Symm A) (hAp : Pos A)
    (hBs : Symm B) (hBp : Pos B) (hR : ∀ x, (A + B) (R x) = x) (hR₀ : ∀ x, A (R₀ x) = x)
    (v : E) :
    0 ≤ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ∧ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ≤ ⟪R₀ v, B (R₀ v)⟫ := by
  have hTs : Symm (A + B) := by
    intro x y; simp only [LinearMap.add_apply, inner_add_left, inner_add_right, hAs x y, hBs x y]
  have hTp : Pos (A + B) := by
    intro x; simp only [LinearMap.add_apply, inner_add_right]; linarith [hAp x, hBp x]
  have hR₀s : Symm R₀ := inverse_symm A R₀ hAs hR₀
  have heq : ⟪v, R₀ (B (R (B (R₀ v))))⟫ = ⟪B (R₀ v), R (B (R₀ v))⟫ := by
    rw [← hR₀s, ← hBs]
  rw [heq]
  exact ⟨inverse_nonneg (A + B) R hTp hTs hR _, schur_quotient_le A B R hAs hAp hBs hBp hR _⟩

/-- **Resolvent norm.** If `⟨x, A x⟩ ≥ Δ‖x‖²` with `Δ > 0`, then `‖R₀ v‖ ≤ ‖v‖/Δ`. -/
theorem resolvent_norm (A R₀ : E →ₗ[ℝ] E) (Δ : ℝ) (hΔ : 0 < Δ)
    (hA : ∀ x, Δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (hR₀ : ∀ x, A (R₀ x) = x) (v : E) :
    ‖R₀ v‖ ≤ ‖v‖ / Δ := by
  have h1 := hA (R₀ v)
  rw [hR₀] at h1
  have h2 : ⟪R₀ v, v⟫ ≤ ‖R₀ v‖ * ‖v‖ := real_inner_le_norm _ _
  rw [le_div_iff₀ hΔ]
  rcases (norm_nonneg (R₀ v)).lt_or_eq with h | h
  · nlinarith
  · rw [← h, zero_mul]; exact norm_nonneg _

/-- **Third-order bound.** If the quadratic form of `B` is at most `V_B` on `R₀ v`, the remainder
is at most `V_B ‖v‖²/Δ²`. -/
theorem third_order_bound (A B R R₀ : E →ₗ[ℝ] E) (hAs : Symm A) (hBs : Symm B) (hBp : Pos B)
    (hR : ∀ x, (A + B) (R x) = x) (hR₀ : ∀ x, A (R₀ x) = x) (Δ VB : ℝ) (hΔ : 0 < Δ)
    (hVB : 0 ≤ VB) (hA : ∀ x, Δ * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) (v : E)
    (hB : ⟪R₀ v, B (R₀ v)⟫ ≤ VB * ‖R₀ v‖ ^ 2) :
    0 ≤ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ∧ ⟪v, R₀ (B (R (B (R₀ v))))⟫ ≤ VB * ‖v‖ ^ 2 / Δ ^ 2 := by
  have hAp : Pos A := fun x => le_trans (mul_nonneg hΔ.le (sq_nonneg _)) (hA x)
  obtain ⟨h0, h1⟩ := third_order_remainder A B R R₀ hAs hAp hBs hBp hR hR₀ v
  have hn := resolvent_norm A R₀ Δ hΔ hA hR₀ v
  have hn2 : ‖R₀ v‖ ^ 2 ≤ (‖v‖ / Δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  refine ⟨h0, ?_⟩
  calc _ ≤ VB * ‖R₀ v‖ ^ 2 := h1.trans hB
    _ ≤ VB * (‖v‖ / Δ) ^ 2 := mul_le_mul_of_nonneg_left hn2 hVB
    _ = VB * ‖v‖ ^ 2 / Δ ^ 2 := by rw [div_pow]; ring

end Abstract

/-! ## Number of fast quanta -/

section Quanta

variable {ι : Type*} [Fintype ι]

/-- **A diagonal propagator keeps the number of quanta.** -/
theorem diag_support [DecidableEq ι] (N : ι → ℕ) (k : ℕ) (g v : ι → ℝ)
    (hv : ∀ p, k < N p → v p = 0) : ∀ p, k < N p → (Matrix.diagonal g).mulVec v p = 0 := by
  intro p hp
  rw [Matrix.mulVec_diagonal, hv p hp, mul_zero]

/-- **An insertion of degree `s` raises the number of quanta by at most `s`.** -/
theorem shift_support (N : ι → ℕ) (k s : ℕ) (W : Matrix ι ι ℝ) (v : ι → ℝ)
    (hW : ∀ p q, W p q ≠ 0 → N p ≤ N q + s) (hv : ∀ q, k < N q → v q = 0) :
    ∀ p, k + s < N p → W.mulVec v p = 0 := by
  intro p hp
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero (fun q _ => ?_)
  by_cases hq : k < N q
  · rw [hv q hq, mul_zero]
  · by_cases hw : W p q = 0
    · rw [hw, zero_mul]
    · exfalso; have := hW p q hw; omega

/-- **Schur test.** The quadratic form of a symmetric matrix with row sums at most `V` is at most
`V‖x‖²`. -/
theorem schur_test (M : Matrix ι ι ℝ) (hM : ∀ p q, M p q = M q p) (V : ℝ)
    (hrow : ∀ p, ∑ q, |M p q| ≤ V) (x : ι → ℝ) :
    ∑ p, x p * ∑ q, M p q * x q ≤ V * ∑ p, x p ^ 2 := by
  have hterm : ∀ p q, x p * (M p q * x q) ≤ |M p q| * (x p ^ 2 + x q ^ 2) / 2 := by
    intro p q
    have h1 : x p * (M p q * x q) ≤ |M p q| * (|x p| * |x q|) := by
      calc x p * (M p q * x q) ≤ |x p * (M p q * x q)| := le_abs_self _
        _ = |M p q| * (|x p| * |x q|) := by rw [abs_mul, abs_mul]; ring
    have h2 : |x p| * |x q| ≤ (x p ^ 2 + x q ^ 2) / 2 := by
      nlinarith [sq_nonneg (|x p| - |x q|), sq_abs (x p), sq_abs (x q)]
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (M p q))
    linarith
  calc ∑ p, x p * ∑ q, M p q * x q = ∑ p, ∑ q, x p * (M p q * x q) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ p, ∑ q, |M p q| * (x p ^ 2 + x q ^ 2) / 2 :=
        Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => hterm p q))
    _ = ((∑ p, ∑ q, |M p q| * x p ^ 2) + (∑ p, ∑ q, |M p q| * x q ^ 2)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        ring
    _ ≤ (V * ∑ p, x p ^ 2 + V * ∑ p, x p ^ 2) / 2 := by
        have hA : ∑ p, ∑ q, |M p q| * x p ^ 2 ≤ V * ∑ p, x p ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun p _ => ?_)
          rw [← Finset.sum_mul]
          nlinarith [hrow p, sq_nonneg (x p)]
        have hB : ∑ p, ∑ q, |M p q| * x q ^ 2 ≤ V * ∑ p, x p ^ 2 := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [← Finset.sum_mul]
          have hcol : ∑ p, |M p q| ≤ V := by
            calc ∑ p, |M p q| = ∑ p, |M q p| := by simp only [hM]
              _ ≤ V := hrow q
          nlinarith [sq_nonneg (x q)]
        linarith
    _ = V * ∑ p, x p ^ 2 := by ring

end Quanta

/-! ## The carrier point -/

/-- **Third-order remainder at the carrier point.** With `D = 42` fast oscillators, mode
operators of row sum `x` with `x² ≤ 18` (nine levels per mode, which carry the at most eight
quanta reached by the vectors of the remainder, at fast frequency `ω ≥ 1`), `U ≤ 5·10⁻⁹⁵` and `Δ ≥ 2`, the
single-insertion factor is `ε = V/Δ ≤ 1.6·10⁻⁸⁴`, `V = 6D⁴Ux⁴`, the remainder `V ε²` is at most
`8·10⁻²⁵²`, and the relative remainder `𝔎 (V/U) ε²` is at most `10⁻¹²⁰` for `𝔎 ≤ 10³⁰`. -/
theorem third_order_carrier (U x Δ K : ℝ) (hU0 : 0 ≤ U) (hU : U ≤ 5e-95) (_hx0 : 0 ≤ x)
    (hx : x ^ 2 ≤ 18) (hΔ : 2 ≤ Δ) (_hK0 : 0 ≤ K) (hK : K ≤ 1e30) :
    (42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ ≤ 1.6e-84 ∧
    (42 : ℝ) ^ 4 * (6 * U * x ^ 4) * ((42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ^ 2 ≤ 8e-252 ∧
    K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * ((42 : ℝ) ^ 4 * (6 * U * x ^ 4) / Δ) ^ 2 ≤ 1e-120 := by
  have hx4 : x ^ 4 ≤ 324 := by nlinarith [sq_nonneg x]
  have hx40 : 0 ≤ x ^ 4 := by positivity
  have hΔ0 : 0 < Δ := by linarith
  set V := (42 : ℝ) ^ 4 * (6 * U * x ^ 4) with hVdef
  have hV0 : 0 ≤ V := by positivity
  have hV : V ≤ 3.03e-84 := by
    have : V ≤ (42 : ℝ) ^ 4 * (6 * 5e-95 * 324) := by
      rw [hVdef]; gcongr
    linarith [show (42 : ℝ) ^ 4 * (6 * 5e-95 * 324) ≤ 3.03e-84 by norm_num]
  have hε : V / Δ ≤ 1.6e-84 := by
    rw [div_le_iff₀ hΔ0]; nlinarith
  have hε0 : 0 ≤ V / Δ := by positivity
  have hε2 : (V / Δ) ^ 2 ≤ (1.6e-84) ^ 2 := pow_le_pow_left₀ hε0 hε 2
  refine ⟨hε, ?_, ?_⟩
  · calc V * (V / Δ) ^ 2 ≤ 3.03e-84 * (1.6e-84) ^ 2 := by
          apply mul_le_mul hV hε2 (by positivity) (by norm_num)
      _ ≤ 8e-252 := by norm_num
  · have hW : (42 : ℝ) ^ 4 * (6 * x ^ 4) ≤ (42 : ℝ) ^ 4 * (6 * 324) := by gcongr
    have hW0 : 0 ≤ (42 : ℝ) ^ 4 * (6 * x ^ 4) := by positivity
    calc K * ((42 : ℝ) ^ 4 * (6 * x ^ 4)) * (V / Δ) ^ 2
        ≤ 1e30 * ((42 : ℝ) ^ 4 * (6 * 324)) * (1.6e-84) ^ 2 := by
          apply mul_le_mul (mul_le_mul hK hW hW0 (by norm_num)) hε2 (by positivity)
            (by positivity)
      _ ≤ 1e-120 := by norm_num

end QEG.Gravity.PositiveRemainder
