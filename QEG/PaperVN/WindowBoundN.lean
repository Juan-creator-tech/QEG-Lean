module

public import Mathlib
public import QEG.PaperVN.FastLadderN

/-!
# Window bounds of the fixed-connectivity terms (Paper V, proof of Thm 14.11)

On the per-cell window every noncompact oscillator has occupation at most `M` and every edge electric flux at most `L`.

* `xop_step`: one coordinate `x_j = σ(a_j + a_j†)` maps occupation `≤ M` to `≤ M + 1` with norm at most
  `2σ√(M+1)` (from `xop_norm`).
* `monomial_bound`: a chain of `q` coordinate multiplications starting at occupation `≤ M` is bounded by
  `(2σ√(M+q))^q`: the quadratic (`q = 2`) and quartic (`q = 4`) strain terms are bounded by polynomials in the window
  occupation.
* `electric_bound`: `n² ≤ L²` for `|n| ≤ L`; `wilson_bound`: `|1 − cos θ| ≤ 2`.
-/

@[expose] public section

namespace QEG.PaperVN.WindowBound

open QEG.PaperVN.FastFock QEG.PaperVN.FastLadder

/-- One coordinate multiplication on the window. -/
theorem xop_step {M : ℕ} {c : Fock} (hc : HasDeg M c) {σ : ℝ} (hσ : 0 ≤ σ) (j : Fin 42) :
    HasDeg (M + 1) (xop hc σ j) ∧ ‖xop hc σ j‖ ≤ 2 * σ * Real.sqrt (M + 1) * ‖c‖ := by
  refine ⟨xop_deg hc σ j, (xop_norm hc hσ j).trans ?_⟩
  have h : Real.sqrt M ≤ Real.sqrt (M + 1) := Real.sqrt_le_sqrt (by linarith)
  have hc0 := norm_nonneg c
  nlinarith [mul_le_mul_of_nonneg_left h hσ]

/-- **Polynomial window bound**: if each of `q` successive steps multiplies the norm by at most `2σ√(M+i+1)`, the
result is bounded by `(2σ√(M+q))^q` times the initial norm. -/
theorem monomial_bound {σ : ℝ} (hσ : 0 ≤ σ) (M : ℕ) (v : ℕ → ℝ) (hv0 : ∀ i, 0 ≤ v i)
    (hstep : ∀ i, v (i + 1) ≤ 2 * σ * Real.sqrt (M + i + 1) * v i) (q : ℕ) :
    v q ≤ (2 * σ * Real.sqrt (M + q)) ^ q * v 0 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hmono : Real.sqrt (M + q) ≤ Real.sqrt (M + (q + 1 : ℕ)) := Real.sqrt_le_sqrt (by push_cast; linarith)
    have hs : 0 ≤ 2 * σ * Real.sqrt (M + q) := by positivity
    set A := 2 * σ * Real.sqrt (M + (q + 1 : ℕ))
    have hA0 : 0 ≤ A := by positivity
    have e : Real.sqrt (M + q + 1) = Real.sqrt (M + (q + 1 : ℕ)) := by push_cast; ring_nf
    have hBA : 2 * σ * Real.sqrt (M + q) ≤ A := mul_le_mul_of_nonneg_left hmono (by positivity)
    have hpow : (2 * σ * Real.sqrt (M + q)) ^ q ≤ A ^ q := pow_le_pow_left₀ hs hBA q
    calc v (q + 1) ≤ 2 * σ * Real.sqrt (M + q + 1) * v q := hstep q
      _ = A * v q := by rw [e]
      _ ≤ A * ((2 * σ * Real.sqrt (M + q)) ^ q * v 0) := mul_le_mul_of_nonneg_left ih hA0
      _ ≤ A * (A ^ q * v 0) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (hv0 0)) hA0
      _ = A ^ (q + 1) * v 0 := by ring

/-- Electric term on the window: `n² ≤ L²` for `|n| ≤ L`. -/
theorem electric_bound {n L : ℤ} (h : |n| ≤ L) : n ^ 2 ≤ L ^ 2 := by
  have h0 : 0 ≤ |n| := abs_nonneg n
  calc n ^ 2 = |n| ^ 2 := (sq_abs n).symm
    _ ≤ L ^ 2 := pow_le_pow_left₀ h0 h 2

/-- Wilson term: `|1 − cos θ| ≤ 2`. -/
theorem wilson_bound (θ : ℝ) : |1 - Real.cos θ| ≤ 2 := by
  rw [abs_le]; constructor <;> linarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]

end QEG.PaperVN.WindowBound
