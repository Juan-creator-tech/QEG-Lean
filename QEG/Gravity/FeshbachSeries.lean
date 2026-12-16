module

public import QEG.Gravity.Remainder

/-!
# Quantum gravity, tanda 23: the per-order Feshbach bound from one insertion (Paper V)

`feshbach_remainder` took as hypothesis that the `k`-th term of the Feshbach expansion with three
or more quartic insertions is bounded by `A ε^{k+2}`. This file derives that hypothesis at the
operator level, in any complete normed algebra, from a single-insertion bound.

Let `h₀` be the free fast block with inverse `g` (`‖g‖ ≤ 1/Δ`, `Δ` the fast gap), `v` the quartic
insertion on the fast block, `b`, `c` the retained–fast vertices and `L` a coefficient-extraction
functional with norm `𝔎 = ‖L‖`. Then

* `resolvent_series`: `(h₀ + v)⁻¹ = Σ_k (-g v)^k g` whenever `‖g v‖ < 1`;
* `feshbach_series`: the coefficient of the Feshbach correction `b (h₀ + v)⁻¹ c` is the sum of
  the terms `T_k = L(b (-g v)^k g c)`;
* `feshbach_term_bound`: `|T_k| ≤ 𝔎 ‖b‖ ‖g c‖ ‖g v‖^k`;
* `feshbach_higher_order`: with `‖g‖‖v‖ ≤ ε < 1`, `‖b‖ ≤ β`, `‖g c‖ ≤ ε γ`, the terms of degree
  three and higher obey `|T_{k+1}| ≤ (𝔎 β γ) ε^{k+2}`, their sum converges and is at most
  `𝔎 β γ ε²/(1 - ε)`.

The per-order bound of the quartic beta map is therefore a consequence of the one-insertion
bound `‖g‖ ‖v‖ ≤ ε`: each further insertion costs one factor `‖g v‖`.
-/

@[expose] public section

namespace QEG.Gravity.Feshbach

variable {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R] [NormedAlgebra ℝ R]

/-- **Resolvent series.** If `g` is a two-sided inverse of `h₀` and `‖g v‖ < 1`, then
`S g` with `S = Σ_k (-g v)^k` is a two-sided inverse of `h₀ + v`. -/
theorem resolvent_series (h₀ g v : R) (hg1 : h₀ * g = 1) (hg2 : g * h₀ = 1)
    (hε : ‖g * v‖ < 1) :
    (h₀ + v) * ((∑' k : ℕ, (-(g * v)) ^ k) * g) = 1 ∧
      ((∑' k : ℕ, (-(g * v)) ^ k) * g) * (h₀ + v) = 1 := by
  have hn : ‖-(g * v)‖ < 1 := by rwa [norm_neg]
  have hL : (1 - -(g * v)) * ∑' k : ℕ, (-(g * v)) ^ k = 1 := mul_neg_geom_series _ hn
  have hR : (∑' k : ℕ, (-(g * v)) ^ k) * (1 - -(g * v)) = 1 := geom_series_mul_neg _ hn
  rw [sub_neg_eq_add] at hL hR
  have hsplit : h₀ + v = h₀ * (1 + g * v) := by
    rw [mul_add, mul_one, ← mul_assoc, hg1, one_mul]
  constructor
  · rw [hsplit, mul_assoc, ← mul_assoc (1 + g * v), hL, one_mul, hg1]
  · rw [mul_assoc, mul_add, hg2]; exact hR

/-- **Feshbach series.** The coefficient of `b ((Σ_k (-g v)^k) g) c` is the sum of the terms
`L(b (-g v)^k g c)`. -/
theorem feshbach_series (L : R →L[ℝ] ℝ) (b c g v : R) (hε : ‖g * v‖ < 1) :
    HasSum (fun k : ℕ => L (b * ((-(g * v)) ^ k * g) * c))
      (L (b * ((∑' k : ℕ, (-(g * v)) ^ k) * g) * c)) := by
  have hn : ‖-(g * v)‖ < 1 := by rwa [norm_neg]
  have h0 : HasSum (fun k : ℕ => (-(g * v)) ^ k) (∑' k : ℕ, (-(g * v)) ^ k) :=
    (summable_geometric_of_norm_lt_one hn).hasSum
  have h1 := ((h0.mul_right g).mul_left b).mul_right c
  exact L.hasSum h1

/-- **Term bound.** `|L(b (-g v)^k g c)| ≤ ‖L‖ ‖b‖ ‖g c‖ ‖g v‖^k`. -/
theorem feshbach_term_bound (L : R →L[ℝ] ℝ) (b c g v : R) (k : ℕ) :
    |L (b * ((-(g * v)) ^ k * g) * c)| ≤ ‖L‖ * ‖b‖ * ‖g * c‖ * ‖g * v‖ ^ k := by
  have he : b * ((-(g * v)) ^ k * g) * c = b * (-(g * v)) ^ k * (g * c) := by
    simp only [mul_assoc]
  have hn : ‖b * (-(g * v)) ^ k * (g * c)‖ ≤ ‖b‖ * ‖g * v‖ ^ k * ‖g * c‖ := by
    calc ‖b * (-(g * v)) ^ k * (g * c)‖ ≤ ‖b * (-(g * v)) ^ k‖ * ‖g * c‖ := norm_mul_le _ _
      _ ≤ ‖b‖ * ‖(-(g * v)) ^ k‖ * ‖g * c‖ := by gcongr; exact norm_mul_le _ _
      _ ≤ ‖b‖ * ‖-(g * v)‖ ^ k * ‖g * c‖ := by gcongr; exact norm_pow_le _ _
      _ = ‖b‖ * ‖g * v‖ ^ k * ‖g * c‖ := by rw [norm_neg]
  rw [he, ← Real.norm_eq_abs]
  calc ‖L (b * (-(g * v)) ^ k * (g * c))‖ ≤ ‖L‖ * ‖b * (-(g * v)) ^ k * (g * c)‖ :=
        L.le_opNorm _
    _ ≤ ‖L‖ * (‖b‖ * ‖g * v‖ ^ k * ‖g * c‖) := by gcongr
    _ = ‖L‖ * ‖b‖ * ‖g * c‖ * ‖g * v‖ ^ k := by ring

/-- **Higher-order Feshbach terms from one insertion.** With `‖g‖ ‖v‖ ≤ ε < 1`, `‖b‖ ≤ β` and
`‖g c‖ ≤ ε γ`, the terms of degree three and higher satisfy `|T_{k+1}| ≤ (𝔎 β γ) ε^{k+2}`
(`𝔎 = ‖L‖`); they are summable and their sum is at most `𝔎 β γ ε² / (1 - ε)`. -/
theorem feshbach_higher_order (L : R →L[ℝ] ℝ) (b c g v : R) (β γ ε : ℝ) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hε0 : 0 ≤ ε) (hε : ε < 1) (hgv : ‖g‖ * ‖v‖ ≤ ε) (hb : ‖b‖ ≤ β)
    (hc : ‖g * c‖ ≤ ε * γ) :
    (∀ k : ℕ, |L (b * ((-(g * v)) ^ (k + 1) * g) * c)| ≤ ‖L‖ * β * γ * ε ^ (k + 2)) ∧
    Summable (fun k : ℕ => L (b * ((-(g * v)) ^ (k + 1) * g) * c)) ∧
    |∑' k : ℕ, L (b * ((-(g * v)) ^ (k + 1) * g) * c)| ≤ ‖L‖ * β * γ * ε ^ 2 / (1 - ε) := by
  have hgv' : ‖g * v‖ ≤ ε := (norm_mul_le _ _).trans hgv
  have hT : ∀ k : ℕ, |L (b * ((-(g * v)) ^ (k + 1) * g) * c)| ≤ ‖L‖ * β * γ * ε ^ (k + 2) := by
    intro k
    have h := feshbach_term_bound L b c g v (k + 1)
    have hpow : ‖g * v‖ ^ (k + 1) ≤ ε ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hgv' _
    have hL0 : 0 ≤ ‖L‖ := norm_nonneg _
    calc |L (b * ((-(g * v)) ^ (k + 1) * g) * c)|
        ≤ ‖L‖ * ‖b‖ * ‖g * c‖ * ‖g * v‖ ^ (k + 1) := h
      _ ≤ ‖L‖ * β * (ε * γ) * ε ^ (k + 1) := by gcongr
      _ = ‖L‖ * β * γ * ε ^ (k + 2) := by ring
  obtain ⟨hs, hsum⟩ := Remainder.feshbach_remainder _ (‖L‖ * β * γ) ε
    (by have := norm_nonneg L; positivity) hε0 hε hT
  exact ⟨hT, hs, hsum⟩

/-- **Gap form of the one-insertion bound.** If `‖g‖ ≤ 1/Δ` and `‖v‖ ≤ w`, then
`‖g‖ ‖v‖ ≤ w/Δ`. -/
theorem insertion_bound (g v : R) (Δ w : ℝ) (hΔ : 0 < Δ) (hg : ‖g‖ ≤ 1 / Δ) (hv : ‖v‖ ≤ w) :
    ‖g‖ * ‖v‖ ≤ w / Δ := by
  have hw : 0 ≤ w := (norm_nonneg v).trans hv
  calc ‖g‖ * ‖v‖ ≤ 1 / Δ * w := mul_le_mul hg hv (norm_nonneg _) (by positivity)
    _ = w / Δ := by ring

end QEG.Gravity.Feshbach
