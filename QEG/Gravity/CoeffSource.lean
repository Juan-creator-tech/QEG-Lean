module

public import Mathlib
public import QEG.Gravity.Remainder

/-!
# Quantum gravity: coefficient-level sources

The slow projector of the block map retains the dressed fast vacuum, the ground state of the fast
Hamiltonian with its purely fast quartic storage. The couplings of the block map are coefficients
of normalized local monomials, and the sources they receive from one elimination of the fast block
are bounded by the coefficient-level mixing `β = 𝒦_q γ Y₃/√8`, the largest vacuum norm of a fast
factor of the retained–fast vertex, attained by the cubic factor.

* `beta0_range`: at the carrier point `β₀ ≤ 1.72·10⁻⁹³`;
* `coeff_constant`: the second-order term of order `j ≤ 3` contributes at most
  `6·4^j/Δ^{2j+1} ≤ 384.0001` for a fast gap `Δ ≥ 1 - 10⁻²⁰`, and with the orders three to six
  below `10⁻²⁶` the constant is `C_g = 385`;
* `canonical_coeff_carrier`: with `C_g = 385`, the canonical coefficients stay below
  `6.1·10⁻¹⁸³`, the residual below `1.3·10⁻¹⁸²`, and `8 C_g β₀² < μ₀`;
* `quartic_two_sided`, `beta_window`: the two-sided quartic relation over the window and
  `β_n ≤ ϑ β₀`;
* `drift_window`: the relative changes of the quartics, `δ < 5.3·10⁻⁸⁸` and `χ < 1.4·10⁻¹¹⁶`,
  and the scale window for every `N ≤ 10⁸⁵`.
-/

@[expose] public section

namespace QEG.Gravity.CoeffSource

/-- **Coefficient-level mixing at the carrier point.** With the dressed fast vacuum the largest
vacuum norm of a fast factor is that of the cubic factor: `𝒦_q γ Y₃/√8 ≤ 1.72·10⁻⁹³`. -/
theorem beta0_range (γ K Y3 : ℝ) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 5.228e-96) (_hK0 : 0 ≤ K)
    (hK : K ≤ 9.0001) (hY0 : 0 ≤ Y3) (hY : Y3 ≤ 103.1) :
    K * γ * (Y3 / Real.sqrt 8) ≤ 1.72e-93 := by
  have h8 : (2.828 : ℝ) ≤ Real.sqrt 8 := by
    rw [show (2.828 : ℝ) = Real.sqrt (2.828 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 8 := by positivity
  have h1 : K * γ ≤ 9.0001 * 5.228e-96 := mul_le_mul hK hγ hγ0 (by norm_num)
  have h2 : Y3 / Real.sqrt 8 ≤ 103.1 / 2.828 := by
    rw [div_le_iff₀ hs]
    have : 103.1 / 2.828 * 2.828 ≤ 103.1 / 2.828 * Real.sqrt 8 :=
      mul_le_mul_of_nonneg_left h8 (by norm_num)
    have e : (103.1 : ℝ) / 2.828 * 2.828 = 103.1 := by norm_num
    linarith
  calc K * γ * (Y3 / Real.sqrt 8) ≤ (9.0001 * 5.228e-96) * (103.1 / 2.828) :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ ≤ 1.72e-93 := by norm_num

/-- **The constant of the generated coefficients.** For a fast gap `Δ ≥ 1 - 10⁻²⁰` and an
order `j ≤ 3` of the imaginary-time expansion (Leibniz weight `4^j`, six factorizations),
`6·4^j/Δ^{2j+1} ≤ 384.0001`; with the orders three to six below `10⁻²⁶` the constant is
`C_g = 385`. -/
theorem coeff_constant (Δ : ℝ) (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ) (j : ℕ) (hj : j ≤ 3) :
    6 * 4 ^ j / Δ ^ (2 * j + 1) ≤ 384.0001 ∧ (384.0001 : ℝ) + 1 / 10 ^ 26 ≤ 385 := by
  refine ⟨?_, by norm_num⟩
  set d : ℝ := 1 - 1 / 10 ^ 20 with hd
  have hd0 : 0 ≤ d := by norm_num [hd]
  have hd1 : d ≤ 1 := by norm_num [hd]
  have hΔ0 : 0 ≤ Δ := le_trans hd0 hΔ
  have hpow : d ^ (2 * j + 1) ≤ Δ ^ (2 * j + 1) := pow_le_pow_left₀ hd0 hΔ _
  have h7 : d ^ 7 ≤ d ^ (2 * j + 1) := pow_le_pow_of_le_one hd0 hd1 (by omega)
  have hb : 1 + (7 : ℕ) * (-(1 / 10 ^ 20 : ℝ)) ≤ (1 + (-(1 / 10 ^ 20 : ℝ))) ^ 7 :=
    one_add_mul_le_pow (by norm_num) 7
  have hb' : (1 : ℝ) - 7 / 10 ^ 20 ≤ d ^ 7 := by
    have e : (1 + (-(1 / 10 ^ 20 : ℝ))) = d := by rw [hd]; ring
    rw [e] at hb; push_cast at hb; linarith
  have hlow : (1 : ℝ) - 7 / 10 ^ 20 ≤ Δ ^ (2 * j + 1) := le_trans hb' (le_trans h7 hpow)
  have hpos : 0 < Δ ^ (2 * j + 1) := lt_of_lt_of_le (by norm_num) hlow
  have h4 : (4 : ℝ) ^ j ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hj
  rw [div_le_iff₀ hpos]
  have : (384.0001 : ℝ) * (1 - 7 / 10 ^ 20) ≤ 384.0001 * Δ ^ (2 * j + 1) :=
    mul_le_mul_of_nonneg_left hlow (by norm_num)
  have e2 : (384 : ℝ) ≤ 384.0001 * (1 - 7 / 10 ^ 20) := by norm_num
  norm_num at h4
  linarith

/-- **Carrier-point bounds with `C_g = 385`.** For `β₀ ≤ 1.72·10⁻⁹³`:
`(16/3)·385·β₀² < 6.1·10⁻¹⁸³`, `(32/3)·385·β₀² < 1.3·10⁻¹⁸²` and `8·385·β₀² < 6.5·10⁻⁵²`. -/
theorem canonical_coeff_carrier (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) :
    16 / 3 * 385 * β ^ 2 < 6.1e-183 ∧ 32 / 3 * 385 * β ^ 2 < 1.3e-182 ∧
      8 * 385 * β ^ 2 < 6.5e-52 := by
  have h : β ^ 2 ≤ (1.72e-93) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have a : (16 / 3 * 385 : ℝ) * (1.72e-93) ^ 2 < 6.1e-183 := by norm_num
  have b : (32 / 3 * 385 : ℝ) * (1.72e-93) ^ 2 < 1.3e-182 := by norm_num
  have c : (8 * 385 : ℝ) * (1.72e-93) ^ 2 < 6.5e-52 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **Relative change of the quartics and the scale window.** With `C_g = 385`, `ϑ = 11/10`,
`β₀ ≤ 1.72·10⁻⁹³` and least initial quartic `γ₄ ≥ 5.227·10⁻⁹⁶`, the second-order change
`δ = 2 C_g ϑ² β₀²/γ₄ < 5.3·10⁻⁸⁸` and the change of orders three to six
`χ = 2 ϑ² β₀² 10⁻²⁶/γ₄ < 1.4·10⁻¹¹⁶`; the window holds for every `N ≤ 10⁸⁵`. -/
theorem drift_window (β γ : ℝ) (N : ℕ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93)
    (hγ : 5.227e-96 ≤ γ) (hN : N ≤ 10 ^ 85) :
    2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ < 5.3e-88 ∧
      2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ < 1.4e-116 ∧
      ((N : ℝ) + 1) * (2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ +
        2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ) ≤ 1 / 2 ∧
      (1 + (2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ +
        2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ)) ^ (N + 1) ≤ 11 / 10 := by
  have h : β ^ 2 ≤ (1.72e-93) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) hγ
  have hδ : 2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ < 5.3e-88 := by
    rw [div_lt_iff₀ hγ0]
    have : (2 * 385 * (11 / 10) ^ 2 : ℝ) * (1.72e-93) ^ 2 < 5.3e-88 * 5.227e-96 := by norm_num
    nlinarith
  have hχ : 2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ < 1.4e-116 := by
    rw [div_lt_iff₀ hγ0]
    have : (2 * (11 / 10) ^ 2 : ℝ) * (1.72e-93) ^ 2 * (1 / 10 ^ 26) < 1.4e-116 * 5.227e-96 := by
      norm_num
    nlinarith
  have hδ0 : 0 ≤ 2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ := by positivity
  have hχ0 : 0 ≤ 2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ := by positivity
  have hN' : ((N : ℝ) + 1) ≤ 10 ^ 85 + 1 := by
    have : (N : ℝ) ≤ 10 ^ 85 := by exact_mod_cast hN
    linarith
  have hsum : ((N : ℝ) + 1) * (2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ +
        2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ) ≤ 1 / 20 := by
    have hs : 2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ +
        2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ ≤ 5.3e-88 + 1.4e-116 := by linarith
    have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    calc ((N : ℝ) + 1) * _ ≤ (10 ^ 85 + 1) * (5.3e-88 + 1.4e-116) :=
          mul_le_mul hN' hs (by positivity) (by norm_num)
      _ ≤ 1 / 20 := by norm_num
  refine ⟨hδ, hχ, by linarith, ?_⟩
  have := QEG.Gravity.Remainder.pow_le_of_mul_small
    (2 * 385 * (11 / 10) ^ 2 * β ^ 2 / γ + 2 * (11 / 10) ^ 2 * β ^ 2 * (1 / 10 ^ 26) / γ)
    (N + 1) (by positivity) (by push_cast; exact hsum)
  exact this

/-- **Two-sided quartic relation.** If every step changes a positive quartic by a relative
amount at most `η` in either direction and `n η ≤ 1/2`, then `λ₀/2 ≤ λₙ ≤ (1+η)ⁿ λ₀`. -/
theorem quartic_two_sided (lam : ℕ → ℝ) (η : ℝ) (n : ℕ) (hη : 0 ≤ η) (h0 : 0 < lam 0)
    (hlo : ∀ k, lam k * (1 - η) ≤ lam (k + 1)) (hhi : ∀ k, lam (k + 1) ≤ lam k * (1 + η))
    (hn : (n : ℝ) * η ≤ 1 / 2) :
    lam 0 / 2 ≤ lam n ∧ lam n ≤ (1 + η) ^ n * lam 0 := by
  have hη1 : η ≤ 1 / 2 ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · left
      have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have hup : ∀ k, lam k ≤ (1 + η) ^ k * lam 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hhi k
      calc lam (k + 1) ≤ lam k * (1 + η) := this
        _ ≤ (1 + η) ^ k * lam 0 * (1 + η) := by
          apply mul_le_mul_of_nonneg_right ih; linarith
        _ = (1 + η) ^ (k + 1) * lam 0 := by ring
  have hlow : ∀ k, k ≤ n → lam 0 * (1 - k * η) ≤ lam k ∧ 0 < lam k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hk' : ((k : ℝ) + 1) * η ≤ 1 / 2 := by
        have : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hk
        nlinarith
      have hηle : η ≤ 1 / 2 := by nlinarith [show (0 : ℝ) ≤ k by positivity]
      have step := hlo k
      have h1 : 0 ≤ 1 - η := by linarith
      have a : lam 0 * (1 - k * η) * (1 - η) ≤ lam k * (1 - η) :=
        mul_le_mul_of_nonneg_right ih1 h1
      have b : lam 0 * (1 - ((k : ℝ) + 1) * η) ≤ lam 0 * (1 - k * η) * (1 - η) := by
        have : 0 ≤ lam 0 * (k * η * η) := by positivity
        nlinarith
      constructor
      · push_cast; linarith
      · have : 0 < lam 0 * (1 - ((k : ℝ) + 1) * η) := by
          apply mul_pos h0; linarith
        linarith
  obtain ⟨l1, _⟩ := hlow n le_rfl
  refine ⟨?_, hup n⟩
  have : lam 0 / 2 ≤ lam 0 * (1 - n * η) := by nlinarith
  linarith

/-- **Coefficient-level mixing under the window.** `β_n = 𝒦_q κₙ⁺ c` with `κₙ⁺ ≤ ϑ γ₄` obeys
`β_n ≤ ϑ β₀`. -/
theorem beta_window (K c γ κ ϑ : ℝ) (hK : 0 ≤ K) (hc : 0 ≤ c) (hκ : κ ≤ ϑ * γ) :
    K * κ * c ≤ ϑ * (K * γ * c) := by
  have := mul_le_mul_of_nonneg_left hκ hK
  have h2 := mul_le_mul_of_nonneg_right this hc
  calc K * κ * c ≤ K * (ϑ * γ) * c := h2
    _ = ϑ * (K * γ * c) := by ring

/-- **The count of the terms of orders three to six** (Lemma S-coeff): `6⁶` assignments, `2⁶`
distributions of the derivatives, `6!` orderings, `203 · 5! · 2⁵` cumulant terms and `6!` time
integrals; the product is below `2·10¹⁸`, and with the interior factor below `10⁻⁴⁵` the orders
three to six contribute less than `10⁻²⁶ β²`. -/
theorem order_count :
    (6 ^ 6 * 2 ^ 6 * Nat.factorial 6 * (203 * Nat.factorial 5 * 2 ^ 5) * Nat.factorial 6 : ℝ)
      < 2 * 10 ^ 18 ∧ (2 * 10 ^ 18 : ℝ) * (1 / 10 ^ 45) < 1 / 10 ^ 26 := by
  simp [Nat.factorial]; norm_num

/-- **The interior factor** (Lemma S-coeff): `α_n (1 + E₀/Δ_f) + β_n/Δ_f < 10⁻⁴⁵` for
`α_n < 10⁻⁴⁷`, `E₀ < 37`, `Δ_f = 1` and `β_n ≤ 1.72·10⁻⁹³`. -/
theorem interior_factor (α β E₀ : ℝ) (hα0 : 0 ≤ α) (hα : α < 1 / 10 ^ 47) (hE0 : 0 ≤ E₀)
    (hE : E₀ < 37) (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) :
    α * (1 + E₀ / 1) + β / 1 < 1 / 10 ^ 45 := by
  rw [div_one, div_one]
  have h1 : α * (1 + E₀) < 1 / 10 ^ 47 * 38 := by
    calc α * (1 + E₀) ≤ α * 38 := mul_le_mul_of_nonneg_left (by linarith) hα0
      _ < 1 / 10 ^ 47 * 38 := mul_lt_mul_of_pos_right hα (by norm_num)
  have h2 : (1 : ℝ) / 10 ^ 47 * 38 + 1.72e-93 < 1 / 10 ^ 45 := by norm_num
  linarith

/-- **The fast ground-state energy** (Lemma S-dressed): `21√3 (1 + 10⁻⁵⁰) + 10⁻⁹⁰ < 37`. -/
theorem ground_energy_bound : 21 * Real.sqrt 3 * (1 + 1 / 10 ^ 50) + 1 / 10 ^ 90 < 37 := by
  have h3 : Real.sqrt 3 < 1.7321 := by
    rw [show (1.7321 : ℝ) = Real.sqrt (1.7321 ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith

/-- **The relative change of the Newton coupling per step** (Lemma S-coeff): `24 β² < 10⁻¹⁸³`
for `β ≤ 1.72·10⁻⁹³`. -/
theorem newton_drift (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) : 24 * β ^ 2 < 1 / 10 ^ 183 := by
  have : β ^ 2 ≤ (1.72e-93) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have h : (24 : ℝ) * (1.72e-93) ^ 2 < 1 / 10 ^ 183 := by norm_num
  linarith

end QEG.Gravity.CoeffSource
