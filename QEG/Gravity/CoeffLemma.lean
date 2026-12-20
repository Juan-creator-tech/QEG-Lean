module

public import QEG.Gravity.CoeffSource
public import QEG.Gravity.CoeffSecondOrder
public import QEG.Gravity.SchurSandwich

/-!
# The dressed fast vacuum and the generated coefficients at the carrier point

The arithmetic of Lemma S-dressed and the assembly of Lemma S-coeff of the Supplementary
Material, on top of the operator bound `coeff_second_order`.

* `alpha_carrier`: `α_n = C_* κ_n⁺ / (2 (κ_n⁻)^{1/2} Δ_f) ≤ 5.4·10⁻⁴⁸ < 10⁻⁴⁷` under the window.
* `U2_carrier`: `U₂(κ_n⁻) = (8 n_s / κ_n⁻)^{1/2} < 5·10⁴⁸`.
* `eta_carrier`: the relative form bound of the vertex, `η_b < 10⁻¹⁹`.
* `beta_le_BN`: the coefficient-level mixing `β_n` is at most the mixing bound `B_n`.
* `chain_bound`: a product of `c ≥ 1` chains with `k ≥ 3` factors is at most `ε β² + β⁴`.
* `generated_coeff_bound` (Lemma S-coeff): every generated coefficient of a monomial of degree at
  most six with at most six derivatives is bounded by `C_g β_n²`, `C_g = 385`.
-/

@[expose] public section

namespace QEG.Gravity.CoeffLemma

open Real QEG.Gravity

/-- **The form bound of the vertex** (Lemma S-dressed (e)): with `C_* = 3`, `Δ_f = 1`,
`κ_n⁺ ≤ (11/10) γ₄`, `κ_n⁻ ≥ γ₄/2` and `γ₄ ∈ [5.227, 5.228]·10⁻⁹⁶`,
`α_n = C_* κ_n⁺/(2 (κ_n⁻)^{1/2} Δ_f) ≤ 5.4·10⁻⁴⁸`, in particular `α_n < 10⁻⁴⁷`. -/
theorem alpha_carrier (γ κp κm : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96)
    (_hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * γ) (hκm : γ / 2 ≤ κm) :
    3 * κp / (2 * Real.sqrt κm * 1) ≤ 5.4e-48 ∧ 3 * κp / (2 * Real.sqrt κm * 1) < 1 / 10 ^ 47 := by
  have hs : (1.6e-48 : ℝ) ≤ Real.sqrt κm := by
    rw [show (1.6e-48 : ℝ) = Real.sqrt ((1.6e-48) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hpos : 0 < 2 * Real.sqrt κm * 1 := by nlinarith
  have h1 : 3 * κp / (2 * Real.sqrt κm * 1) ≤ 5.4e-48 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  exact ⟨h1, lt_of_le_of_lt h1 (by norm_num)⟩

/-- **The retained moment on the ground window**: `U₂(κ) = (8 n_s/κ)^{1/2}` with `n_s = 8` and
`κ ≥ γ₄/2` is below `5·10⁴⁸`. -/
theorem U2_carrier (γ κm : ℝ) (hγ1 : 5.227e-96 ≤ γ) (hκm : γ / 2 ≤ κm) :
    Mixing.U2 1 64 κm < 5e48 := by
  unfold Mixing.U2
  have hκ0 : 0 < κm := by linarith
  rw [one_div_one, one_mul]
  rw [show (5e48 : ℝ) = Real.sqrt ((5e48) ^ 2) by rw [Real.sqrt_sq]; norm_num]
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_iff₀ hκ0]
  nlinarith

/-- **The relative form bound of the vertex** (Section S2.3): with `α_n ≤ 5.4·10⁻⁴⁸`,
`U₂ < 5·10⁴⁸`, `κ_n⁺ ≤ (11/10)·5.228·10⁻⁹⁶` and `‖𝒢₀^{1/2} H_f' 𝒢₀^{1/2}‖ ≤ (1+E₀)/Δ_b < 38`,
the six vertices of degree one contribute less than `10⁻²¹`, the twenty-one of degree two less than
`3·10⁻⁴⁴`, and `η_b < 10⁻¹⁹`. -/
theorem eta_carrier (α U κp G : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 5.4e-48) (hU0 : 0 ≤ U) (hU : U < 5e48)
    (hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * 5.228e-96) (_hG0 : 0 ≤ G) (hG : G < 38) :
    6 * 3 * Real.sqrt U * α < 1 / 10 ^ 21 ∧
      21 * 12 * U * (3 / 8 * 3 ^ 2 * κp) < 3e-44 ∧
      G * (6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp)) < 1 / 10 ^ 19 := by
  have hsU : Real.sqrt U ≤ 2.2361e24 := by
    rw [show (2.2361e24 : ℝ) = Real.sqrt ((2.2361e24) ^ 2) by rw [Real.sqrt_sq]; norm_num]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs0 : 0 ≤ Real.sqrt U := Real.sqrt_nonneg U
  have h1 : 6 * 3 * Real.sqrt U * α < 1 / 10 ^ 21 := by
    have : Real.sqrt U * α ≤ 2.2361e24 * 5.4e-48 := mul_le_mul hsU hα hα0 (by norm_num)
    nlinarith
  have h2 : 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp) < 3e-44 := by
    have : U * κp ≤ 5e48 * (11 / 10 * 5.228e-96) := mul_le_mul hU.le hκp hκp0 (by norm_num)
    nlinarith
  refine ⟨h1, h2, ?_⟩
  have hsum0 : 0 ≤ 6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp) := by positivity
  calc G * _ ≤ 38 * (6 * 3 * Real.sqrt U * α + 21 * 12 * U * (3 / 8 * 3 ^ 2 * κp)) :=
        mul_le_mul_of_nonneg_right hG.le hsum0
    _ < 38 * (1 / 10 ^ 21 + 3e-44) := by gcongr
    _ < 1 / 10 ^ 19 := by norm_num

/-- **The coefficient-level mixing is below the mixing bound**: `β_n = 𝒦_q κ_n⁺ Y₃/√8 ≤ B_n`
whenever the retained moment `U₂(κ_n⁻)` is at least one. -/
theorem beta_le_BN (K Y2 Y3 Y4 c nN κp κm : ℝ) (hK : 0 ≤ K) (hY2 : 0 ≤ Y2) (hY3 : 0 ≤ Y3)
    (hY4 : 0 ≤ Y4) (hκp : 0 ≤ κp) (hU : 1 ≤ Mixing.U2 c nN κm) :
    K * κp * (Y3 / Real.sqrt 8) ≤ Mixing.BN K Y2 Y3 Y4 c nN κp κm := by
  unfold Mixing.BN
  simp only [Nat.cast_ofNat]
  have hsU : 1 ≤ Real.sqrt (Mixing.U2 c nN κm) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hU
  have h8 : 0 < Real.sqrt 8 := by positivity
  have hY : Y3 / Real.sqrt 8 ≤ Y4 / 4 + 3 * Y2 * Mixing.U2 c nN κm / 16 +
      Y3 * Real.sqrt (Mixing.U2 c nN κm) / Real.sqrt 8 := by
    have a : Y3 / Real.sqrt 8 ≤ Y3 * Real.sqrt (Mixing.U2 c nN κm) / Real.sqrt 8 := by
      apply div_le_div_of_nonneg_right _ h8.le
      nlinarith
    have b : 0 ≤ Y4 / 4 := by positivity
    have c' : 0 ≤ 3 * Y2 * Mixing.U2 c nN κm / 16 := by
      have : 0 ≤ Mixing.U2 c nN κm := by linarith
      positivity
    linarith
  calc K * κp * (Y3 / Real.sqrt 8) ≤ K * κp * (Y4 / 4 + 3 * Y2 * Mixing.U2 c nN κm / 16 +
        Y3 * Real.sqrt (Mixing.U2 c nN κm) / Real.sqrt 8) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ = κp * K * (Y4 / 4 + 3 * Y2 * Mixing.U2 c nN κm / 16 +
        Y3 * Real.sqrt (Mixing.U2 c nN κm) / Real.sqrt 8) := by ring

/-- **A product of chains** (Lemma S-coeff, orders three to six): `c ≥ 1` chains with `k ≥ 3`
factors in all have `2c` ends and `k - 2c` interior factors; with ends bounded by `β` and interior
factors by `ε`, both at most one, the product is at most `ε β² + β⁴`. -/
theorem chain_bound (β ε : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (c k : ℕ) (hc : 1 ≤ c) (hk : 3 ≤ k) (h2c : 2 * c ≤ k) :
    β ^ (2 * c) * ε ^ (k - 2 * c) ≤ ε * β ^ 2 + β ^ 4 := by
  have hb2 : 0 ≤ β ^ 2 := by positivity
  have hb4 : 0 ≤ β ^ 4 := by positivity
  rcases Nat.eq_or_lt_of_le hc with h1 | h2
  · subst h1
    have hk1 : 1 ≤ k - 2 * 1 := by omega
    have : ε ^ (k - 2 * 1) ≤ ε := by
      calc ε ^ (k - 2 * 1) ≤ ε ^ 1 := pow_le_pow_of_le_one hε0 hε1 hk1
        _ = ε := pow_one ε
    have e : β ^ (2 * 1) = β ^ 2 := by norm_num
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left this hb2]
  · have hb : β ^ (2 * c) ≤ β ^ 4 := pow_le_pow_of_le_one hβ0 hβ1 (by omega)
    have he : ε ^ (k - 2 * c) ≤ 1 := pow_le_one₀ hε0 hε1
    have := mul_le_mul hb he (by positivity) hb4
    nlinarith [mul_nonneg hε0 hb2]

/-- **The coefficients of the generated operator** (Lemma S-coeff, `C_g = 385`). A coefficient of a
monomial of degree at most six with `2j ≤ 6` derivatives is the second-order part
`∑ᵢ wᵢ ⟪uᵢ, L^{-2j-1} vᵢ⟫` (Leibniz weights and orderings of total weight at most `6·4^j`, vacuum
norms `‖uᵢ‖, ‖vᵢ‖ ≤ β`, gap `Δ ≥ 1 - 10⁻²⁰` of the fast operator on the range of `Q`) plus the
orders three to six, a sum of at most `2·10¹⁸` products of chains, each bounded by `ε β² + β⁴`
with the interior factor `ε < 10⁻⁴⁵`. For `β ≤ 1.72·10⁻⁹³` it is at most `385 β²`. -/
theorem generated_coeff_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : E →L[ℝ] E) {Δ β ε : ℝ} (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (hLR : ∀ y, L (R y) = y)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) (hε0 : 0 ≤ ε) (hε : ε < 1 / 10 ^ 45)
    (j : ℕ) (hj : j ≤ 3) {m : ℕ} (w : Fin m → ℝ) (u v : Fin m → E)
    (hw : ∑ i, |w i| ≤ 6 * 4 ^ j) (hu : ∀ i, ‖u i‖ ≤ β) (hv : ∀ i, ‖v i‖ ≤ β)
    {ι : Type*} (T : Finset ι) (hT : (T.card : ℝ) ≤ 2 * 10 ^ 18) (h : ι → ℝ)
    (hh : ∀ t ∈ T, |h t| ≤ ε * β ^ 2 + β ^ 4) :
    |∑ i, w i * inner ℝ (u i) ((R ^ (2 * j + 1)) (v i)) + ∑ t ∈ T, h t| ≤ 385 * β ^ 2 := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le (by norm_num) hΔ
  have hc : ∀ i, |inner ℝ (u i) ((R ^ (2 * j + 1)) (v i))| ≤ β ^ 2 / Δ ^ (2 * j + 1) :=
    fun i => CoeffSecondOrder.coeff_second_order L R hΔ0 hgap hLR _ _ (hu i) (hv i) j
  obtain ⟨hcc, -⟩ := CoeffSource.coeff_constant Δ hΔ j hj
  have hpow : 0 < Δ ^ (2 * j + 1) := pow_pos hΔ0 _
  have h2 : |∑ i, w i * inner ℝ (u i) ((R ^ (2 * j + 1)) (v i))| ≤ 384.0001 * β ^ 2 := by
    calc |∑ i, w i * inner ℝ (u i) ((R ^ (2 * j + 1)) (v i))|
        ≤ ∑ i, |w i| * (β ^ 2 / Δ ^ (2 * j + 1)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hc i) (abs_nonneg _)
      _ = (∑ i, |w i|) * (β ^ 2 / Δ ^ (2 * j + 1)) := by rw [Finset.sum_mul]
      _ ≤ 6 * 4 ^ j * (β ^ 2 / Δ ^ (2 * j + 1)) :=
          mul_le_mul_of_nonneg_right hw (by positivity)
      _ = 6 * 4 ^ j / Δ ^ (2 * j + 1) * β ^ 2 := by ring
      _ ≤ 384.0001 * β ^ 2 := mul_le_mul_of_nonneg_right hcc (by positivity)
  have hb2 : β ^ 2 ≤ (1.72e-93) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
  have hb4 : β ^ 4 ≤ (1.72e-93) ^ 2 * β ^ 2 := by
    have : β ^ 4 = β ^ 2 * β ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hb2 (by positivity)
  have hhigh : |∑ t ∈ T, h t| ≤ 1 / 10 ^ 26 * β ^ 2 := by
    calc |∑ t ∈ T, h t| ≤ ∑ t ∈ T, |h t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ T, (ε * β ^ 2 + β ^ 4) := Finset.sum_le_sum hh
      _ = T.card * (ε * β ^ 2 + β ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * 10 ^ 18 * (1 / 10 ^ 45 * β ^ 2 + (1.72e-93) ^ 2 * β ^ 2) := by
          apply mul_le_mul hT _ (by positivity) (by norm_num)
          have : ε * β ^ 2 ≤ 1 / 10 ^ 45 * β ^ 2 :=
            mul_le_mul_of_nonneg_right hε.le (by positivity)
          linarith
      _ ≤ 1 / 10 ^ 26 * β ^ 2 := by
          have e : (2 * 10 ^ 18 * (1 / 10 ^ 45 + (1.72e-93 : ℝ) ^ 2)) ≤ 1 / 10 ^ 26 := by norm_num
          nlinarith [sq_nonneg β]
  calc |_ + _| ≤ |∑ i, w i * inner ℝ (u i) ((R ^ (2 * j + 1)) (v i))| + |∑ t ∈ T, h t| :=
        abs_add_le _ _
    _ ≤ 384.0001 * β ^ 2 + 1 / 10 ^ 26 * β ^ 2 := add_le_add h2 hhigh
    _ ≤ 385 * β ^ 2 := by nlinarith [sq_nonneg β]

/-- **Lemma S-coeff, composed with the vertex bounds at the carrier point.** As
`generated_coeff_bound`, with the interior factor `ε = α_n (1 + E₀/Δ_f) + β_n/Δ_f` built from the
form bound `α_n = C_* κ_n⁺/(2 (κ_n⁻)^{1/2})` of the window and `E₀ < 37`, the number of terms of
orders three to six bounded by `6⁶ · 2⁶ · 6! · (203 · 5! · 2⁵) · 6!`, and each such term a product of
`c ≥ 1` chains with `k ≥ 3` factors, `|h| ≤ β^{2c} ε^{k-2c}`. -/
theorem generated_coeff_carrier {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L R : E →L[ℝ] E) {Δ β γ κp κm E₀ : ℝ} (hΔ : 1 - 1 / 10 ^ 20 ≤ Δ)
    (hgap : ∀ x, Δ * ‖x‖ ^ 2 ≤ inner ℝ (L x) x) (hLR : ∀ y, L (R y) = y)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1.72e-93) (hγ1 : 5.227e-96 ≤ γ) (hγ2 : γ ≤ 5.228e-96)
    (hκp0 : 0 ≤ κp) (hκp : κp ≤ 11 / 10 * γ) (hκm : γ / 2 ≤ κm) (hE0 : 0 ≤ E₀) (hE : E₀ < 37)
    (j : ℕ) (hj : j ≤ 3) {m : ℕ} (w : Fin m → ℝ) (u v : Fin m → E)
    (hw : ∑ i, |w i| ≤ 6 * 4 ^ j) (hu : ∀ i, ‖u i‖ ≤ β) (hv : ∀ i, ‖v i‖ ≤ β)
    {ι : Type*} (T : Finset ι)
    (hT : (T.card : ℝ) ≤ 6 ^ 6 * 2 ^ 6 * Nat.factorial 6 * (203 * Nat.factorial 5 * 2 ^ 5) *
      Nat.factorial 6) (h : ι → ℝ) (c k : ι → ℕ) (hc : ∀ t ∈ T, 1 ≤ c t) (hk : ∀ t ∈ T, 3 ≤ k t)
    (hck : ∀ t ∈ T, 2 * c t ≤ k t)
    (hh : ∀ t ∈ T, |h t| ≤ β ^ (2 * c t) *
      (3 * κp / (2 * Real.sqrt κm * 1) * (1 + E₀ / 1) + β / 1) ^ (k t - 2 * c t)) :
    |∑ i, w i * inner ℝ (u i) ((R ^ (2 * j + 1)) (v i)) + ∑ t ∈ T, h t| ≤ 385 * β ^ 2 := by
  set ε := 3 * κp / (2 * Real.sqrt κm * 1) * (1 + E₀ / 1) + β / 1 with hεdef
  obtain ⟨-, hα⟩ := alpha_carrier γ κp κm hγ1 hγ2 hκp0 hκp hκm
  have hα0 : 0 ≤ 3 * κp / (2 * Real.sqrt κm * 1) := by positivity
  have hε : ε < 1 / 10 ^ 45 := CoeffSource.interior_factor _ β E₀ hα0 hα hE0 hE hβ0 hβ
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨hcount, -⟩ := CoeffSource.order_count
  refine generated_coeff_bound L R hΔ hgap hLR hβ0 hβ hε0 hε j hj w u v hw hu hv T
    (by linarith) h fun t ht => (hh t ht).trans ?_
  exact chain_bound β ε hβ0 (by linarith) hε0 (by linarith) (c t) (k t) (hc t ht) (hk t ht)
    (hck t ht)

end QEG.Gravity.CoeffLemma
