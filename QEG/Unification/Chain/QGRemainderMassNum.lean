module

public import Mathlib

/-!
# The numerical bound of the mass derivative of the dressed second-order energy (Paper V, route B)

`mass_lip_numeric`: with the sizes of the dressed and free fast vacua on the flow domain (all derived in
`QGRemainderMass`: `ε ≤ 440γ`, `η ≤ 520γ`, `δE ≤ 260γ`, `s_A ≤ 160γ`, `s_B ≤ 81γ`, `s_N ≤ 24`, `s₀ ≤ 12`,
`|Eμ| ≤ 12`, `d_N ≤ 11000γ`, `K_B ≤ 1500γ`, `K_V ≤ 4·10⁵γ`, the form constants `a_N ≤ 4/3`, `b_N ≤ 26`,
`a_V ≤ 1`, `b_V ≤ 1`, `a_A ≤ 5√γ`, `b_A ≤ 80√γ`, gaps `Δ, Δ′ ≥ 0.86`), the bound of `mass_derivative_form` is at most
`γ/10`: every term is of order `γ²` or `γ^{3/2}`, and `γ ≤ 5.228·10⁻⁹⁶`.
-/

@[expose] public section

namespace QEG.Unification.Chain

/-- `√x ≤ c` from `x ≤ c²`, `c ≥ 0` -/
theorem sqrt_le_of_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

theorem mass_lip_numeric {γ g Δ Δ' aN bN aV bV aA bA sA sB sN s₀ KV KB ε η dN m δE : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (hg0 : 0 ≤ g) (hg : g ^ 2 = γ)
    (hΔ : 0.86 ≤ Δ) (hΔ' : 0.86 ≤ Δ')
    (haN0 : 0 ≤ aN) (haN : aN ≤ 4 / 3) (hbN0 : 0 ≤ bN) (hbN : bN ≤ 26)
    (haV0 : 0 ≤ aV) (haV : aV ≤ 1) (hbV0 : 0 ≤ bV) (hbV : bV ≤ 1)
    (haA0 : 0 ≤ aA) (haA : aA ≤ 5 * g) (hbA0 : 0 ≤ bA) (hbA : bA ≤ 80 * g)
    (hsA0 : 0 ≤ sA) (hsA : sA ≤ 160 * γ) (hsB0 : 0 ≤ sB) (hsB : sB ≤ 81 * γ)
    (hsN0 : 0 ≤ sN) (hsN : sN ≤ 24) (hs00 : 0 ≤ s₀) (hs0 : s₀ ≤ 12)
    (hKV0 : 0 ≤ KV) (hKV : KV ≤ 400000 * γ) (hKB0 : 0 ≤ KB) (hKB : KB ≤ 1500 * γ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 440 * γ) (hη0 : 0 ≤ η) (hη : η ≤ 520 * γ)
    (hdN0 : 0 ≤ dN) (hdN : dN ≤ 11000 * γ) (hm0 : 0 ≤ m) (hm : m ≤ 12) (hδ0 : 0 ≤ δE) (hδ : δE ≤ 260 * γ) :
    2 * (((√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
            (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ)) * sB + KB * ε) +
      4 * (√(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) +
          sA * (sN / Δ') * (sA / Δ')) +
      2 * (aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2 + m * (sA / Δ') ^ 2) ≤ γ / 10 := by
  have hΔp : 0 < Δ := by linarith
  have hΔ'p : 0 < Δ' := by linarith
  -- `1/Δ′, 1/Δ ≤ 1.17`
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / Δ' := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / Δ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hu1 : u ≤ 1.17 := by rw [hu, div_le_iff₀ hΔ'p]; linarith
  have hw1 : w ≤ 1.17 := by rw [hw, div_le_iff₀ hΔp]; linarith
  have hdu : ∀ x, x / Δ' = x * u := fun x => by rw [hu]; ring
  have hdw : ∀ x, x / Δ = x * w := fun x => by rw [hw]; ring
  have hgs : g ≤ 1e-40 := by
    by_contra hc; push_neg at hc
    have : (1e-40 : ℝ) ^ 2 < g ^ 2 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    linarith only [this, hg, hγ1]
  have hγs : γ ≤ 1e-90 := by linarith
  -- the roots
  have r1 : √(aN * Δ' + bN) ≤ 7 * Δ' := sqrt_le_of_sq (by positivity) (by
    have := mul_le_mul_of_nonneg_right haN hΔ'p.le
    nlinarith only [this, hbN, hΔ'])
  have r2 : √(aV * Δ' + bV) ≤ 2 * Δ' := sqrt_le_of_sq (by positivity) (by
    have := mul_le_mul_of_nonneg_right haV hΔ'p.le
    nlinarith only [this, hbV, hΔ'])
  have rW : √(aN * (ε * η) + bN * ε ^ 2) ≤ 2400 * γ := by
    refine sqrt_le_of_sq (by positivity) ?_
    have h1 : aN * (ε * η) ≤ 4 / 3 * (440 * γ * (520 * γ)) :=
      mul_le_mul haN (mul_le_mul hε hη hη0 (by positivity)) (by positivity) (by norm_num)
    have h2 : bN * ε ^ 2 ≤ 26 * (440 * γ) ^ 2 := mul_le_mul hbN (pow_le_pow_left₀ hε0 hε 2) (by positivity) (by norm_num)
    have hq : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith only [h1, h2, hq]
  have rV : √KV ≤ 700 * g := sqrt_le_of_sq (by positivity) (by
    have e : (700 * g) ^ 2 = 490000 * g ^ 2 := by ring
    rw [e, hg]; linarith only [hKV, hγ])
  -- term 1
  have hK2 : m * ε + dN + δE * (s₀ / Δ) ≤ 20000 * γ := by
    rw [hdw]
    have a1 : m * ε ≤ 12 * (440 * γ) := mul_le_mul hm hε hε0 (by norm_num)
    have a2 : δE * (s₀ * w) ≤ 260 * γ * (12 * 1.17) :=
      mul_le_mul hδ (mul_le_mul hs0 hw1 hw0 (by norm_num)) (by positivity) (by positivity)
    linarith only [a1, a2, hdN, hγ]
  have hbr : (√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
      (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ) ≤ 47000 * γ + 1400 * g := by
    have b1 : √(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) ≤ 7 * Δ' * (2400 * γ) :=
      mul_le_mul r1 rW (Real.sqrt_nonneg _) (by positivity)
    have b2 : √(aV * Δ' + bV) * √KV ≤ 2 * Δ' * (700 * g) := mul_le_mul r2 rV (Real.sqrt_nonneg _) (by positivity)
    have b3 : (m * ε + dN + δE * (s₀ / Δ)) / Δ' ≤ 20000 * γ * 1.17 := by
      rw [hdu]; exact mul_le_mul hK2 hu1 hu0 (by positivity)
    have b4 : ε * (s₀ / Δ) ≤ 440 * γ * (12 * 1.17) := by
      rw [hdw]; exact mul_le_mul hε (mul_le_mul hs0 hw1 hw0 (by norm_num)) (by positivity) (by positivity)
    have e : (√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
        (m * ε + dN + δE * (s₀ / Δ))) / Δ' = √(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) / Δ' +
        √(aV * Δ' + bV) * √KV / Δ' + (m * ε + dN + δE * (s₀ / Δ)) / Δ' := by ring
    have c1 : √(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) / Δ' ≤ 7 * (2400 * γ) := by
      rw [div_le_iff₀ hΔ'p]; linarith only [b1]
    have c2 : √(aV * Δ' + bV) * √KV / Δ' ≤ 2 * (700 * g) := by rw [div_le_iff₀ hΔ'p]; linarith only [b2]
    rw [e]; linarith only [c1, c2, b3, b4, hγ]
  have hbr0 : 0 ≤ (√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
      (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ) := by positivity
  have t1 : 2 * (((√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
      (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ)) * sB + KB * ε) ≤
      2 * ((47000 * γ + 1400 * g) * (81 * γ) + 1500 * γ * (440 * γ)) := by
    have k1 := mul_le_mul hbr hsB hsB0 (by positivity)
    have k2 := mul_le_mul hKB hε hε0 (by positivity)
    linarith only [k1, k2]
  -- term 2
  have hsNu : sN * u ≤ 28.08 := by
    have := mul_le_mul hsN hu1 hu0 (by norm_num); linarith only [this]
  have hsAu : sA * u ≤ 187.2 * γ := by
    have := mul_le_mul hsA hu1 hu0 (by positivity); linarith only [this]
  have X1 : aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2 ≤ 67000 * g := by
    rw [hdu, hdu]
    have e1 : sN ^ 2 * u ≤ 24 * 28.08 := by
      have := mul_le_mul hsN hsNu (by positivity) (by norm_num)
      have e : sN * (sN * u) = sN ^ 2 * u := by ring
      linarith only [this, e]
    have e2 : (sN * u) ^ 2 ≤ 28.08 ^ 2 := pow_le_pow_left₀ (by positivity) hsNu 2
    have k1 := mul_le_mul haA e1 (by positivity) (by positivity)
    have k2 := mul_le_mul hbA e2 (by positivity) (by positivity)
    linarith only [k1, k2, hg0]
  have X2 : aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2 ≤ 2960000 * g * γ ^ 2 := by
    rw [hdu, hdu]
    have e1 : sA ^ 2 * u ≤ (160 * γ) * (187.2 * γ) := by
      have := mul_le_mul hsA hsAu (by positivity) (by positivity)
      have e : sA * (sA * u) = sA ^ 2 * u := by ring
      linarith only [this, e]
    have e2 : (sA * u) ^ 2 ≤ (187.2 * γ) ^ 2 := pow_le_pow_left₀ (by positivity) hsAu 2
    have k1 := mul_le_mul haA e1 (by positivity) (by positivity)
    have k2 := mul_le_mul hbA e2 (by positivity) (by positivity)
    have e3 : 5 * g * (160 * γ * (187.2 * γ)) + 80 * g * (187.2 * γ) ^ 2 ≤ 2960000 * g * γ ^ 2 := by
      have : 0 ≤ g * γ ^ 2 := by positivity
      nlinarith only [this]
    linarith only [k1, k2, e3]
  have rX : √(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) ≤
      500000 * g * γ := by
    rw [← Real.sqrt_mul (by positivity)]
    refine sqrt_le_of_sq (by positivity) ?_
    have k := mul_le_mul X1 X2 (by positivity) (by positivity)
    have e : (500000 * g * γ) ^ 2 = 2.5e11 * (g ^ 2 * γ ^ 2) := by ring
    have e' : 67000 * g * (2960000 * g * γ ^ 2) = 198320000000 * (g ^ 2 * γ ^ 2) := by ring
    have : 0 ≤ g ^ 2 * γ ^ 2 := by positivity
    rw [e]; linarith only [k, e', this]
  have t2 : 4 * (√(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) +
      sA * (sN / Δ') * (sA / Δ')) ≤ 4 * (500000 * g * γ + 160 * γ * 28.08 * (187.2 * γ)) := by
    have k := mul_le_mul (mul_le_mul hsA hsNu (by positivity) (by positivity)) hsAu (by positivity) (by positivity)
    have e : sA * (sN / Δ') * (sA / Δ') = sA * (sN * u) * (sA * u) := by rw [hdu, hdu]
    linarith only [k, rX, e]
  -- term 3
  have t3 : 2 * (aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2 + m * (sA / Δ') ^ 2) ≤
      2 * ((4 / 3 + 26 + 12) * (187.2 * γ) ^ 2 * 1.2) := by
    rw [hdu, hdu]
    have hq : 0 ≤ γ ^ 2 := sq_nonneg γ
    have e1 : sA ^ 2 * u ≤ (187.2 * γ) ^ 2 * 1.2 := by
      have := mul_le_mul hsA hsAu (by positivity) (by positivity)
      have e : sA * (sA * u) = sA ^ 2 * u := by ring
      nlinarith only [this, e, hq]
    have e2 : (sA * u) ^ 2 ≤ (187.2 * γ) ^ 2 * 1.2 := by
      have := pow_le_pow_left₀ (by positivity) hsAu 2; nlinarith only [this, hq]
    have k1 := mul_le_mul haN e1 (by positivity) (by positivity)
    have k2 := mul_le_mul hbN e2 (by positivity) (by positivity)
    have k3 := mul_le_mul hm e2 (by positivity) (by positivity)
    linarith only [k1, k2, k3]
  -- the total
  have hγg : g * γ ≤ 1e-40 * γ := mul_le_mul_of_nonneg_right hgs hγ.le
  have hγγ : γ * γ ≤ 1e-90 * γ := mul_le_mul_of_nonneg_right hγs hγ.le
  linarith only [t1, t2, t3, hγg, hγγ, hγ]

/-- `mass_lip_numeric` with the sharper constant `γ/11` (the total is of order `10⁻⁴⁰γ`). -/
theorem mass_lip_numeric11 {γ g Δ Δ' aN bN aV bV aA bA sA sB sN s₀ KV KB ε η dN m δE : ℝ}
    (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (hg0 : 0 ≤ g) (hg : g ^ 2 = γ)
    (hΔ : 0.86 ≤ Δ) (hΔ' : 0.86 ≤ Δ')
    (haN0 : 0 ≤ aN) (haN : aN ≤ 4 / 3) (hbN0 : 0 ≤ bN) (hbN : bN ≤ 26)
    (haV0 : 0 ≤ aV) (haV : aV ≤ 1) (hbV0 : 0 ≤ bV) (hbV : bV ≤ 1)
    (haA0 : 0 ≤ aA) (haA : aA ≤ 5 * g) (hbA0 : 0 ≤ bA) (hbA : bA ≤ 80 * g)
    (hsA0 : 0 ≤ sA) (hsA : sA ≤ 160 * γ) (hsB0 : 0 ≤ sB) (hsB : sB ≤ 81 * γ)
    (hsN0 : 0 ≤ sN) (hsN : sN ≤ 24) (hs00 : 0 ≤ s₀) (hs0 : s₀ ≤ 12)
    (hKV0 : 0 ≤ KV) (hKV : KV ≤ 400000 * γ) (hKB0 : 0 ≤ KB) (hKB : KB ≤ 1500 * γ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 440 * γ) (hη0 : 0 ≤ η) (hη : η ≤ 520 * γ)
    (hdN0 : 0 ≤ dN) (hdN : dN ≤ 11000 * γ) (hm0 : 0 ≤ m) (hm : m ≤ 12) (hδ0 : 0 ≤ δE) (hδ : δE ≤ 260 * γ) :
    2 * (((√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
            (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ)) * sB + KB * ε) +
      4 * (√(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) +
          sA * (sN / Δ') * (sA / Δ')) +
      2 * (aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2 + m * (sA / Δ') ^ 2) ≤ γ / 11 := by
  have hΔp : 0 < Δ := by linarith
  have hΔ'p : 0 < Δ' := by linarith
  -- `1/Δ′, 1/Δ ≤ 1.17`
  obtain ⟨u, hu⟩ : ∃ u, u = 1 / Δ' := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = 1 / Δ := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hu1 : u ≤ 1.17 := by rw [hu, div_le_iff₀ hΔ'p]; linarith
  have hw1 : w ≤ 1.17 := by rw [hw, div_le_iff₀ hΔp]; linarith
  have hdu : ∀ x, x / Δ' = x * u := fun x => by rw [hu]; ring
  have hdw : ∀ x, x / Δ = x * w := fun x => by rw [hw]; ring
  have hgs : g ≤ 1e-40 := by
    by_contra hc; push_neg at hc
    have : (1e-40 : ℝ) ^ 2 < g ^ 2 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    linarith only [this, hg, hγ1]
  have hγs : γ ≤ 1e-90 := by linarith
  -- the roots
  have r1 : √(aN * Δ' + bN) ≤ 7 * Δ' := sqrt_le_of_sq (by positivity) (by
    have := mul_le_mul_of_nonneg_right haN hΔ'p.le
    nlinarith only [this, hbN, hΔ'])
  have r2 : √(aV * Δ' + bV) ≤ 2 * Δ' := sqrt_le_of_sq (by positivity) (by
    have := mul_le_mul_of_nonneg_right haV hΔ'p.le
    nlinarith only [this, hbV, hΔ'])
  have rW : √(aN * (ε * η) + bN * ε ^ 2) ≤ 2400 * γ := by
    refine sqrt_le_of_sq (by positivity) ?_
    have h1 : aN * (ε * η) ≤ 4 / 3 * (440 * γ * (520 * γ)) :=
      mul_le_mul haN (mul_le_mul hε hη hη0 (by positivity)) (by positivity) (by norm_num)
    have h2 : bN * ε ^ 2 ≤ 26 * (440 * γ) ^ 2 := mul_le_mul hbN (pow_le_pow_left₀ hε0 hε 2) (by positivity) (by norm_num)
    have hq : 0 ≤ γ ^ 2 := sq_nonneg γ
    nlinarith only [h1, h2, hq]
  have rV : √KV ≤ 700 * g := sqrt_le_of_sq (by positivity) (by
    have e : (700 * g) ^ 2 = 490000 * g ^ 2 := by ring
    rw [e, hg]; linarith only [hKV, hγ])
  -- term 1
  have hK2 : m * ε + dN + δE * (s₀ / Δ) ≤ 20000 * γ := by
    rw [hdw]
    have a1 : m * ε ≤ 12 * (440 * γ) := mul_le_mul hm hε hε0 (by norm_num)
    have a2 : δE * (s₀ * w) ≤ 260 * γ * (12 * 1.17) :=
      mul_le_mul hδ (mul_le_mul hs0 hw1 hw0 (by norm_num)) (by positivity) (by positivity)
    linarith only [a1, a2, hdN, hγ]
  have hbr : (√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
      (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ) ≤ 47000 * γ + 1400 * g := by
    have b1 : √(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) ≤ 7 * Δ' * (2400 * γ) :=
      mul_le_mul r1 rW (Real.sqrt_nonneg _) (by positivity)
    have b2 : √(aV * Δ' + bV) * √KV ≤ 2 * Δ' * (700 * g) := mul_le_mul r2 rV (Real.sqrt_nonneg _) (by positivity)
    have b3 : (m * ε + dN + δE * (s₀ / Δ)) / Δ' ≤ 20000 * γ * 1.17 := by
      rw [hdu]; exact mul_le_mul hK2 hu1 hu0 (by positivity)
    have b4 : ε * (s₀ / Δ) ≤ 440 * γ * (12 * 1.17) := by
      rw [hdw]; exact mul_le_mul hε (mul_le_mul hs0 hw1 hw0 (by norm_num)) (by positivity) (by positivity)
    have e : (√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
        (m * ε + dN + δE * (s₀ / Δ))) / Δ' = √(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) / Δ' +
        √(aV * Δ' + bV) * √KV / Δ' + (m * ε + dN + δE * (s₀ / Δ)) / Δ' := by ring
    have c1 : √(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) / Δ' ≤ 7 * (2400 * γ) := by
      rw [div_le_iff₀ hΔ'p]; linarith only [b1]
    have c2 : √(aV * Δ' + bV) * √KV / Δ' ≤ 2 * (700 * g) := by rw [div_le_iff₀ hΔ'p]; linarith only [b2]
    rw [e]; linarith only [c1, c2, b3, b4, hγ]
  have hbr0 : 0 ≤ (√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
      (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ) := by positivity
  have t1 : 2 * (((√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) + √(aV * Δ' + bV) * √KV +
      (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ)) * sB + KB * ε) ≤
      2 * ((47000 * γ + 1400 * g) * (81 * γ) + 1500 * γ * (440 * γ)) := by
    have k1 := mul_le_mul hbr hsB hsB0 (by positivity)
    have k2 := mul_le_mul hKB hε hε0 (by positivity)
    linarith only [k1, k2]
  -- term 2
  have hsNu : sN * u ≤ 28.08 := by
    have := mul_le_mul hsN hu1 hu0 (by norm_num); linarith only [this]
  have hsAu : sA * u ≤ 187.2 * γ := by
    have := mul_le_mul hsA hu1 hu0 (by positivity); linarith only [this]
  have X1 : aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2 ≤ 67000 * g := by
    rw [hdu, hdu]
    have e1 : sN ^ 2 * u ≤ 24 * 28.08 := by
      have := mul_le_mul hsN hsNu (by positivity) (by norm_num)
      have e : sN * (sN * u) = sN ^ 2 * u := by ring
      linarith only [this, e]
    have e2 : (sN * u) ^ 2 ≤ 28.08 ^ 2 := pow_le_pow_left₀ (by positivity) hsNu 2
    have k1 := mul_le_mul haA e1 (by positivity) (by positivity)
    have k2 := mul_le_mul hbA e2 (by positivity) (by positivity)
    linarith only [k1, k2, hg0]
  have X2 : aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2 ≤ 2960000 * g * γ ^ 2 := by
    rw [hdu, hdu]
    have e1 : sA ^ 2 * u ≤ (160 * γ) * (187.2 * γ) := by
      have := mul_le_mul hsA hsAu (by positivity) (by positivity)
      have e : sA * (sA * u) = sA ^ 2 * u := by ring
      linarith only [this, e]
    have e2 : (sA * u) ^ 2 ≤ (187.2 * γ) ^ 2 := pow_le_pow_left₀ (by positivity) hsAu 2
    have k1 := mul_le_mul haA e1 (by positivity) (by positivity)
    have k2 := mul_le_mul hbA e2 (by positivity) (by positivity)
    have e3 : 5 * g * (160 * γ * (187.2 * γ)) + 80 * g * (187.2 * γ) ^ 2 ≤ 2960000 * g * γ ^ 2 := by
      have : 0 ≤ g * γ ^ 2 := by positivity
      nlinarith only [this]
    linarith only [k1, k2, e3]
  have rX : √(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) ≤
      500000 * g * γ := by
    rw [← Real.sqrt_mul (by positivity)]
    refine sqrt_le_of_sq (by positivity) ?_
    have k := mul_le_mul X1 X2 (by positivity) (by positivity)
    have e : (500000 * g * γ) ^ 2 = 2.5e11 * (g ^ 2 * γ ^ 2) := by ring
    have e' : 67000 * g * (2960000 * g * γ ^ 2) = 198320000000 * (g ^ 2 * γ ^ 2) := by ring
    have : 0 ≤ g ^ 2 * γ ^ 2 := by positivity
    rw [e]; linarith only [k, e', this]
  have t2 : 4 * (√(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) +
      sA * (sN / Δ') * (sA / Δ')) ≤ 4 * (500000 * g * γ + 160 * γ * 28.08 * (187.2 * γ)) := by
    have k := mul_le_mul (mul_le_mul hsA hsNu (by positivity) (by positivity)) hsAu (by positivity) (by positivity)
    have e : sA * (sN / Δ') * (sA / Δ') = sA * (sN * u) * (sA * u) := by rw [hdu, hdu]
    linarith only [k, rX, e]
  -- term 3
  have t3 : 2 * (aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2 + m * (sA / Δ') ^ 2) ≤
      2 * ((4 / 3 + 26 + 12) * (187.2 * γ) ^ 2 * 1.2) := by
    rw [hdu, hdu]
    have hq : 0 ≤ γ ^ 2 := sq_nonneg γ
    have e1 : sA ^ 2 * u ≤ (187.2 * γ) ^ 2 * 1.2 := by
      have := mul_le_mul hsA hsAu (by positivity) (by positivity)
      have e : sA * (sA * u) = sA ^ 2 * u := by ring
      nlinarith only [this, e, hq]
    have e2 : (sA * u) ^ 2 ≤ (187.2 * γ) ^ 2 * 1.2 := by
      have := pow_le_pow_left₀ (by positivity) hsAu 2; nlinarith only [this, hq]
    have k1 := mul_le_mul haN e1 (by positivity) (by positivity)
    have k2 := mul_le_mul hbN e2 (by positivity) (by positivity)
    have k3 := mul_le_mul hm e2 (by positivity) (by positivity)
    linarith only [k1, k2, k3]
  -- the total
  have hγg : g * γ ≤ 1e-40 * γ := mul_le_mul_of_nonneg_right hgs hγ.le
  have hγγ : γ * γ ≤ 1e-90 * γ := mul_le_mul_of_nonneg_right hγs hγ.le
  linarith only [t1, t2, t3, hγg, hγγ, hγ]


end QEG.Unification.Chain
