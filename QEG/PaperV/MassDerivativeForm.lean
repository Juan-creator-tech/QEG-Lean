module

public import QEG.PaperV.GroundPerturbation

/-!
# Paper V: the mass derivative of the dressed second-order energy, with form bounds measured from the ground energy

`mass_derivative` bounds `|∂_μE₂ − 2⟨Ω₀μ, BΩ₀⟩|` with operator relative bounds `‖Xψ‖ ≤ a‖(H − E)ψ‖ + b‖ψ‖`. In the
fast block those constants carry the zero-point energy of the oscillators, which grows with the trace mass. Here the
same bound is derived from **form** bounds measured from the ground energy,

  `|⟨φ, Xχ⟩| ≤ √(a h(φ) + b‖φ‖²) √(a h(χ) + b‖χ‖²)`,   `h(ψ) = ⟨ψ, (H − E)ψ⟩`,

for `X = N` (mass operator), `X = V` (quartic) and `X = A` (first derivative of the cell quartic). The quadratic forms that occur,
`h(Ωμ)`, `h(Ω₁)`, `h(Ω₀μ)`, `h(Ω − Ω₀)` and `h` of the difference `Ωμ − Ω₀μ`, are bounded through the Taylor equations, so no
zero-point energy enters. The operator `B` only acts on the free vector `Ω₀μ` and on `Ω` (`‖BΩ₀μ‖ ≤ K_B`,
`‖BΩ‖ ≤ s_B`), and `V` enters on `Ω₀μ` only through `⟨Ω₀μ, VΩ₀μ⟩ ≤ K_V`: all are Gaussian moments of degree at
most eight.
-/

@[expose] public section

namespace QEG.PaperV.GroundPerturbation

open RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a root bound: `Δ′X² ≤ k = s²`, `t = √Δ′` give `√(a k + b X²) ≤ √(aΔ′ + b) s / t` -/
theorem root_le {k X a b Δ' s t : ℝ} (hΔ' : 0 < Δ') (ha : 0 ≤ a) (hb : 0 ≤ b) (hkX : Δ' * X ^ 2 ≤ k)
    (hs : s ^ 2 = k) (hs0 : 0 ≤ s) (ht : t ^ 2 = Δ') (ht0 : 0 < t) :
    √(a * k + b * X ^ 2) ≤ √(a * Δ' + b) * s / t := by
  have hr0 : 0 ≤ √(a * Δ' + b) := Real.sqrt_nonneg _
  have hr2 : √(a * Δ' + b) ^ 2 = a * Δ' + b := Real.sq_sqrt (by positivity)
  have hle : a * k + b * X ^ 2 ≤ (√(a * Δ' + b) * s / t) ^ 2 := by
    rw [div_pow, mul_pow, hr2, hs, ht, le_div_iff₀ hΔ']
    have := mul_le_mul_of_nonneg_left hkX hb
    nlinarith
  calc √(a * k + b * X ^ 2) ≤ √((√(a * Δ' + b) * s / t) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √(a * Δ' + b) * s / t := Real.sqrt_sq (by positivity)

/-- the quadratic solve: `Δ′X² ≤ k ≤ √(a₁k + b₁X²)√W₁ + √(a₂k + b₂X²)√W₂ + X K` gives
`X ≤ (√(a₁Δ′ + b₁)√W₁ + √(a₂Δ′ + b₂)√W₂ + K)/Δ′` -/
theorem quad_solve {k X a₁ b₁ W₁ a₂ b₂ W₂ K Δ' : ℝ} (hΔ' : 0 < Δ') (hX0 : 0 ≤ X) (ha₁ : 0 ≤ a₁)
    (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) (hK : 0 ≤ K) (hkX : Δ' * X ^ 2 ≤ k) (hk0 : 0 ≤ k)
    (hk : k ≤ √(a₁ * k + b₁ * X ^ 2) * √W₁ + √(a₂ * k + b₂ * X ^ 2) * √W₂ + X * K) :
    X ≤ (√(a₁ * Δ' + b₁) * √W₁ + √(a₂ * Δ' + b₂) * √W₂ + K) / Δ' := by
  obtain ⟨t, htd⟩ : ∃ t, t = √Δ' := ⟨_, rfl⟩
  obtain ⟨s, hsd⟩ : ∃ s, s = √k := ⟨_, rfl⟩
  have ht : t ^ 2 = Δ' := by rw [htd]; exact Real.sq_sqrt hΔ'.le
  have ht0 : 0 < t := by rw [htd]; exact Real.sqrt_pos.2 hΔ'
  have hs : s ^ 2 = k := by rw [hsd]; exact Real.sq_sqrt hk0
  have hs0 : 0 ≤ s := by rw [hsd]; exact Real.sqrt_nonneg _
  obtain ⟨r₁, hr₁⟩ : ∃ r, r = √(a₁ * Δ' + b₁) := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂⟩ : ∃ r, r = √(a₂ * Δ' + b₂) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ w, w = √W₁ := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ w, w = √W₂ := ⟨_, rfl⟩
  have e1 := root_le hΔ' ha₁ hb₁ hkX hs hs0 ht ht0
  have e2 := root_le hΔ' ha₂ hb₂ hkX hs hs0 ht ht0
  rw [← hr₁] at e1; rw [← hr₂] at e2
  rw [← hr₁, ← hr₂, ← hw₁, ← hw₂]; rw [← hw₁, ← hw₂] at hk
  have hw₁0 : 0 ≤ w₁ := by rw [hw₁]; exact Real.sqrt_nonneg _
  have hw₂0 : 0 ≤ w₂ := by rw [hw₂]; exact Real.sqrt_nonneg _
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; exact Real.sqrt_nonneg _
  have hr₂0 : 0 ≤ r₂ := by rw [hr₂]; exact Real.sqrt_nonneg _
  have htX : t * X ≤ s := by
    have : (t * X) ^ 2 ≤ s ^ 2 := by rw [mul_pow, ht, hs]; exact hkX
    exact (pow_le_pow_iff_left₀ (by positivity) hs0 (by norm_num)).1 this
  have hXt : X ≤ s / t := by rw [le_div_iff₀ ht0]; linarith
  set P := r₁ * w₁ + r₂ * w₂ + K
  have h1 : s ^ 2 ≤ s / t * P := by
    have e : s / t * P = r₁ * s / t * w₁ + r₂ * s / t * w₂ + s / t * K := by simp only [P]; ring
    rw [e, hs]
    calc k ≤ _ := hk
      _ ≤ r₁ * s / t * w₁ + r₂ * s / t * w₂ + s / t * K := by gcongr
  have h3 : s * t ≤ P := by
    rcases hs0.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; positivity
    · have h2 : s ^ 2 * t ≤ s * P := by
        have := mul_le_mul_of_nonneg_right h1 ht0.le
        have e : s / t * P * t = s * P := by field_simp
        linarith
      nlinarith
  rw [le_div_iff₀ hΔ', ← ht]
  nlinarith [mul_le_mul_of_nonneg_left htX ht0.le]

/-- **The mass derivative of the dressed second-order energy, from form bounds** (route B of the remainder
Lipschitz bound). With `W = a_N ε η + b_N ε²`, `W′ = a_V((s₀/Δ)s₀ + K_V) + b_V(s₀/Δ)²` (`K_V ≥ ⟨Ω₀μ, VΩ₀μ⟩`) and
`K₂ = mε + d_N + δE s₀/Δ`,
`|∂_μE₂ − 2⟨Ω₀μ,BΩ₀⟩| ≤ 2[((√(a_NΔ′ + b_N)√W + √(a_VΔ′ + b_V)√W′ + K₂)/Δ′ + ε s₀/Δ) s_B + K_B ε]
   + 4[√(a_A s_N²/Δ′ + b_A s_N²/Δ′²) √(a_A s_A²/Δ′ + b_A s_A²/Δ′²) + s_A (s_N/Δ′)(s_A/Δ′)]
   + 2[a_N s_A²/Δ′ + b_N s_A²/Δ′² + m s_A²/Δ′²]`. -/
theorem mass_derivative_form {H₀ V A B N : E →ₗ[ℝ] E} {Ω₀ Ω Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ Ω₀μ : E}
    {e₀ Δ Eg E₁ Eμ E₂ Exμ E₂μ Nbar Δ' : ℝ}
    (T : Taylor2 (H₀ + V) A B N Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ E₁ Eμ E₂ Exμ E₂μ) (G : Gapped H₀ Ω₀ e₀ Δ) (hΔ : 0 < Δ)
    (hΔ' : 0 < Δ') (hgap : ∀ χ, ⟪χ, Ω⟫ = 0 → Δ' * ‖χ‖ ^ 2 ≤ ⟪χ, (H₀ + V) χ - Eg • χ⟫)
    (h0μ : H₀ Ω₀μ - e₀ • Ω₀μ + (N Ω₀ - Nbar • Ω₀) = 0) (hn0 : ⟪Ω₀, Ω₀μ⟫ = 0)
    {aN bN aV bV aA bA : ℝ} (haN : 0 ≤ aN) (hbN : 0 ≤ bN) (haV : 0 ≤ aV) (hbV : 0 ≤ bV) (haA : 0 ≤ aA)
    (hbA : 0 ≤ bA)
    (hfN : ∀ φ χ, |⟪φ, N χ⟫| ≤ √(aN * ⟪φ, (H₀ + V) φ - Eg • φ⟫ + bN * ‖φ‖ ^ 2) *
      √(aN * ⟪χ, (H₀ + V) χ - Eg • χ⟫ + bN * ‖χ‖ ^ 2))
    (hfV : ∀ φ χ, |⟪φ, V χ⟫| ≤ √(aV * ⟪φ, (H₀ + V) φ - Eg • φ⟫ + bV * ‖φ‖ ^ 2) *
      √(aV * ⟪χ, (H₀ + V) χ - Eg • χ⟫ + bV * ‖χ‖ ^ 2))
    (hfA : ∀ φ χ, |⟪φ, A χ⟫| ≤ √(aA * ⟪φ, (H₀ + V) φ - Eg • φ⟫ + bA * ‖φ‖ ^ 2) *
      √(aA * ⟪χ, (H₀ + V) χ - Eg • χ⟫ + bA * ‖χ‖ ^ 2))
    {sA sB sN s₀ KV KB ε η dN m δE : ℝ} (hsA : ‖A Ω‖ ≤ sA) (hsB : ‖B Ω‖ ≤ sB) (hsN : ‖N Ω - Nbar • Ω‖ ≤ sN)
    (hs₀ : ‖N Ω₀ - Nbar • Ω₀‖ ≤ s₀) (hKV : ⟪Ω₀μ, V Ω₀μ⟫ ≤ KV) (hKB : ‖B Ω₀μ‖ ≤ KB) (hε : ‖Ω - Ω₀‖ ≤ ε)
    (hη : ‖(H₀ + V) (Ω - Ω₀) - Eg • (Ω - Ω₀)‖ ≤ η) (hdN : |Eμ - Nbar| ≤ dN) (hm : |Eμ| ≤ m)
    (hδ0 : 0 ≤ Eg - e₀) (hδE : Eg - e₀ ≤ δE) :
    |E₂μ - 2 * ⟪Ω₀μ, B Ω₀⟫| ≤
      2 * (((√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) +
            √(aV * Δ' + bV) * √(aV * (s₀ / Δ * s₀ + KV) + bV * (s₀ / Δ) ^ 2) +
            (m * ε + dN + δE * (s₀ / Δ))) / Δ' + ε * (s₀ / Δ)) * sB + KB * ε) +
      4 * (√(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) +
          sA * (sN / Δ') * (sA / Δ')) +
      2 * (aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2 + m * (sA / Δ') ^ 2) := by
  set H := H₀ + V
  have hsym : ∀ x y, ⟪x, H y - Eg • y⟫ = ⟪H x - Eg • x, y⟫ := shift_symm T
  have hΩΩμ : ⟪Ωμ, Ω⟫ = 0 := by rw [real_inner_comm]; exact T.n01
  have hΩΩ₁ : ⟪Ω₁, Ω⟫ = 0 := by rw [real_inner_comm]; exact T.n10
  have hsN0 : 0 ≤ sN := (norm_nonneg _).trans hsN
  have hsA0 : 0 ≤ sA := (norm_nonneg _).trans hsA
  have hsB0 : 0 ≤ sB := (norm_nonneg _).trans hsB
  have hs00 : 0 ≤ s₀ := (norm_nonneg _).trans hs₀
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hm0 : 0 ≤ m := (abs_nonneg _).trans hm
  have hdN0 : 0 ≤ dN := (abs_nonneg _).trans hdN
  have hKB0 : 0 ≤ KB := (norm_nonneg _).trans hKB
  have hδE0 : 0 ≤ δE := hδ0.trans hδE
  -- Hellmann–Feynman in the mass and in `X`
  have hEμ : Eμ = ⟪Ω, N Ω⟫ := by
    have p := congrArg (fun z => ⟪Ω, z⟫) T.o01
    simp only [inner_zero_right, inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, T.unit] at p
    have h0 : ⟪Ω, H Ωμ⟫ - Eg * ⟪Ω, Ωμ⟫ = 0 := by
      rw [← inner_smul_right, ← inner_sub_right, hsym, T.eigen, sub_self, inner_zero_left]
    linarith
  have hE₁ : E₁ = ⟪Ω, A Ω⟫ := by
    have p := congrArg (fun z => ⟪Ω, z⟫) T.o10
    simp only [inner_zero_right, inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, T.unit] at p
    have h0 : ⟪Ω, H Ω₁⟫ - Eg * ⟪Ω, Ω₁⟫ = 0 := by
      rw [← inner_smul_right, ← inner_sub_right, hsym, T.eigen, sub_self, inner_zero_left]
    linarith
  have hE₁b : |E₁| ≤ sA := by
    rw [hE₁]
    exact (abs_real_inner_le_norm _ _).trans (by rw [T.unit, one_mul]; exact hsA)
  -- the first-order vectors
  have eμ : H Ωμ - Eg • Ωμ = -(N Ω - Eμ • Ω) := by rw [eq_neg_iff_add_eq_zero]; exact T.o01
  have e1 : H Ω₁ - Eg • Ω₁ = -(A Ω - E₁ • Ω) := by rw [eq_neg_iff_add_eq_zero]; exact T.o10
  have hNc : ‖N Ω - Eμ • Ω‖ ≤ sN := by rw [hEμ]; exact (centred_le_any T.unit Nbar).trans hsN
  have hAc : ‖A Ω - E₁ • Ω‖ ≤ sA := by rw [hE₁]; exact (centred_le_any T.unit 0).trans (by simpa using hsA)
  have hΩμ : ‖Ωμ‖ ≤ sN / Δ' := gap_inverse hΔ' hgap hΩΩμ (by rw [eμ, norm_neg]; exact hNc)
  have hΩ₁ : ‖Ω₁‖ ≤ sA / Δ' := gap_inverse hΔ' hgap hΩΩ₁ (by rw [e1, norm_neg]; exact hAc)
  -- the shifted forms of the first-order vectors, from the Taylor equations
  have hhμ : ⟪Ωμ, H Ωμ - Eg • Ωμ⟫ ≤ sN ^ 2 / Δ' := by
    rw [eμ, inner_neg_right]
    have := (neg_le_abs ⟪Ωμ, N Ω - Eμ • Ω⟫).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hΩμ hNc (norm_nonneg _) (by positivity)))
    have e : sN / Δ' * sN = sN ^ 2 / Δ' := by ring
    linarith
  have hh1 : ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ ≤ sA ^ 2 / Δ' := by
    rw [e1, inner_neg_right]
    have := (neg_le_abs ⟪Ω₁, A Ω - E₁ • Ω⟫).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hΩ₁ hAc (norm_nonneg _) (by positivity)))
    have e : sA / Δ' * sA = sA ^ 2 / Δ' := by ring
    linarith
  -- the free first-order vector
  have hΩ₀μ : ‖Ω₀μ‖ ≤ s₀ / Δ := by
    have e : H₀ Ω₀μ - e₀ • Ω₀μ = -(N Ω₀ - Nbar • Ω₀) := by rw [eq_neg_iff_add_eq_zero]; exact h0μ
    have hg : ∀ χ, ⟪χ, Ω₀⟫ = 0 → Δ * ‖χ‖ ^ 2 ≤ ⟪χ, H₀ χ - e₀ • χ⟫ := fun χ hχ => by
      have := G.gap χ hχ
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; linarith
    exact gap_inverse hΔ hg (by rw [real_inner_comm]; exact hn0) (by rw [e, norm_neg]; exact hs₀)
  -- term 3: `2⟨Ω₁,(N − Eμ)Ω₁⟩`
  have t3 : |2 * ⟪Ω₁, N Ω₁ - Eμ • Ω₁⟫| ≤ 2 * (aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2 + m * (sA / Δ') ^ 2) := by
    set Q := aN * (sA ^ 2 / Δ') + bN * (sA / Δ') ^ 2
    have hQ0 : 0 ≤ Q := by positivity
    have hq : aN * ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ + bN * ‖Ω₁‖ ^ 2 ≤ Q := by
      have := mul_le_mul_of_nonneg_left hh1 haN
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΩ₁ 2) hbN
      linarith
    have hsq : √(aN * ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ + bN * ‖Ω₁‖ ^ 2) ≤ √Q := Real.sqrt_le_sqrt hq
    have hN1 : |⟪Ω₁, N Ω₁⟫| ≤ Q := by
      have := hfN Ω₁ Ω₁
      have hs := Real.sqrt_nonneg (aN * ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ + bN * ‖Ω₁‖ ^ 2)
      calc |⟪Ω₁, N Ω₁⟫| ≤ _ := this
        _ ≤ √Q * √Q := mul_le_mul hsq hsq hs (Real.sqrt_nonneg _)
        _ = Q := Real.mul_self_sqrt hQ0
    have hE : |⟪Ω₁, Eμ • Ω₁⟫| ≤ m * (sA / Δ') ^ 2 := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, abs_mul, abs_of_nonneg (sq_nonneg ‖Ω₁‖)]
      exact mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg Ω₁) hΩ₁ 2) (by positivity) hm0
    rw [abs_mul, abs_two, inner_sub_right]
    have := abs_sub ⟪Ω₁, N Ω₁⟫ ⟪Ω₁, Eμ • Ω₁⟫
    linarith
  -- term 2: `4⟨Ωμ,(A − E₁)Ω₁⟩`
  have t2 : |4 * ⟪Ωμ, A Ω₁ - E₁ • Ω₁⟫| ≤
      4 * (√(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) +
        sA * (sN / Δ') * (sA / Δ')) := by
    have qμ : aA * ⟪Ωμ, H Ωμ - Eg • Ωμ⟫ + bA * ‖Ωμ‖ ^ 2 ≤ aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2 := by
      have := mul_le_mul_of_nonneg_left hhμ haA
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΩμ 2) hbA
      linarith
    have q1 : aA * ⟪Ω₁, H Ω₁ - Eg • Ω₁⟫ + bA * ‖Ω₁‖ ^ 2 ≤ aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2 := by
      have := mul_le_mul_of_nonneg_left hh1 haA
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΩ₁ 2) hbA
      linarith
    have hA1 : |⟪Ωμ, A Ω₁⟫| ≤
        √(aA * (sN ^ 2 / Δ') + bA * (sN / Δ') ^ 2) * √(aA * (sA ^ 2 / Δ') + bA * (sA / Δ') ^ 2) :=
      (hfA Ωμ Ω₁).trans (mul_le_mul (Real.sqrt_le_sqrt qμ) (Real.sqrt_le_sqrt q1) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))
    have hE : |⟪Ωμ, E₁ • Ω₁⟫| ≤ sA * (sN / Δ') * (sA / Δ') := by
      rw [inner_smul_right, abs_mul, mul_assoc]
      exact mul_le_mul hE₁b ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul hΩμ hΩ₁ (norm_nonneg _) (by positivity))) (abs_nonneg _) hsA0
    rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num, inner_sub_right]
    have := abs_sub ⟪Ωμ, A Ω₁⟫ ⟪Ωμ, E₁ • Ω₁⟫
    linarith
  -- term 1: `2[⟨Ωμ,BΩ⟩ − ⟨Ω₀μ,BΩ₀⟩] = 2⟨Ωμ − Ω₀μ, BΩ⟩ + 2⟨BΩ₀μ, Ω − Ω₀⟩`
  set ε' := Ω - Ω₀
  set D := Ωμ - Ω₀μ
  have hsplit : ⟪Ωμ, B Ω⟫ - ⟪Ω₀μ, B Ω₀⟫ = ⟪D, B Ω⟫ + ⟪Ω₀μ, B ε'⟫ := by
    simp only [D, ε', map_sub, inner_sub_left, inner_sub_right]; ring
  have hBε : |⟪Ω₀μ, B ε'⟫| ≤ KB * ε := by
    rw [← T.symmB]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hKB hε (norm_nonneg _) hKB0)
  -- `(H − Eg)D = −(N − Eμ)ε′ + (Eμ − Nbar)Ω₀ − (V − (Eg − e₀))Ω₀μ`
  have hHD : H D - Eg • D = -(N ε') + -(V Ω₀μ) + (Eμ • ε' + (Eμ - Nbar) • Ω₀ + (Eg - e₀) • Ω₀μ) := by
    have eμ' := eμ
    have e0 : H₀ Ω₀μ = e₀ • Ω₀μ - (N Ω₀ - Nbar • Ω₀) := by rw [← sub_eq_zero]; rw [← h0μ]; abel
    simp only [D, ε', H, LinearMap.add_apply, map_sub] at eμ' ⊢
    have this : H₀ Ωμ + V Ωμ - Eg • Ωμ = -(N Ω - Eμ • Ω) := eμ'
    have key : H₀ Ωμ + V Ωμ - (H₀ Ω₀μ + V Ω₀μ) - Eg • (Ωμ - Ω₀μ) =
        (H₀ Ωμ + V Ωμ - Eg • Ωμ) - H₀ Ω₀μ - V Ω₀μ + Eg • Ω₀μ := by rw [smul_sub]; abel
    rw [key, this, e0]
    module
  set K₂ := m * ε + dN + δE * (s₀ / Δ)
  have hK₂0 : 0 ≤ K₂ := by positivity
  have hrest : ‖Eμ • ε' + (Eμ - Nbar) • Ω₀ + (Eg - e₀) • Ω₀μ‖ ≤ K₂ := by
    have n1 : ‖Eμ • ε'‖ ≤ m * ε := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul hm hε (norm_nonneg _) hm0
    have n2 : ‖(Eμ - Nbar) • Ω₀‖ ≤ dN := by rw [norm_smul, G.unit, mul_one, Real.norm_eq_abs]; exact hdN
    have n3 : ‖(Eg - e₀) • Ω₀μ‖ ≤ δE * (s₀ / Δ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ0]
      exact mul_le_mul hδE hΩ₀μ (norm_nonneg _) hδE0
    calc ‖Eμ • ε' + (Eμ - Nbar) • Ω₀ + (Eg - e₀) • Ω₀μ‖
        ≤ ‖Eμ • ε'‖ + ‖(Eμ - Nbar) • Ω₀‖ + ‖(Eg - e₀) • Ω₀μ‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
      _ ≤ m * ε + dN + δE * (s₀ / Δ) := by gcongr
  -- the shifted form of the free first-order vector: `h(Ω₀μ) ≤ (s₀/Δ)s₀ + K_V`
  have hh0μ : ⟪Ω₀μ, H Ω₀μ - Eg • Ω₀μ⟫ ≤ s₀ / Δ * s₀ + KV := by
    have e : H Ω₀μ - Eg • Ω₀μ = -(N Ω₀ - Nbar • Ω₀) + V Ω₀μ - (Eg - e₀) • Ω₀μ := by
      have e0 : H₀ Ω₀μ = e₀ • Ω₀μ - (N Ω₀ - Nbar • Ω₀) := by rw [← sub_eq_zero]; rw [← h0μ]; abel
      simp only [H, LinearMap.add_apply]; rw [e0]; module
    rw [e, inner_sub_right, inner_add_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have a1 := (neg_le_abs ⟪Ω₀μ, N Ω₀ - Nbar • Ω₀⟫).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hΩ₀μ hs₀ (norm_nonneg _) (by positivity)))
    have a2 := mul_nonneg hδ0 (sq_nonneg ‖Ω₀μ‖)
    linarith
  obtain ⟨W', hW'd⟩ : ∃ W', W' = aV * (s₀ / Δ * s₀ + KV) + bV * (s₀ / Δ) ^ 2 := ⟨_, rfl⟩
  have hW' : aV * ⟪Ω₀μ, H Ω₀μ - Eg • Ω₀μ⟫ + bV * ‖Ω₀μ‖ ^ 2 ≤ W' := by
    have := mul_le_mul_of_nonneg_left hh0μ haV
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΩ₀μ 2) hbV
    rw [hW'd]; linarith
  -- `D = D⊥ + ⟨Ω,D⟩Ω` with `|⟨Ω,D⟩| = |⟨ε′,Ω₀μ⟩| ≤ ε s₀/Δ`
  have hΩD : ⟪Ω, D⟫ = -⟪ε', Ω₀μ⟫ := by
    simp only [D, ε', inner_sub_right, inner_sub_left, T.n01, hn0]; ring
  set Dp := D - ⟪Ω, D⟫ • Ω
  have hDpΩ : ⟪Dp, Ω⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, T.unit, real_inner_comm]; simp
  have hHDp : H Dp - Eg • Dp = H D - Eg • D := by
    simp only [Dp]; rw [map_sub, map_smul, T.eigen, smul_sub, smul_comm Eg]; abel
  -- the shifted form of the difference: `k = h(D⊥)`
  obtain ⟨k, hkd⟩ : ∃ k, k = ⟪Dp, H Dp - Eg • Dp⟫ := ⟨_, rfl⟩
  obtain ⟨X, hXd⟩ : ∃ X, X = ‖Dp‖ := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hXd]; exact norm_nonneg _
  have hkX : Δ' * X ^ 2 ≤ k := by rw [hkd, hXd]; exact hgap Dp hDpΩ
  have hk0 : 0 ≤ k := le_trans (by positivity) hkX
  obtain ⟨W, hWd⟩ : ∃ W, W = aN * (ε * η) + bN * ε ^ 2 := ⟨_, rfl⟩
  have hW : aN * ⟪ε', H ε' - Eg • ε'⟫ + bN * ‖ε'‖ ^ 2 ≤ W := by
    have h1 : ⟪ε', H ε' - Eg • ε'⟫ ≤ ε * η :=
      (real_inner_le_norm _ _).trans (mul_le_mul hε hη (norm_nonneg _) hε0)
    have := mul_le_mul_of_nonneg_left h1 haN
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hε 2) hbN
    rw [hWd]; linarith
  have hk : k ≤ √(aN * k + bN * X ^ 2) * √W + √(aV * k + bV * X ^ 2) * √W' + X * K₂ := by
    have ek : k = -⟪Dp, N ε'⟫ + -⟪Dp, V Ω₀μ⟫ + ⟪Dp, Eμ • ε' + (Eμ - Nbar) • Ω₀ + (Eg - e₀) • Ω₀μ⟫ := by
      rw [hkd, hHDp, hHD, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right]
    have a1 : -⟪Dp, N ε'⟫ ≤ √(aN * k + bN * X ^ 2) * √W :=
      (neg_le_abs _).trans ((hfN Dp ε').trans <| by rw [← hkd, ← hXd]; exact
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW) (Real.sqrt_nonneg _)))
    have a1' : -⟪Dp, V Ω₀μ⟫ ≤ √(aV * k + bV * X ^ 2) * √W' :=
      (neg_le_abs _).trans ((hfV Dp Ω₀μ).trans <| by rw [← hkd, ← hXd]; exact
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW') (Real.sqrt_nonneg _)))
    have a2 := (real_inner_le_norm Dp (Eμ • ε' + (Eμ - Nbar) • Ω₀ + (Eg - e₀) • Ω₀μ)).trans
      (mul_le_mul_of_nonneg_left hrest (norm_nonneg Dp))
    rw [← hXd] at a2
    linarith
  -- solve: `Δ′ X ≤ √(a_NΔ′ + b_N)√W + K₂`
  have hDp : X ≤ (√(aN * Δ' + bN) * √W + √(aV * Δ' + bV) * √W' + K₂) / Δ' :=
    quad_solve hΔ' hX0 haN hbN haV hbV hK₂0 hkX hk0 hk
  have hD : ‖D‖ ≤ (√(aN * Δ' + bN) * √W + √(aV * Δ' + bV) * √W' + K₂) / Δ' + ε * (s₀ / Δ) := by
    have hpar : ‖⟪Ω, D⟫ • Ω‖ ≤ ε * (s₀ / Δ) := by
      rw [norm_smul, T.unit, mul_one, Real.norm_eq_abs, hΩD, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hε hΩ₀μ (norm_nonneg _) hε0)
    calc ‖D‖ = ‖Dp + ⟪Ω, D⟫ • Ω‖ := by simp only [Dp]; rw [sub_add_cancel]
      _ ≤ ‖Dp‖ + ‖⟪Ω, D⟫ • Ω‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hXd ▸ hDp) hpar
  subst hWd hW'd
  have t1 : |2 * (⟪Ωμ, B Ω⟫ - ⟪Ω₀μ, B Ω₀⟫)| ≤
      2 * (((√(aN * Δ' + bN) * √(aN * (ε * η) + bN * ε ^ 2) +
            √(aV * Δ' + bV) * √(aV * (s₀ / Δ * s₀ + KV) + bV * (s₀ / Δ) ^ 2) + K₂) / Δ' +
          ε * (s₀ / Δ)) * sB + KB * ε) := by
    rw [hsplit, abs_mul, abs_two]
    have a1 := (abs_real_inner_le_norm D (B Ω)).trans (mul_le_mul hD hsB (norm_nonneg _) ((norm_nonneg _).trans hD))
    have := abs_add_le ⟪D, B Ω⟫ ⟪Ω₀μ, B ε'⟫
    linarith
  -- assemble with the mixed third-order formula
  have hmix := mixed_third_order T
  have e : E₂μ - 2 * ⟪Ω₀μ, B Ω₀⟫ = 2 * (⟪Ωμ, B Ω⟫ - ⟪Ω₀μ, B Ω₀⟫) + 4 * ⟪Ωμ, A Ω₁ - E₁ • Ω₁⟫ +
      2 * ⟪Ω₁, N Ω₁ - Eμ • Ω₁⟫ := by rw [hmix]; ring
  rw [e]
  calc |2 * (⟪Ωμ, B Ω⟫ - ⟪Ω₀μ, B Ω₀⟫) + 4 * ⟪Ωμ, A Ω₁ - E₁ • Ω₁⟫ + 2 * ⟪Ω₁, N Ω₁ - Eμ • Ω₁⟫|
      ≤ |2 * (⟪Ωμ, B Ω⟫ - ⟪Ω₀μ, B Ω₀⟫)| + |4 * ⟪Ωμ, A Ω₁ - E₁ • Ω₁⟫| + |2 * ⟪Ω₁, N Ω₁ - Eμ • Ω₁⟫| :=
        abs_add_three _ _ _
    _ ≤ _ := by gcongr

end QEG.PaperV.GroundPerturbation
