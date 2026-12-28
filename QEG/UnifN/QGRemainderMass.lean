module

public import QEG.UnifN.QGRemainderDressed
public import QEG.Unification.Chain.QGRemainderMassNum
public import QEG.PaperV.MassDerivativeForm
public import QEG.PaperVN.FastDomination

/-!
# The mass derivative of the higher-order part at one point of the flow domain (Paper V, route B)

At given masses, with the dressed and free fast vacua realized as in `remainder_dressed` (multiplication operators,
Gaussian law `P` of the free vacuum, law `Q` of the dressed one, Hargé's comparison for convex even functions, the
per-cell moments `⟨|y_c|^{2k}⟩ = 6·8⋯(4+2k) 𝔳^k`), with the form realization of `FastForm` (oscillator bound mode by
mode, frequencies `≥ √(1+m)`, 42 fast modes), the positivity of the ground states, and the free vector
`Ω₀μ = ρΩ₀`, the mass derivative of the free vacuum (`|ρ| ≤ Ysq/(4√(1+m)) + 35/(8(1+m))`):

  `|∂_μE₂ − 2⟨Ω₀μ, BΩ₀⟩| ≤ γ/10`   (`mass_lip_point`),

that is, `|∂_μ r| ≤ 1/10` for the higher-order part `γ r = E₂ − ⟨Ω₀, BΩ₀⟩`. Every input of `mass_derivative_form` is
derived here: the closeness of the vacua (`ground_closeness`, `ground_energy_window`), the sizes of `AΩ`, `BΩ`, `NΩ`,
`NΩ₀` (Hargé and the moments), `‖BΩ₀μ‖` and `⟨Ω₀μ, VΩ₀μ⟩` (moments of degree at most eight), and the form constants
(`form_dom`, `form_V`, `H1_dom` with `t = √γ`).
-/

@[expose] public section

namespace QEG.UnifN

open QEG.Unification.Chain

open MeasureTheory Matrix RealInnerProductSpace QEG.PaperVN.FastSector QEG.PaperV.GroundPerturbation
open QEG.PaperV.Partials

/-! ## Pointwise bounds -/

theorem ysqR_cells (y : Fin 8 → Fin 6 → ℝ) : QEG.PaperV.FastRealization.Ysq y = ∑ c, cellSq (y c) := by
  unfold QEG.PaperV.FastRealization.Ysq cellSq
  exact Finset.sum_congr rfl fun c _ => by simp [dotProduct, sq]

theorem ysqS_cells (y : Fin 8 → Fin 6 → ℝ) : QEG.PaperVN.FastSector.Ysq y = ∑ c, cellSq (y c) := rfl

theorem cells_sq_le (n : Fin 8 → ℝ) : (∑ c, n c) ^ 2 ≤ 8 * ∑ c, n c ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := n)
  simpa using this

theorem cells_four_le (n : Fin 8 → ℝ) : (∑ c, n c) ^ 4 ≤ 512 * ∑ c, n c ^ 4 := by
  have h1 := cells_sq_le n
  have h2 := cells_sq_le (fun c => n c ^ 2)
  have h0 : 0 ≤ (∑ c, n c) ^ 2 := sq_nonneg _
  have e : (∑ c, n c) ^ 4 = ((∑ c, n c) ^ 2) ^ 2 := by ring
  have e2 : ∀ c, (n c ^ 2) ^ 2 = n c ^ 4 := fun c => by ring
  simp only [e2] at h2
  rw [e]
  calc ((∑ c, n c) ^ 2) ^ 2 ≤ (8 * ∑ c, n c ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 64 * (∑ c, n c ^ 2) ^ 2 := by ring
    _ ≤ 64 * (8 * ∑ c, n c ^ 4) := by gcongr
    _ = 512 * ∑ c, n c ^ 4 := by ring

/-- the square of the mass operator against the cell moments -/
theorem nf_sq_pt {Nf : (Fin 8 → Fin 6 → ℝ) → ℝ} (hN : ∀ y, |Nf y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y)
    (y : Fin 8 → Fin 6 → ℝ) : Nf y ^ 2 ≤ 2 * ∑ c, cellSq (y c) ^ 2 := by
  have h := hN y
  rw [ysqR_cells] at h
  have h0 : 0 ≤ ∑ c, cellSq (y c) := Finset.sum_nonneg fun c _ => cellSq_nonneg _
  have hs := cells_sq_le (fun c => cellSq (y c))
  have : Nf y ^ 2 ≤ (1 / 2 * ∑ c, cellSq (y c)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith

/-- `ρ² ≤ Ysq²/6 + 69` -/
theorem rho_sq_pt {m : ℝ} (hm : -(1 / 4) ≤ m) {ρ : (Fin 8 → Fin 6 → ℝ) → ℝ}
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    (y : Fin 8 → Fin 6 → ℝ) : ρ y ^ 2 ≤ (∑ c, cellSq (y c)) ^ 2 / 6 + 69 := by
  have h := hρ y
  rw [ysqR_cells] at h
  set Y := ∑ c, cellSq (y c)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun c _ => cellSq_nonneg _
  have h1m : (3 / 4 : ℝ) ≤ 1 + m := by linarith
  have hs : (1 + m) = √(1 + m) ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hsp : 0 < √(1 + m) := Real.sqrt_pos.2 (by linarith)
  set a := Y / (4 * √(1 + m))
  set b := 35 / (8 * (1 + m))
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have ha2 : a ^ 2 ≤ Y ^ 2 / 12 := by
    simp only [a]; rw [div_pow, mul_pow, ← hs, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb : b ≤ 35 / 6 := by
    simp only [b]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hb2 : b ^ 2 ≤ (35 / 6) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have : ρ y ^ 2 ≤ (a + b) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg (a - b)]

/-- `(H₂ρ)² ≤ γ²(1000 Σ|y_c|⁸ + 6300 Σ|y_c|⁴)` -/
theorem B_rho_pt (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    {m : ℝ} (hm : -(1 / 4) ≤ m) {ρ : (Fin 8 → Fin 6 → ℝ) → ℝ}
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    (y : Fin 8 → Fin 6 → ℝ) :
    (H2 κ γ e y * ρ y) ^ 2 ≤ γ ^ 2 * (1000 * ∑ c, cellSq (y c) ^ 4 + 6300 * ∑ c, cellSq (y c) ^ 2) := by
  have hH := H2_bound κ γ h0 h3 hγ e he y
  rw [ysqS_cells] at hH
  have hr := rho_sq_pt hm hρ y
  set Y := ∑ c, cellSq (y c)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun c _ => cellSq_nonneg _
  have hH2 : H2 κ γ e y ^ 2 ≤ (27 * γ / 8 * Y) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hH 2
  have h4 := cells_four_le (fun c => cellSq (y c))
  have h2 := cells_sq_le (fun c => cellSq (y c))
  rw [mul_pow]
  calc H2 κ γ e y ^ 2 * ρ y ^ 2 ≤ (27 * γ / 8 * Y) ^ 2 * (Y ^ 2 / 6 + 69) :=
        mul_le_mul hH2 hr (sq_nonneg _) (by positivity)
    _ = γ ^ 2 * (729 / 384 * Y ^ 4 + 729 * 69 / 64 * Y ^ 2) := by ring
    _ ≤ γ ^ 2 * (729 / 384 * (512 * ∑ c, cellSq (y c) ^ 4) + 729 * 69 / 64 * (8 * ∑ c, cellSq (y c) ^ 2)) := by
        gcongr
    _ ≤ γ ^ 2 * (1000 * ∑ c, cellSq (y c) ^ 4 + 6300 * ∑ c, cellSq (y c) ^ 2) := by
        have a : 0 ≤ ∑ c, cellSq (y c) ^ 4 := Finset.sum_nonneg fun c _ => by positivity
        have b : 0 ≤ ∑ c, cellSq (y c) ^ 2 := Finset.sum_nonneg fun c _ => by positivity
        nlinarith [mul_nonneg (sq_nonneg γ) a, mul_nonneg (sq_nonneg γ) b]

/-- `V₀ρ² ≤ γ(200 Σ|y_c|⁸ + 1300 Σ|y_c|⁴)` -/
theorem V_rho_pt (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 ≤ γ) {m : ℝ} (hm : -(1 / 4) ≤ m)
    {ρ : (Fin 8 → Fin 6 → ℝ) → ℝ}
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    (y : Fin 8 → Fin 6 → ℝ) :
    V0 κ γ y * ρ y ^ 2 ≤ γ * (200 * ∑ c, cellSq (y c) ^ 4 + 1300 * ∑ c, cellSq (y c) ^ 2) := by
  have hV := V0_bound κ γ h0 h3 hγ y
  rw [ysqS_cells, abs_of_nonneg (QEG.PaperVN.FastRealization.V0_nonneg κ γ hγ y)] at hV
  have hr := rho_sq_pt hm hρ y
  set Y := ∑ c, cellSq (y c)
  have h4 := cells_four_le (fun c => cellSq (y c))
  have h2 := cells_sq_le (fun c => cellSq (y c))
  calc V0 κ γ y * ρ y ^ 2 ≤ 9 * γ / 4 * Y ^ 2 * (Y ^ 2 / 6 + 69) :=
        mul_le_mul hV hr (sq_nonneg _) (by positivity)
    _ = γ * (3 / 8 * Y ^ 4 + 621 / 4 * Y ^ 2) := by ring
    _ ≤ γ * (3 / 8 * (512 * ∑ c, cellSq (y c) ^ 4) + 621 / 4 * (8 * ∑ c, cellSq (y c) ^ 2)) := by gcongr
    _ ≤ γ * (200 * ∑ c, cellSq (y c) ^ 4 + 1300 * ∑ c, cellSq (y c) ^ 2) := by
        have a : 0 ≤ ∑ c, cellSq (y c) ^ 4 := Finset.sum_nonneg fun c _ => by positivity
        have b : 0 ≤ ∑ c, cellSq (y c) ^ 2 := Finset.sum_nonneg fun c _ => by positivity
        nlinarith [mul_nonneg hγ a, mul_nonneg hγ b]

/-- the integral of a function dominated by two integrable sums of cell moments -/
theorem integral_le_two_cells {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℝ) (K₁ K₂ : ℝ)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (g₁ g₂ : Ω → Fin 8 → ℝ)
    (hF : ∀ ω, F ω ≤ K₁ * ∑ c, g₁ ω c + K₂ * ∑ c, g₂ ω c) (hF0 : ∀ ω, 0 ≤ F ω)
    (hg₁ : ∀ c, Integrable (fun ω => g₁ ω c) P) (hg₂ : ∀ c, Integrable (fun ω => g₂ ω c) P) (M₁ M₂ : ℝ)
    (hM₁ : ∀ c, ∫ ω, g₁ ω c ∂P ≤ M₁) (hM₂ : ∀ c, ∫ ω, g₂ ω c ∂P ≤ M₂) :
    ∫ ω, F ω ∂P ≤ 8 * K₁ * M₁ + 8 * K₂ * M₂ := by
  have i1 : Integrable (fun ω => K₁ * ∑ c, g₁ ω c) P := (integrable_finsetSum _ fun c _ => hg₁ c).const_mul K₁
  have i2 : Integrable (fun ω => K₂ * ∑ c, g₂ ω c) P := (integrable_finsetSum _ fun c _ => hg₂ c).const_mul K₂
  have i3 : Integrable (fun ω => K₁ * ∑ c, g₁ ω c + K₂ * ∑ c, g₂ ω c) P := i1.add i2
  calc ∫ ω, F ω ∂P ≤ ∫ ω, (K₁ * ∑ c, g₁ ω c + K₂ * ∑ c, g₂ ω c) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hF0) i3 (Filter.Eventually.of_forall hF)
    _ = K₁ * ∑ c, ∫ ω, g₁ ω c ∂P + K₂ * ∑ c, ∫ ω, g₂ ω c ∂P := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_finsetSum _ fun c _ => hg₁ c,
          integral_finsetSum _ fun c _ => hg₂ c]
    _ ≤ K₁ * ∑ _c : Fin 8, M₁ + K₂ * ∑ _c : Fin 8, M₂ := by
        have a1 : ∑ c, ∫ ω, g₁ ω c ∂P ≤ ∑ _c : Fin 8, M₁ := Finset.sum_le_sum fun c _ => hM₁ c
        have a2 : ∑ c, ∫ ω, g₂ ω c ∂P ≤ ∑ _c : Fin 8, M₂ := Finset.sum_le_sum fun c _ => hM₂ c
        have := mul_le_mul_of_nonneg_left a1 hK₁
        have := mul_le_mul_of_nonneg_left a2 hK₂
        linarith
    _ = 8 * K₁ * M₁ + 8 * K₂ * M₂ := by simp; ring

/-! ## The bound at one point -/

set_option maxHeartbeats 4000000 in
/-- **The mass derivative of the higher-order part is at most `γ/10`** (Paper V, route B, at one point of the flow
domain; `m` is the least of the two masses, `v` the cell variance). -/
theorem mass_lip_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : QEG.PaperV.FastRealization.FormRealization E) {Ω₀ Ω Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ Ω₀μ : E}
    {Δ Eg E₁ Eμ E₂ Exμ E₂μ Nbar Δ' : ℝ}
    (κ γ : ℝ) (h0 : 0 ≤ κ) (h3 : κ ≤ 3) (hγ : 0 < γ) (hγ1 : γ ≤ 5.228e-96) (e : Fin 6 → ℝ) (he : e ⬝ᵥ e = 1)
    (Nf ρ : (Fin 8 → Fin 6 → ℝ) → ℝ)
    (hNdom : ∀ y, |Nf y| ≤ 1 / 2 * QEG.PaperV.FastRealization.Ysq y)
    (hNconv : ConvexOn ℝ Set.univ (fun y => Nf y ^ 2)) (hNeven : ∀ y, Nf (-y) ^ 2 = Nf y ^ 2)
    (G : Gapped R.H₀ Ω₀ R.e₀ Δ) (Gr : Ground R.H₀ (R.mul (V0 κ γ)) Ω Eg)
    (T : Taylor2 (R.H₀ + R.mul (V0 κ γ)) (R.mul (H1 κ γ e)) (R.mul (H2 κ γ e)) (R.mul Nf) Ω Eg Ω₁ Ωμ Ω₂ Ωxμ Ω₂μ
      E₁ Eμ E₂ Exμ E₂μ)
    (hgap : ∀ χ, ⟪χ, Ω⟫ = 0 → Δ' * ‖χ‖ ^ 2 ≤ ⟪χ, (R.H₀ + R.mul (V0 κ γ)) χ - Eg • χ⟫)
    {m v : ℝ} (hm : -(1 / 4) ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ QEG.N.Gravity.CanonicalStep.fastVar m)
    -- the free gap is the least fast frequency; the dressed gap is at least it (Brascamp–Lieb, cited)
    (hΔm : √(1 + m) ≤ Δ) (hΔm' : √(1 + m) ≤ Δ')
    -- the oscillator form bound: 42 fast modes of frequency at least `√(1 + m)` (cited)
    (hcY : R.cY ≤ 2 / (1 + m)) (hsY : R.sY ≤ 42 / √(1 + m))
    -- the ground states are positive (Perron–Frobenius, cited)
    (hpos : 0 ≤ ⟪Ω₀, Ω⟫)
    -- the mass derivative of the free vacuum: `Ω₀μ = ρΩ₀`, the log-derivative of the Gaussian (cited)
    (h0μ : R.H₀ Ω₀μ - R.e₀ • Ω₀μ + (R.mul Nf Ω₀ - Nbar • Ω₀) = 0) (hNbar : Nbar = ⟪Ω₀, R.mul Nf Ω₀⟫)
    (hn0 : ⟪Ω₀, Ω₀μ⟫ = 0) (hΩ₀μ : Ω₀μ = R.mul ρ Ω₀)
    (hρ : ∀ y, |ρ y| ≤ QEG.PaperV.FastRealization.Ysq y / (4 * √(1 + m)) + 35 / (8 * (1 + m)))
    {S : Type*} [MeasurableSpace S] (P Q : Measure S) (y : S → Fin 8 → Fin 6 → ℝ)
    -- the Gaussian cell moments (Isserlis, cited; upper bounds with the largest component variance `v`)
    (h4 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 2) P) (h6 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 3) P)
    (h8 : ∀ c, Integrable (fun s => cellSq (y s c) ^ 4) P)
    (hM4 : ∀ c, ∫ s, cellSq (y s c) ^ 2 ∂P ≤ 48 * v ^ 2) (hM6 : ∀ c, ∫ s, cellSq (y s c) ^ 3 ∂P ≤ 480 * v ^ 3)
    (hM8 : ∀ c, ∫ s, cellSq (y s c) ^ 4 ∂P ≤ 5760 * v ^ 4)
    -- the realization of the operators as multiplications
    (hAΩ : ‖R.mul (H1 κ γ e) Ω‖ ^ 2 = ∫ s, H1 κ γ e (y s) ^ 2 ∂Q)
    (hBΩ : ‖R.mul (H2 κ γ e) Ω‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂Q)
    (hBΩ₀ : ‖R.mul (H2 κ γ e) Ω₀‖ ^ 2 = ∫ s, H2 κ γ e (y s) ^ 2 ∂P)
    (hVΩ₀ : ‖R.mul (V0 κ γ) Ω₀‖ ^ 2 = ∫ s, V0 κ γ (y s) ^ 2 ∂P)
    (hNΩ : ‖R.mul Nf Ω‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂Q) (hNΩ₀ : ‖R.mul Nf Ω₀‖ ^ 2 = ∫ s, Nf (y s) ^ 2 ∂P)
    (hBρ : ‖R.mul (H2 κ γ e) (R.mul ρ Ω₀)‖ ^ 2 = ∫ s, (H2 κ γ e (y s) * ρ (y s)) ^ 2 ∂P)
    (hVρ : ⟪R.mul ρ Ω₀, R.mul (V0 κ γ) (R.mul ρ Ω₀)⟫ = ∫ s, V0 κ γ (y s) * ρ (y s) ^ 2 ∂P)
    -- the moment comparison of the dressed law (Hargé, cited row 105)
    (hHarge : ∀ g : (Fin 8 → Fin 6 → ℝ) → ℝ, ConvexOn ℝ Set.univ g → (∀ z, g (-z) = g z) →
      Integrable (fun s => g (y s)) Q → Integrable (fun s => g (y s)) P →
      ∫ s, g (y s) ∂Q ≤ ∫ s, g (y s) ∂P)
    (hQ6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) Q)
    (hQB : Integrable (fun s => H2 κ γ e (y s) ^ 2) Q) (hPB : Integrable (fun s => H2 κ γ e (y s) ^ 2) P)
    (hQN : Integrable (fun s => Nf (y s) ^ 2) Q) (hPN : Integrable (fun s => Nf (y s) ^ 2) P) :
    |E₂μ - 2 * ⟪Ω₀μ, R.mul (H2 κ γ e) Ω₀⟫| ≤ γ / 10 := by
  -- the flow domain
  have hω := flow_gap hm
  have h1m : (3 / 4 : ℝ) ≤ 1 + m := by linarith
  have hΔ : (0.86 : ℝ) ≤ Δ := hω.trans hΔm
  have hΔ' : (0.86 : ℝ) ≤ Δ' := hω.trans hΔm'
  have hΔ0 : 0 < Δ := by linarith
  have hΔ'0 : 0 < Δ' := by linarith
  have hv' : v ≤ 0.396 := hv.trans (fastVar_quarter hm)
  have hv2 : v ^ 2 ≤ 0.1569 := (pow_le_pow_left₀ hv0 hv' 2).trans (by norm_num)
  have hv3 : v ^ 3 ≤ 0.0622 := (pow_le_pow_left₀ hv0 hv' 3).trans (by norm_num)
  have hv4 : v ^ 4 ≤ 0.0246 := (pow_le_pow_left₀ hv0 hv' 4).trans (by norm_num)
  have hγ0 := hγ.le
  have hg2 : 0 ≤ γ ^ 2 := sq_nonneg γ
  -- `‖VΩ₀‖ ≤ 220γ`
  have hVb : ‖R.mul (V0 κ γ) Ω₀‖ ≤ 220 * γ := by
    have hw : ‖R.mul (V0 κ γ) Ω₀‖ ^ 2 ≤ 324 * γ ^ 2 * (5760 * v ^ 4) := by
      rw [hVΩ₀]
      have := integral_le_cells P (fun s => V0 κ γ (y s) ^ 2) (81 / 2 * γ ^ 2) (by positivity)
        (fun s c => cellSq (y s c) ^ 4) (fun s => V0_sq_pt κ γ h0 h3 (y s)) (fun s => sq_nonneg _) h8
        (5760 * v ^ 4) hM8
      linarith
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 (hw.trans ?_)
    have k := mul_le_mul_of_nonneg_left hv4 hg2
    nlinarith only [k, hg2]
  have hVexp : ⟪Ω₀, R.mul (V0 κ γ) Ω₀⟫ ≤ ‖R.mul (V0 κ γ) Ω₀‖ := by
    have := abs_real_inner_le_norm Ω₀ (R.mul (V0 κ γ) Ω₀); rw [G.unit, one_mul] at this
    exact (le_abs_self _).trans this
  obtain ⟨hδ0, hδ1⟩ := ground_energy_window G hΔ0.le Gr
  have hδ : Eg - R.e₀ ≤ 260 * γ := by linarith
  have hδ0' : 0 ≤ Eg - R.e₀ := by linarith
  -- the closeness of the vacua: `‖Ω − Ω₀‖ ≤ 440γ`
  have hcl := ground_closeness G hΔ0.le Gr
  set c := ⟪Ω₀, Ω⟫ with hc
  have hφ : ‖Ω - c • Ω₀‖ ≤ 300 * γ := by
    have : (0.86 - 220 * γ) * ‖Ω - c • Ω₀‖ ≤ 220 * γ :=
      le_trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) (hcl.trans hVb)
    nlinarith only [this, norm_nonneg (Ω - c • Ω₀), hγ1, hγ, mul_pos hγ hγ]
  have hc1 : c ≤ 1 := by
    have := real_inner_le_norm Ω₀ Ω; rw [G.unit, Gr.unit, one_mul] at this; exact this
  have hε : ‖Ω - Ω₀‖ ≤ 440 * γ := by
    have e1 : ‖Ω - Ω₀‖ ^ 2 = 2 - 2 * c := by
      rw [norm_sub_sq_real, Gr.unit, G.unit, real_inner_comm]; ring
    have e2 : ‖Ω - c • Ω₀‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, Gr.unit, norm_smul, G.unit, inner_smul_right, real_inner_comm, Real.norm_eq_abs,
        mul_one, sq_abs, ← hc]; ring
    have : ‖Ω - Ω₀‖ ^ 2 ≤ (440 * γ) ^ 2 := by
      rw [e1]
      have k := pow_le_pow_left₀ (norm_nonneg _) hφ 2
      rw [e2] at k
      have k2 : 0 ≤ c * (1 - c) := mul_nonneg hpos (by linarith)
      have e3 : (300 * γ) ^ 2 = 90000 * γ ^ 2 := by ring
      have e4 : (440 * γ) ^ 2 = 193600 * γ ^ 2 := by ring
      rw [e3] at k; rw [e4]
      nlinarith only [k, k2, hg2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  -- `‖(H − E)(Ω − Ω₀)‖ ≤ 520γ`
  have hη : ‖(R.H₀ + R.mul (V0 κ γ)) (Ω - Ω₀) - Eg • (Ω - Ω₀)‖ ≤ 520 * γ := by
    have e : (R.H₀ + R.mul (V0 κ γ)) (Ω - Ω₀) - Eg • (Ω - Ω₀) =
        -(R.mul (V0 κ γ) Ω₀ - (Eg - R.e₀) • Ω₀) := by
      have hT := T.eigen
      simp only [LinearMap.add_apply] at hT
      simp only [LinearMap.add_apply, map_sub, hT, G.eigen]
      module
    rw [e, norm_neg]
    calc ‖R.mul (V0 κ γ) Ω₀ - (Eg - R.e₀) • Ω₀‖ ≤ ‖R.mul (V0 κ γ) Ω₀‖ + ‖(Eg - R.e₀) • Ω₀‖ := norm_sub_le _ _
      _ ≤ 220 * γ + 260 * γ := by
          gcongr
          rw [norm_smul, G.unit, mul_one, Real.norm_eq_abs, abs_of_nonneg hδ0']; exact hδ
      _ ≤ 520 * γ := by linarith
  -- `‖AΩ‖ ≤ 160γ`, `‖BΩ‖ ≤ 81γ`
  have hP6 : Integrable (fun s => ∑ c, cellSq (y s c) ^ 3) P := integrable_finsetSum _ fun c _ => h6 c
  have hsA : ‖R.mul (H1 κ γ e) Ω‖ ≤ 160 * γ := by
    have hA : ‖R.mul (H1 κ γ e) Ω‖ ^ 2 ≤ 648 * γ ^ 2 * (480 * v ^ 3) := by
      rw [hAΩ]
      have hint : Integrable (fun s => 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3) Q := hQ6.const_mul _
      have hH := hHarge _ sixth_convex sixth_even hQ6 hP6
      calc ∫ s, H1 κ γ e (y s) ^ 2 ∂Q ≤ ∫ s, 81 * γ ^ 2 * ∑ c, cellSq (y s c) ^ 3 ∂Q :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => sq_nonneg _) hint
              (Filter.Eventually.of_forall fun s => H1_sq_pt κ γ h0 h3 e he (y s))
        _ = 81 * γ ^ 2 * ∫ s, ∑ c, cellSq (y s c) ^ 3 ∂Q := integral_const_mul _ _
        _ ≤ 81 * γ ^ 2 * ∫ s, ∑ c, cellSq (y s c) ^ 3 ∂P := by gcongr
        _ = 81 * γ ^ 2 * ∑ c, ∫ s, cellSq (y s c) ^ 3 ∂P := by rw [integral_finsetSum _ fun c _ => h6 c]
        _ ≤ 81 * γ ^ 2 * ∑ _c : Fin 8, 480 * v ^ 3 := by gcongr with c; exact hM6 c
        _ = 648 * γ ^ 2 * (480 * v ^ 3) := by simp; ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 (hA.trans ?_)
    have k := mul_le_mul_of_nonneg_left hv3 hg2
    nlinarith only [k, hg2]
  have hsB : ‖R.mul (H2 κ γ e) Ω‖ ≤ 81 * γ := by
    have hHB := hHarge _ (H2_sq_convex κ γ h0 h3 hγ0 e) (fun z => by rw [H2_even]) hQB hPB
    have hb : ∫ s, H2 κ γ e (y s) ^ 2 ∂P ≤ 729 * γ ^ 2 * (48 * v ^ 2) := by
      have := integral_le_cells P (fun s => H2 κ γ e (y s) ^ 2) (729 / 8 * γ ^ 2) (by positivity)
        (fun s c => cellSq (y s c) ^ 2) (fun s => H2_sq_pt κ γ h0 h3 e he (y s)) (fun s => sq_nonneg _) h4
        (48 * v ^ 2) hM4
      linarith
    have k := mul_le_mul_of_nonneg_left hv2 hg2
    have : ‖R.mul (H2 κ γ e) Ω‖ ^ 2 ≤ (81 * γ) ^ 2 := by rw [hBΩ]; nlinarith only [hHB, hb, k, hg2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  -- the mass operator: `‖NΩ₀‖, ‖NΩ‖ ≤ 12`
  have hNP : ∫ s, Nf (y s) ^ 2 ∂P ≤ 144 := by
    have := integral_le_cells P (fun s => Nf (y s) ^ 2) 2 (by norm_num) (fun s c => cellSq (y s c) ^ 2)
      (fun s => nf_sq_pt hNdom (y s)) (fun s => sq_nonneg _) h4 (48 * v ^ 2) hM4
    linarith only [this, hv2]
  have hNQ : ∫ s, Nf (y s) ^ 2 ∂Q ≤ ∫ s, Nf (y s) ^ 2 ∂P := hHarge _ hNconv hNeven hQN hPN
  have hN0 : ‖R.mul Nf Ω₀‖ ≤ 12 := by
    have hh : ‖R.mul Nf Ω₀‖ ^ 2 ≤ 12 ^ 2 := by rw [hNΩ₀]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hh
  have hN : ‖R.mul Nf Ω‖ ≤ 12 := by
    have hh : ‖R.mul Nf Ω‖ ^ 2 ≤ 12 ^ 2 := by rw [hNΩ]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).1 hh
  -- Hellmann–Feynman in the mass
  have hEμ : Eμ = ⟪Ω, R.mul Nf Ω⟫ := by
    have hsym := shift_symm T
    have p := congrArg (fun z => ⟪Ω, z⟫) T.o01
    simp only [inner_zero_right, inner_add_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, T.unit] at p
    have h0' : ⟪Ω, (R.H₀ + R.mul (V0 κ γ)) Ωμ⟫ - Eg * ⟪Ω, Ωμ⟫ = 0 := by
      rw [← inner_smul_right, ← inner_sub_right, hsym, T.eigen, sub_self, inner_zero_left]
    linarith
  have hm12 : |Eμ| ≤ 12 := by
    rw [hEμ]; exact (abs_real_inner_le_norm _ _).trans (by rw [T.unit, one_mul]; exact hN)
  have hNbar12 : |Nbar| ≤ 12 := by
    rw [hNbar]; exact (abs_real_inner_le_norm _ _).trans (by rw [G.unit, one_mul]; exact hN0)
  have hsN : ‖R.mul Nf Ω - Nbar • Ω‖ ≤ 24 := by
    calc ‖R.mul Nf Ω - Nbar • Ω‖ ≤ ‖R.mul Nf Ω‖ + ‖Nbar • Ω‖ := norm_sub_le _ _
      _ ≤ 12 + 12 := by gcongr; rw [norm_smul, T.unit, mul_one, Real.norm_eq_abs]; exact hNbar12
      _ = 24 := by norm_num
  have hs₀ : ‖R.mul Nf Ω₀ - Nbar • Ω₀‖ ≤ 12 := by
    rw [hNbar]; exact (centred_le_any G.unit 0).trans (by simpa using hN0)
  have hdN : |Eμ - Nbar| ≤ 11000 * γ := by
    have e : Eμ - Nbar = ⟪Ω - Ω₀, R.mul Nf Ω⟫ + ⟪R.mul Nf Ω₀, Ω - Ω₀⟫ := by
      rw [hEμ, hNbar, inner_sub_left, inner_sub_right, ← T.symmN Ω₀ Ω, real_inner_comm (R.mul Nf Ω₀) Ω₀]; ring
    rw [e]
    have a1 := (abs_real_inner_le_norm (Ω - Ω₀) (R.mul Nf Ω)).trans
      (mul_le_mul hε hN (norm_nonneg _) (by positivity))
    have a2 := (abs_real_inner_le_norm (R.mul Nf Ω₀) (Ω - Ω₀)).trans
      (mul_le_mul hN0 hε (norm_nonneg _) (by norm_num))
    have := abs_add_le ⟪Ω - Ω₀, R.mul Nf Ω⟫ ⟪R.mul Nf Ω₀, Ω - Ω₀⟫
    linarith
  -- the free first-order vector: `‖BΩ₀μ‖ ≤ 1500γ`, `⟨Ω₀μ,VΩ₀μ⟩ ≤ 4·10⁵γ`
  have hKB : ‖R.mul (H2 κ γ e) Ω₀μ‖ ≤ 1500 * γ := by
    have hI := integral_le_two_cells P (fun s => (H2 κ γ e (y s) * ρ (y s)) ^ 2) (γ ^ 2 * 1000) (γ ^ 2 * 6300)
      (by positivity) (by positivity) (fun s c => cellSq (y s c) ^ 4) (fun s c => cellSq (y s c) ^ 2)
      (fun s => by have := B_rho_pt κ γ h0 h3 hγ0 e he hm hρ (y s); linarith) (fun s => sq_nonneg _) h8 h4
      (5760 * v ^ 4) (48 * v ^ 2) hM8 hM4
    have k4 := mul_le_mul_of_nonneg_left hv4 hg2
    have k2 := mul_le_mul_of_nonneg_left hv2 hg2
    have : ‖R.mul (H2 κ γ e) Ω₀μ‖ ^ 2 ≤ (1500 * γ) ^ 2 := by rw [hΩ₀μ, hBρ]; nlinarith only [hI, k4, k2, hg2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 this
  have hKV : ⟪Ω₀μ, R.mul (V0 κ γ) Ω₀μ⟫ ≤ 400000 * γ := by
    have hI := integral_le_two_cells P (fun s => V0 κ γ (y s) * ρ (y s) ^ 2) (γ * 200) (γ * 1300)
      (by positivity) (by positivity) (fun s c => cellSq (y s c) ^ 4) (fun s c => cellSq (y s c) ^ 2)
      (fun s => by have := V_rho_pt κ γ h0 h3 hγ0 hm hρ (y s); linarith)
      (fun s => mul_nonneg (QEG.PaperVN.FastRealization.V0_nonneg κ γ hγ0 _) (sq_nonneg _)) h8 h4
      (5760 * v ^ 4) (48 * v ^ 2) hM8 hM4
    have k4 := mul_le_mul_of_nonneg_left hv4 hγ0
    have k2 := mul_le_mul_of_nonneg_left hv2 hγ0
    rw [hΩ₀μ, hVρ]; nlinarith only [hI, k4, k2, hγ0]
  -- the form constants
  have hV0n : ∀ z, 0 ≤ V0 κ γ z := QEG.PaperVN.FastRealization.V0_nonneg κ γ hγ0
  have hR8 : (2.828 : ℝ) ≤ √8 := by
    rw [show (2.828 : ℝ) = √(2.828 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h8p : 0 < √8 := by linarith
  set g := √γ with hgdef
  have hg0 : 0 < g := Real.sqrt_pos.2 hγ
  have hgg : g ^ 2 = γ := Real.sq_sqrt hγ0
  have hcYb : R.cY ≤ 8 / 3 := hcY.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hcY0 : 0 ≤ R.cY := R.hcY
  have hsYb : R.sY ≤ 49 := hsY.trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  have hsY0 : 0 ≤ R.sY := R.hsY
  set α := 9 * γ / (2 * √8 * g)
  set β := 2 * g / √8
  have hα : α ≤ 1.6 * g := by
    simp only [α]; rw [div_le_iff₀ (by positivity), ← hgg]
    nlinarith only [mul_le_mul_of_nonneg_right hR8 (sq_nonneg g)]
  have hβ : β ≤ 0.71 * g := by
    simp only [β]; rw [div_le_iff₀ h8p]; nlinarith only [mul_le_mul_of_nonneg_left hR8 hg0.le, hg0.le]
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hfN := R.form_dom G hΔ0.le hV0n hδ0 hδ Nf (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl
    (fun z => by simpa using hNdom z)
  have hfV := R.form_V G hΔ0.le hV0n hδ0 hδ
  have hfA := R.form_dom G hΔ0.le hV0n hδ0 hδ (H1 κ γ e) hα0 hβ0
    (fun z => QEG.PaperVN.FastRealization.H1_dom κ γ h0 h3 hγ e he hg0 z)
  have haNb : 1 / 2 * R.cY + 0 ≤ 4 / 3 := by linarith
  have hbNb : (1 / 2 * R.cY + 0) * (260 * γ) + 1 / 2 * R.sY ≤ 26 := by
    have := mul_le_mul_of_nonneg_right haNb (by positivity : (0 : ℝ) ≤ 260 * γ)
    linarith
  have haAb : α * R.cY + β ≤ 5 * g := by
    have := mul_le_mul hα hcYb hcY0 (by positivity); linarith
  have hbAb : (α * R.cY + β) * (260 * γ) + α * R.sY ≤ 80 * g := by
    have k1 := mul_le_mul_of_nonneg_right haAb (by positivity : (0 : ℝ) ≤ 260 * γ)
    have k2 := mul_le_mul hα hsYb hsY0 (by positivity)
    have k3 : g * γ ≤ g * 1e-90 := mul_le_mul_of_nonneg_left (by linarith) hg0.le
    nlinarith only [k1, k2, k3, hg0]
  -- the abstract bound
  have hmd := mass_derivative_form T G hΔ0 hΔ'0 hgap h0μ hn0 (by positivity) (by positivity) (by norm_num)
    (by positivity) (by positivity) (by positivity) hfN hfV hfA hsA hsB hsN hs₀ hKV hKB hε hη
    (by rw [abs_le] at hdN ⊢; exact hdN) hm12 hδ0' hδ
  refine hmd.trans ?_
  -- the numbers
  refine mass_lip_numeric hγ hγ1 hg0.le hgg hΔ hΔ' (by positivity) haNb (by positivity)
    hbNb (by norm_num) le_rfl (by positivity) (by linarith) (by positivity) haAb
    (by positivity) hbAb (by positivity) le_rfl (by positivity) le_rfl (by norm_num) le_rfl
    (by norm_num) le_rfl (by positivity) le_rfl (by positivity) le_rfl (by positivity) le_rfl
    (by positivity) le_rfl (by positivity) le_rfl (by norm_num) le_rfl (by positivity) le_rfl

end QEG.UnifN
